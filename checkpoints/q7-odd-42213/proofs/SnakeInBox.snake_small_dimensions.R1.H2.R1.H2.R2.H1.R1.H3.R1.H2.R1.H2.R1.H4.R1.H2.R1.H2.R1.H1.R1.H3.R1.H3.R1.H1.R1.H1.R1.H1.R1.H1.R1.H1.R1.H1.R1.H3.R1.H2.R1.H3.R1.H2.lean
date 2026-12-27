import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 792726454291169416) (lf 15906480269) (lf 141304224768189)) (node (lf 11342585993) (lf 97318524493969) (lf 120960574963860) (lf 3227973)) (node (lf 117110136283269) (lf 139100906021021) (lf 123710025195735) (lf 10940039198)) (node (lf 811043) (lf 8412670172895966150788) (lf 128108541313192) (lf 15772057652))) (node (node (lf 1089541) (lf 1532079) (lf 14966972615) (lf 8188051518)) (node (lf 918828892453707908) (lf 12550856883) (lf 4501428942933745877018) (lf 3277149)) (node (lf 1212552) (lf 4228309023) (lf 53332622934048) (lf 11275624488)) (node (lf 99517413531813) (lf 118210990497927) (lf 139104127590605) (lf 14228676692))) (node (node (lf 13221666949) (lf 12684992677) (lf 123709085573321) (lf 3326235)) (node (lf 936845489248256136) (lf 34088619008050) (lf 12839352759550854397980) (lf 10939924496)) (node (lf 1286173) (lf 17181425840) (lf 59930162520101) (lf 15301640227)) (node (lf 56628540153895) (lf 1044949476249747592) (lf 7315529777) (lf 125357748158536))) (node (node (lf 13356032135) (lf 11879702695) (lf 14430150867) (lf 3260715)) (node (lf 46732801122309) (lf 4228341787) (lf 9298167940976811278492) (lf 10940022812)) (node (lf 990895282651824268) (lf 46734143692805) (lf 56631493189671) (lf 123156577386536)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 2056419) (lf 15772336214)))) (node (node (node (lf 286739) (lf 1044931881915941000) (lf 6376005711) (lf 139104127525053)) (node (lf 7379454313395251101828) (lf 11879653521) (lf 1761367) (lf 3211591)) (node (lf 1761427) (lf 12684992669) (lf 123710025097375) (lf 10603749406)) (node (lf 1859747) (lf 56630687899719) (lf 909419) (lf 109963377180726))) (node (node (lf 2483200005) (lf 1053944579064430754) (lf 1712209) (lf 3162371)) (node (lf 113809185431687) (lf 270246767524986916) (lf 14698569883) (lf 3228003)) (node (lf 50029859676187) (lf 12819325087) (lf 123710025212113) (lf 12215148598)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 909415) (lf 15033983072))) (node (node (lf 2617319431) (lf 15906349229) (lf 114912724066449) (lf 3178789)) (node (lf 369322658980069395) (lf 12819292327) (lf 139103053766869) (lf 9664225296)) (node (lf 51129505521685) (lf 581699) (lf 55531914428452) (lf 1925155)) (node (lf 88858040197222780681601030) (lf 1695949) (lf 7248412720) (lf 16913072200))) (node (node (lf 40133315338245) (lf 12819226791) (lf 1744981) (lf 3211569)) (node (lf 14295408787) (lf 12819325083) (lf 6510338139) (lf 10469531676)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 56631426072614) (lf 15771959336)) (node (lf 26940786663433) (lf 7315497029) (lf 1859763) (lf 15033262176)))) (node (node (node (lf 1335429) (lf 876591) (lf 5302181903) (lf 1139548160517701820)) (node (lf 86321394720901) (lf 3959857203) (lf 6308945990) (lf 3162443)) (node (lf 1499271) (lf 139100905971869) (lf 1004422578034032798) (lf 117658348077086)) (node (lf 29139809902597) (lf 56630687883271) (lf 1958123) (lf 125356540198966))) (node (node (lf 9463472261) (lf 7315267629) (lf 53331750395977) (lf 3252619)) (node (lf 927837191354310790) (lf 270246767524872212) (lf 53332555817045) (lf 3342701)) (node (lf 120407194837147) (lf 860289795624386718) (lf 1153045214564942032) (lf 13422362659)) (node (lf 6641602578041397330052) (lf 40136939708425) (lf 909359) (lf 15436636262))) (node (node (lf 1122439) (lf 4228259887) (lf 941365585509941392) (lf 3326245)) (node (lf 1269907) (lf 31339772813353) (lf 123709890928797) (lf 117657408552976)) (node (lf 51131384569877) (lf 1630403) (lf 128108474179749) (lf 2064547)) (node (lf 127005338443943) (lf 1695939) (lf 811091) (lf 126458065109076))) (node (node (lf 9740205138888510980100) (lf 1450033) (lf 51132995510293) (lf 3244349)) (node (lf 12147990677) (lf 33538661785629) (lf 6510338127) (lf 117658213859356)) (node (lf 53328528793629) (lf 125907840344261) (lf 8781695141208057757862) (lf 13087703092)) (node (lf 252227970163589128) (lf 14027432133) (lf 16577781943) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 1433773) (lf 14027448519) (lf 8255168575)) (node (lf 112711552868493) (lf 92484965266054652776169490) (lf 6376104027) (lf 3293515)) (node (lf 14429905055) (lf 4228341815) (lf 53332689952801) (lf 10604077086)) (node (lf 55528894341157) (lf 118211393167559) (lf 7315693645) (lf 16912924726))) (node (node (lf 10000375941) (lf 3984766962290204639244) (lf 53331750363153) (lf 3178761)) (node (lf 792713258540826760) (lf 846776247694688404) (lf 53332555767837) (lf 3219847)) (node (lf 837756402579759250) (lf 17248526513) (lf 6913040483) (lf 14362001443)) (node (lf 1368103) (lf 43985364615176) (lf 131407344681134) (lf 2064579))) (node (node (lf 11208351879) (lf 7449468967) (lf 6107603027) (lf 3326247)) (node (lf 46732801122323) (lf 4228358203) (lf 121510330736797) (lf 15771762704)) (node (lf 121506572181645) (lf 46734412161093) (lf 1044961022799544484) (lf 13087604776)) (node (lf 127005338427527) (lf 1925339) (lf 2056439) (lf 123159664394326))) (node (node (lf 9731907717) (lf 3288703017) (lf 50583239688212) (lf 3162431)) (node (lf 14295670933) (lf 12685107381) (lf 6376087583) (lf 10469859356)) (node (lf 1335331) (lf 125908377247941) (lf 128108608659657) (lf 123157382692916)) (node (lf 128104984289447) (lf 14832738501) (lf 1007675) (lf 16913317990))))) (node (node (node (node (lf 155653) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 139105067180221)) (node (lf 13490069641) (lf 11879702673) (lf 117112082825364) (lf 3260741)) (node (lf 7822230220957683957892) (lf 12685058221) (lf 123710025195679) (lf 92369580261406)) (node (lf 1351843) (lf 1630279) (lf 128108407095464) (lf 16912908340))) (node (node (lf 1409359877) (lf 1925295) (lf 16040714439) (lf 7382745150)) (node (lf 1171471) (lf 12282388627) (lf 14967087323) (lf 3342685)) (node (lf 1269787) (lf 4228243487) (lf 436900847076114464) (lf 12080021539)) (node (lf 95119098552453) (lf 127007083520135) (lf 139104127590573) (lf 14362001475))) (node (node (lf 13221798021) (lf 11611185293) (lf 114912858284177) (lf 3178785)) (node (lf 936845489248239752) (lf 30790016974886) (lf 123709890978005) (lf 92368640737296)) (node (lf 18143888236565) (lf 17181409456) (lf 59930162274341) (lf 15302156388)) (node (lf 56627600613383) (lf 1044949476249731208) (lf 7382859856) (lf 126457259802696))) (node (node (lf 1122313) (lf 12819243183) (lf 14698586323) (lf 3309867)) (node (lf 10182836931262867980292) (lf 8254906427) (lf 9298154428528259072156) (lf 92369446043676)) (node (lf 1302559) (lf 55530236715013) (lf 61029808136231) (lf 125355600674856)) (node (lf 1384489) (lf 7315529805) (lf 2056403) (lf 16913186902)))) (node (node (node (lf 9518817198302440767492) (lf 385069) (lf 7449747535) (lf 1153060609606910172)) (node (lf 1155085) (lf 797232803100295312) (lf 51682885648454) (lf 3227975)) (node (lf 1302663) (lf 16980091053) (lf 122610245099679) (lf 13087522846)) (node (lf 1351717) (lf 47833655336967) (lf 876643) (lf 116560447045686))) (node (node (lf 4630683653) (lf 1417261) (lf 53331750412361) (lf 3187075)) (node (lf 96217938927759) (lf 270246767524986900) (lf 16846119067) (lf 3309923)) (node (lf 10404369013426501148690) (lf 12819292335) (lf 1153045214564942032) (lf 1597475)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 7449927759) (lf 15301640259))) (node (node (lf 4764803079) (lf 15906218125) (lf 123709085556881) (lf 3195173)) (node (lf 1220755) (lf 16577454263) (lf 139103053766813) (lf 13087408144)) (node (lf 33537319477261) (lf 680003) (lf 59380406452260) (lf 1335403)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 1007715) (lf 117661971955796))) (node (node (lf 40134925950981) (lf 11745419407) (lf 51132995625029) (lf 3326257)) (node (lf 117108525670547) (lf 16845889723) (lf 53332690001999) (lf 13087506460)) (node (lf 14966579343) (lf 97926681079912863791333380) (lf 60480052314150) (lf 16912810024)) (node (lf 26940786647049) (lf 7315628109) (lf 1728691) (lf 15772418144)))) (node (node (node (lf 1597573) (lf 483363) (lf 7449862223) (lf 1153060608667254972)) (node (lf 95117487743109) (lf 3557187603) (lf 14967038151) (lf 3195211)) (node (lf 1761415) (lf 139100905906333) (lf 1843297) (lf 123155906297886)) (node (lf 55528894308389) (lf 98530627489893313900199942) (lf 1925347) (lf 126456051843126))) (node (node (lf 10000343173) (lf 4094009381) (lf 5436448841) (lf 3293443)) (node (lf 1187857) (lf 103366241173668) (lf 53332555816989) (lf 3285391)) (node (lf 120407060603027) (lf 12819341489) (lf 140752589668560) (lf 13423108168)) (node (lf 8412526040113757855906) (lf 43985364631620) (lf 7449927759) (lf 1925187))) (node (node (lf 11208302727) (lf 7449485359) (lf 1008921229322190992) (lf 3211559)) (node (lf 1220629) (lf 3825655861) (lf 139103322218701) (lf 123154966773776)) (node (lf 3394345040695296950284) (lf 1728707) (lf 130307497435301) (lf 98967321215016)) (node (lf 127005875314855) (lf 1794255) (lf 811059) (lf 14227955796))) (node (node (lf 9731907719) (lf 26941189333009) (lf 50583239802948) (lf 3277117)) (node (lf 14295474325) (lf 1423171021246464028) (lf 53332689936415) (lf 123155772080156)) (node (lf 53328528793617) (lf 125908377215173) (lf 9076843046387410583718) (lf 109963242962996)) (node (lf 252227970163572744) (lf 14832771277) (lf 16577650871) (lf 15772450916)))) (node (node (node (lf 1335443) (lf 1417379) (lf 14966989007) (lf 7449862207)) (node (lf 95118293049477) (lf 12282405043) (lf 6241869907) (lf 3342667)) (node (lf 14429905031) (lf 4228341791) (lf 53332555735073) (lf 15771877406)) (node (lf 55528894275589) (lf 127007486189767) (lf 7315693613) (lf 13422362691))) (node (node (lf 11074117765) (lf 11879686309) (lf 5436416017) (lf 3211529)) (node (lf 936828446616682632) (lf 103366241058964) (lf 53332555702301) (lf 85771570872336)) (node (lf 981871590655615122) (lf 12752224432) (lf 106993846205060452603936802) (lf 14362632278)) (node (lf 30239724216359) (lf 1044949476249747652) (lf 7449976913) (lf 116561655005256))) (node (node (lf 13355835527) (lf 4228243471) (lf 5704933395) (lf 3162411)) (node (lf 29139004465157) (lf 4094124083) (lf 139103053717661) (lf 16912613392)) (node (lf 846763051944411276) (lf 55530505183301) (lf 1062975421309026468) (lf 109962437656616)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 2023651) (lf 125358687682646))) (node (node (lf 11342520453) (lf 3288670225) (lf 121510330785941) (lf 3277119)) (node (lf 99516339626117) (lf 12685107357) (lf 6376054863) (lf 15771861020)) (node (lf 303139) (lf 125908377182341) (lf 128108608659625) (lf 125356405981236)) (node (lf 97318121808009) (lf 15906480325) (lf 16980599003) (lf 2064491))))) (node (node (node (node (lf 286725) (lf 1044928033423917192) (lf 1695823) (lf 141304224653533)) (node (lf 110512261177481) (lf 11879686313) (lf 990909030104334484) (lf 3293509)) (node (lf 1302675) (lf 12685058205) (lf 123710025162959) (lf 98966650126366)) (node (lf 1368227) (lf 47834058006599) (lf 1925227) (lf 12214362166))) (node (node (lf 2483101701) (lf 1532067) (lf 13893165199) (lf 17249050849)) (node (lf 87420906365063) (lf 1482805) (lf 14832853147) (lf 3318163)) (node (lf 17044376608787) (lf 11732412989545260630046) (lf 53332622835744) (lf 12080930868)) (node (lf 125905692598437) (lf 127008023109831) (lf 1067481769849749676) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 15906218149) (lf 123709085573265) (lf 3244321)) (node (lf 1204243) (lf 34088619008038) (lf 139103322218715) (lf 98965710602256)) (node (lf 51131384569883) (lf 1597507) (lf 59380406698052) (lf 15435874339)) (node (lf 56628540203047) (lf 647245) (lf 7382859824) (lf 13422649416))) (node (node (lf 40133315338247) (lf 11879702671) (lf 14295916691) (lf 3326251)) (node (lf 10182981046450943836164) (lf 4501284810151336230938) (lf 1826911) (lf 98966515908636)) (node (lf 52231030448159) (lf 55531042086981) (lf 60480052543558) (lf 126455112319016)) (node (lf 26940786663461) (lf 5436448781) (lf 2056371) (lf 125359358771296)))) (node (node (node (lf 1106053) (lf 368675) (lf 6375989319) (lf 1153060609606910140)) (node (lf 24740957921293) (lf 1466419) (lf 6308946002) (lf 3293511)) (node (lf 1499295) (lf 16980091037) (lf 122609976598687) (lf 109961766567966)) (node (lf 29140078370853) (lf 56629748359175) (lf 1007723) (lf 117659958689846))) (node (node (lf 4630814725) (lf 3288703013) (lf 5436465225) (lf 3195139)) (node (lf 113810124972175) (lf 252230719546621972) (lf 9224371956933029675162) (lf 3342691)) (node (lf 87421711769747) (lf 12819292319) (lf 123709958095056) (lf 1335363)) (node (lf 125906229502117) (lf 1646665) (lf 7449927727) (lf 15302418532))) (node (node (lf 4765048839) (lf 1433647) (lf 123709085524113) (lf 3227941)) (node (lf 10403094675) (lf 16577388711) (lf 123709890928845) (lf 109960827043856)) (node (lf 51129505521677) (lf 811075) (lf 130307497681061) (lf 1925283)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 1007699) (lf 123159530176596))) (node (node (lf 40134926016521) (lf 16040452263) (lf 51132995624981) (lf 3309875)) (node (lf 117110136283283) (lf 1548349) (lf 6510338135) (lf 109961632350236)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 100067638165556)) (node (lf 252227970163589156) (lf 6241755149) (lf 1126035161941164210) (lf 16913268832)))) (node (node (node (lf 1204359) (lf 876603) (lf 7449731087) (lf 8255299679)) (node (lf 95118293082253) (lf 3959873587) (lf 1108007568553951430) (lf 3244363)) (node (lf 1761463) (lf 1564735) (lf 53332690051153) (lf 125354929586206)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 2056427) (lf 12214689846))) (node (node (lf 11074084997) (lf 7315234853) (lf 6510223437) (lf 3326211)) (node (lf 26940249612297) (lf 103366241173652) (lf 51133398294557) (lf 3252619)) (node (lf 120409073885339) (lf 17248542909) (lf 140752589652176) (lf 14227767331)) (node (lf 8412490009117514285188) (lf 40136872591368) (lf 7449927727) (lf 1925315))) (node (node (lf 13355786375) (lf 4228243495) (lf 1728595) (lf 3227943)) (node (lf 29139004465171) (lf 3825655849) (lf 139103322218653) (lf 125353990062096)) (node (lf 3394471143134332141588) (lf 1859779) (lf 1062977070778040516) (lf 100066832859176)) (node (lf 127004935774343) (lf 1925327) (lf 679987) (lf 15772319828))) (node (node (lf 11342520455) (lf 3288719401) (lf 50583239802900) (lf 3309885)) (node (lf 12147925125) (lf 1423171021246398492) (lf 6510338079) (lf 125354795368476)) (node (lf 53328528777233) (lf 117111478853765) (lf 9076870068535266164902) (lf 116560312827956)) (node (lf 97318121824421) (lf 15906513101) (lf 2056315) (lf 16913301604)))) (node (node (node (lf 1597587) (lf 1532077) (lf 16040730831) (lf 8188182622)) (node (lf 774704907479523460) (lf 12550840499) (lf 6376087635) (lf 3211601)) (node (lf 963870386419810438) (lf 34638307647519) (lf 53332622934096) (lf 16912728094)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 7315497005) (lf 13423370312))) (node (node (lf 13221601413) (lf 11879686285) (lf 6510223377) (lf 3178773)) (node (lf 7674638247921714299016) (lf 1499191) (lf 51132995575837) (lf 86871082516496)) (node (lf 981886983818403986) (lf 17181425852) (lf 15504023779) (lf 15033172003)) (node (lf 56628003282983) (lf 936859236700815496) (lf 7449976881) (lf 117661166649416))) (node (node (lf 1368199) (lf 7449600047) (lf 6107619411) (lf 3195179)) (node (lf 46731190509573) (lf 4094124059) (lf 139103053652125) (lf 86871887822876)) (node (lf 990878240020267148) (lf 42336097181701) (lf 1062977070777794724) (lf 116559507521576)) (node (lf 6715398561535624495238) (lf 1679437) (lf 2023635) (lf 126458199326806))) (node (node (lf 13490004101) (lf 11215841098488869093392) (lf 121510330671253) (lf 3350935)) (node (lf 117108525670533) (lf 16980091067) (lf 6376054815) (lf 16912711708)) (node (lf 319523) (lf 7822338331541218279556) (lf 128108608430249) (lf 126455917625396)) (node (lf 128104984289445) (lf 13758931085) (lf 16980598971) (lf 2064619))))) (node (node (node (node (lf 155655) (lf 1044931881915957384) (lf 5436465223) (lf 141304224522429)) (node (lf 13490266249) (lf 11879686289) (lf 120960574849172) (lf 3342661)) (node (lf 1499283) (lf 16980091061) (lf 123710025162911) (lf 100066161770526)) (node (lf 1466531) (lf 56630151028807) (lf 893035) (lf 13087719478))) (node (node (lf 4630585349) (lf 1925307) (lf 14966972559) (lf 17249042656)) (node (lf 96216999387271) (lf 33538661720085) (lf 14967070875) (lf 3195235)) (node (lf 32437673631771) (lf 12819325111) (lf 53332488618016) (lf 12214255651)) (node (lf 99517145063557) (lf 127008023044231) (lf 1957999) (lf 15033172035))) (node (node (lf 1105927) (lf 12684992653) (lf 123709085556937) (lf 3293473)) (node (lf 3422724115) (lf 34088551858214) (lf 123709890977949) (lf 100065222246416)) (node (lf 33537319477269) (lf 565315) (lf 59380406698020) (lf 15436374118)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 7382630448) (lf 15772221512))) (node (node (lf 40134925950983) (lf 16040468655) (lf 14698602707) (lf 3178801)) (node (lf 12147925139) (lf 12685107355) (lf 53332690034775) (lf 100066027552796)) (node (lf 423372451981025294) (lf 55531042021381) (lf 60480052543526) (lf 11275165736)) (node (lf 22542605918217) (lf 6241755205) (lf 1859795) (lf 126458870415456)))) (node (node (node (lf 1204357) (lf 483373) (lf 7449731143) (lf 1153060609606779068)) (node (lf 42333143965709) (lf 3691421747) (lf 5839142982) (lf 3342663)) (node (lf 1761439) (lf 139100905971885) (lf 1008928926708908190) (lf 116558836432926)) (node (lf 55528357437477) (lf 56630687948871) (lf 1941739) (lf 123157516910646))) (node (node (lf 2508919334607006007301) (lf 4094042157) (lf 6510223439) (lf 3227907)) (node (lf 113811198713999) (lf 270245118056103956) (lf 1810525) (lf 3309933)) (node (lf 102815008792731) (lf 12819226783) (lf 140752589668572) (lf 1597603)) (node (lf 125906229436549) (lf 44535120453701) (lf 909391) (lf 15435874371))) (node (node (lf 9597689991) (lf 3288719399) (lf 1008921229322191048) (lf 3309861)) (node (lf 12013707411) (lf 1107989974220161190) (lf 139103322218709) (lf 116557896908816)) (node (lf 51131384602653) (lf 1614019) (lf 130307766132901) (lf 2064419)) (node (lf 96218610196615) (lf 1925325) (lf 1007667) (lf 125358553464916))) (node (node (lf 9740061023700435124228) (lf 12819226767) (lf 46734814781461) (lf 3178813)) (node (lf 10537312389) (lf 33539064504349) (lf 53332690001951) (lf 116558702215196)) (node (lf 18144022470673) (lf 117111747322053) (lf 9076870068535266394278) (lf 12080144436)) (node (lf 252224121671548936) (lf 3984911095072614285324) (lf 16577781975) (lf 126459138850916)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 8255299647)) (node (lf 112710479126669) (lf 3691405331) (lf 1794139) (lf 3260747)) (node (lf 14429905043) (lf 34638576148511) (lf 53332690051105) (lf 126454441230366)) (node (lf 29140078338053) (lf 98531217821735768159698950) (lf 1941613) (lf 15772074038))) (node (node (lf 13221568645) (lf 7315365933) (lf 6510223433) (lf 3350935)) (node (lf 97316510998665) (lf 99517749035156) (lf 53332555767885) (lf 3187075)) (node (lf 120409073901723) (lf 17248542897) (lf 1859683) (lf 14228414548)) (node (lf 8412526040113556504708) (lf 43985364631560) (lf 131407344877774) (lf 2064451))) (node (node (lf 1171591) (lf 3154436111) (lf 5839167571) (lf 3309863)) (node (lf 46731190509587) (lf 3825639465) (lf 139103053717709) (lf 126453501706256)) (node (lf 3394471143134332092428) (lf 1613893) (lf 1062977070778040484) (lf 11274838056)) (node (lf 127005875364007) (lf 1794243) (lf 67076786634802) (lf 16913170516))) (node (node (lf 13490004103) (lf 26941055115281) (lf 46734747664404) (lf 3326269)) (node (lf 14295408773) (lf 1423171020843745308) (lf 6376087639) (lf 126454307012636)) (node (lf 1297054836638056464) (lf 125907571875973) (lf 9076870067985174806694) (lf 117659824472116)) (node (lf 92919941079177) (lf 14027432077) (lf 1007707) (lf 15772467302)))) (node (node (node (lf 873787397950718084) (lf 1925293) (lf 14027448463) (lf 8188182590)) (node (lf 918828891648401540) (lf 12148170899) (lf 8255168603) (lf 3178845)) (node (lf 1220745) (lf 4228309039) (lf 436900847076114464) (lf 11274616867)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 13429720636300764741676) (lf 14227767363))) (node (node (lf 11074183301) (lf 15906250925) (lf 101553310987325458780586000) (lf 3227925)) (node (lf 936845489248256140) (lf 279253966913945638) (lf 12839366271999406604316) (lf 9663963152)) (node (lf 981886983952621714) (lf 140750240579760) (lf 1876069) (lf 15033720928)) (node (lf 30239321546759) (lf 1044945627757707400) (lf 7449747505) (lf 123158724870216))) (node (node (lf 1630343) (lf 4058562945784431820814) (lf 5839151123) (lf 3244331)) (node (lf 46732801187861) (lf 4228341811) (lf 8265136760400524181660) (lf 10469269532)) (node (lf 990895282651873428) (lf 55531042054213) (lf 1892455) (lf 117659019165736)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 2023603) (lf 14362173526))) (node (node (lf 110512261111941) (lf 11879702697) (lf 120960574963908) (lf 3178821)) (node (lf 117110136348821) (lf 139100906021045) (lf 6375989279) (lf 10603487262)) (node (lf 417827) (lf 8412634141899923931268) (lf 128108474212521) (lf 12080472116)) (node (lf 128104447385737) (lf 14832738445) (lf 1135045110511911098) (lf 128104447385737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a3ffc3890915 0xaea400c38f09d6 0x123207dc0fb034e 0x1734310480388ae) (w 0x201e18282b4900b 0x85c18f81bb057d 0x18c4324865f033a 0x2c314862f0c56)) (q (w 0x177c2f4856e9013 0x28405480bc9017 0xb9c09f40bd87b6 0xb020aec15d02c2) (w 0x203e310880d8b9e 0x1202408c5d50919 0x205630588138bc6 0x7a40bc28f0581))) (q (q (w 0x7a40cc0e701ea 0x120a40dc1050216 0x406080881d86ea 0xca6194832f0451) (w 0x152240fc0f90901 0x15fc2aa48218ba2 0x209616982ac9047 0xe7c2f781d30ae5)) (q (w 0x20a61cf8572904f 0x122c415c5cd0c39 0x20be1b7847e905b 0x20c637280f90ddd) (w 0xafa419c2850451 0x121a12bc25b04ae 0xa3c412425b86de 0x1816302855486df)))) (q (q (q (w 0x20963dd80f90ee5 0x20d63b680f90f15 0xf1c33186a50d31 0xa7c15a4837842e) (w 0x1054416483981da 0x68415d44118822 0x20ee183860e882b 0x199610b86370cc9)) (q (w 0x152241ec4610901 0xc44307483f8ba6 0x210e2fe82289083 0x20c407880f30ee9) (w 0x211626d84809063 0xf02423c29b0569 0x8a2424c3bf07e2 0xc4415a484b8476))) (q (q (w 0x60c0c28204909b 0x21462cb8612909f 0x8a2429c45708ed 0x17dc3104855847e) (w 0x21662fd84ac90af 0x85a42dc5d508ed 0x135442046638cc6 0x217e402848c90bb)) (q (w 0x7a430c0f10241 0x424431c7010e16 0x1c42432c10f0226 0x219439d87a51036) (w 0x1cdc40d870e90cf 0xa6c426481b8f42 0x444083801e909b 0x21ae186834290d3))))) (q (q (q (q (w 0x48226cc4d904b5 0x5d4291486d80c6 0x9a4130833a8a47 0x21c6077812090df) (w 0xaaa439c3730ab1 0x1ad431748758baa 0x21e6005865f10ef 0x1a522ffc5ff0bd9)) (q (w 0x21de1e3800b10ee 0x1a5243dc28f0551 0x13b4245487d8d6a 0x4c426584ac90ff) (w 0x220e14e82289103 0xafa442c5a10aa9 0xc4c1144887851e 0x64c2a443018602))) (q (q (w 0x18d631b86348627 0x18de23985d10a89 0x1882444c5bb0c39 0x7b2445c3150bea) (w 0x17ec2f6488d8326 0x12e406f8474911f 0x224e21b85269123 0xd0c1a083090651)) (q (w 0x225e21e8524912b 0x2a44cc35f08e5 0x11d2317c6310c5e 0x1dea318c2ad0baa) (w 0x1e2244dc77306be 0xaca44ec79106be 0x744114489f8536 0x228e21b83b69143)))) (q (q (q (w 0xeca43cc879042d 0x197c10b48a5886e 0x229e2e982be8cbf 0x22a63ad81d30f11) (w 0x8a234ac695078d 0xd7c1d948ab85f2 0x22be12082b4915b 0x22c621b843d0d99)) (q (w 0x155a459c09102c1 0x173c31048b58b46 0x22e625b8472916f 0x18a631586290015) (w 0x1482315c4b908e9 0x115c43f48bb8972 0x22fe25c86e6917b 0x1202460c28f0585))) (q (q (w 0xdec2ac48c3895e 0x231e096815e918b 0x1d7a464c37b090d 0x25c22748cb89da) (w 0x113a466c0b90182 0xfde06080b907ee 0x1c3a467c10f0e39 0x21c09048d1821e)) (q (w 0x22ae18188aa91a7 0x171246ac5070a59 0x118424148d78b2e 0x236e2e9854691b3) (w 0x9ac05848dd855a 0x123c2e8856484d7 0x18342a782b291bf 0x179411d82b291c3)))))) (q (q (q (q (q (w 0x302471c23f0c1a 0x16a430e48e58156 0x49c094883691cf 0x119c2808494824f) (w 0xc1c3fe88aa8253 0xbec184822891d3 0x23ae1ab855a8613 0x87414e81b50565)) (q (w 0x23be21185b891db 0x16ce2d985b5106d 0x15ba478c5d10ad1 0xd415b48f38a7a) (w 0xc2247ac0f50242 0x23de1a083430656 0x14d247cc5cb0ac9 0x183247dc4d3088e))) (q (q (w 0x141c29948fd8b2e 0x77e08881de91ff 0x15da480c07d10e1 0x11ca481c5a70706) (w 0x13f438e49058ba2 0x3c415d49078fc6 0x242e13083409213 0xcf41a182870651)) (q (w 0x243e2f282b4921b 0xb3a488c23f0685 0x23c4247491383ae 0x2456193822891e3) (w 0xaea48bc3570a91 0x11d248cc033006a 0x1ee440c491b88ae 0xa6c15a81df03b6)))) (q (q (q (w 0x1740ee41df83c6 0xcf431281df123b 0x17fa0efc1e310de 0x17fe1a9835507ae) (w 0x17fc48fc8f510d1 0xb36166829b0446 0xb3445587b5123d 0x1e6414d82f9060e)) (q (w 0x77e0ef830705aa 0xb2613482c91239 0x16542c7860d0ff9 0xd0c11d8229059b) (w 0x1f42455c8e9113e 0xb240ef491d8b52 0xb543cb41df83c6 0x2176312885c8593))) (q (q (w 0x15ca425c2631095 0xa74425491f80aa 0x24861a182b50576 0x248e08a87a510d1) (w 0xcac19386251155 0xb2c3da85fe9157 0x23d419388ab10d2 0x3e424142cb8536)) (q (w 0x17fc40187a08bff 0x17741a7870b09fa 0xb2c167810d10d2 0xb2e14d88f51246) (w 0x15c14584450175 0x47c40c83db0142 0x134c2628263047e 0x18341a1833d1242))))) (q (q (q (q (w 0x1894183885d0c1e 0x98c471822905d6 0xcf4490834301ea 0xb543c38799060e) (w 0x1e62385c2c903c6 0x1c2e385862505aa 0xee240cc4fd1005 0x22ae036885d8876)) (q (w 0x15da491c5e9056d 0x99c1a049258bde 0x24a623085fe924f 0x2a495c3f50a69) (w 0x23409346358c6a 0x49e0b7815502ae 0xcf20aac06d0771 0x242c167492d862a))) (q (q (w 0x77c165492f8656 0x20643f041df8e16 0x434165c1150e36 0x1f8a498c7d50e17) (w 0x43408a89071006 0x24d613d86ce9267 0x171a49bc1af056d 0x24ee21d89398b52)) (q (w 0x244a49ec5390acd 0xe8c1e049138be2 0x22be45782b6927f 0x2506007800d0239) (w 0xb3a4a1c5a90b89 0x14e42b44945862a 0x18424a4c389128f 0x6d24a5c5970bea)))) (q (q (q (w 0x253615b848306e6 0xd024a7c2710675 0xc1c3a849518652 0x25560c1889f12a7) (w 0x60c0c389530565 0x12020efc1df12a7 0x1dd407b8957899e 0x17ac4acc4fd1006)) (q (w 0x256e0868705059e 0x1c144ad85dd12b1 0xd04130810d10d2 0xc2c17e82290656) (w 0xb5c3c087710c4a 0x77c16b878303be 0xc2c17e822892b3 0x257608a877692b7))) (q (q (w 0x25660ef82d712b2 0xdc24384cf0f05 0x1dd443480f70242 0xcb438284fd1006) (w 0x77c16b8771067a 0x18943c1486992b2 0x25740ef82d710d2 0x15da434c1df05ae)) (q (w 0xdc24149598b4e 0xb5c16a876c92bb 0x21a60ef886912bf 0x77c43482d70e49) (w 0xf1c43e868083bf 0x17842ad486986d6 0x163c306487d8c16 0xcf415a89210bca))))))) (q (q (q (q (q (q (w 0x210c3074921860e 0xd7c3fa496191c6 0xa7c08e49638f92 0x90c0da49658536) (w 0x16413549678076 0x9ae0c1896680b3 0xeaa2dbc5910b6d 0xd441d443ab86a2)) (q (w 0xe061a783808753 0xdfa1bec34f06f9 0x6140ee437f869e 0x7860c281e083bb) (w 0x16922dcc5910b71 0x60c0da45a58b1e 0x6c60c181b0836b 0x6ca0dbc183036d))) (q (q (w 0x60c42541b38306 0x23be2c888ee9097 0x167a403c0f1100d 0x177c15a459f8b0e) (w 0x7260be81c892cf 0x72a0e6c17d0399 0x5fc14c41cb82fa 0xdb61a3836c8533)) (q (w 0xe4a1b5c34706d5 0xd241cb43938692 0xe561a48394872f 0x14ea1b4c34706d1) (w 0x5ec0ce453b8b16 0x67e0bd819e833b 0x23b2187c30f11c5 0x13ec20848e3844a)))) (q (q (q (w 0x16ce2c485b28823 0x202205ec0190179 0x18cc005480982f6 0x2e316800a8c67) (w 0x85a316c65b042d 0x198410b465b8cba 0xa663368298842f 0xf1a32ec691078d)) (q (w 0x1a5c1e346618d26 0x1a4634c83c68cdb 0x14ea1e3c69b078d 0x1ab429d46938d52) (w 0x1a66353853a8d2f 0x19e229dc6ab0a75 0x1adc31646798d6e 0x197635b865c8c5b))) (q (q (w 0x2a325c6b90c95 0x1ae432d400b8d72 0x198635c86608cb7 0x18fa34cc6b90d31) (w 0x1ad4326463f8d6a 0x195635a86548c9b 0x1a2a340c6b50d01 0x1ad4349468b8d6a)) (q (w 0x1a0e35986828d27 0x19b210bc6b3042d 0x1a94323466d8d66 0x1a1635286848c8f) (w 0x18ca346c6a50d19 0x1a9434846338d4a 0x194633e86508d23 0x1962320c67d0c81))))) (q (q (q (q (w 0x19f433b46598cfa 0x19ae33e866a8cef 0x7a33ec7b5003d 0xd4c00f43d187a2) (w 0xd3e1a7801e86a7 0x7a34dc72b003d 0xd4400f4345868a 0xd561aa801e86a3)) (q (w 0x7a1e5c3cb003d 0x1d6400f43d787ae 0x1a9e3d6801e8d4b 0x7a354c79d003d) (w 0x1ee400f46ab8f42 0x1ace3d2801e8d5b 0x7a35ac787003d 0x1ea400f46b78f62))) (q (q (w 0x1cae3b8801e8d73 0x7a365c6cb003d 0x741ed401f8dd6 0x1bae39783da803b) (w 0xf6a009c01307b5 0x1d3437540198032 0x19f63a6867c87b7 0xd1234dc1790d35)) (q (w 0x6241aa43458e5a 0xd560c086968313 0x1a6229dc1810a75 0x60434946978302) (w 0x1a6639086a48d27 0x1aa2352c7430d4d 0x1cdc35546a78e66 0x1aae3a886ac8d53)))) (q (q (q (w 0x1ad2356c73b0d65 0x1d1c35b46b38e52 0x1ade39f86b88d6b 0x1b2a35cc7250e55) (w 0x1b8400f46c18d82 0x2f600680bc803f 0x156a365c19311b9 0x64c2a546eb8b2e)) (q (w 0x64c41f82a88e57 0xa4c14888788e5f 0xac415581910eb3 0x22bc01a81b48ee3) (w 0x41c1a74787856e 0x17c42b9479d8222 0x92430747a183a6 0xfec2f187a58b4a))) (q (q (w 0x133c40a8481090e 0x1eb616988168f53 0xa3c15547b18642 0x3dc34c47b585a6) (w 0xe2c31747b981d2 0x2056246849108be 0x182a46ec5a90ef9 0x11941a747a58f4a)) (q (w 0x1a62476c487103e 0x1ae24b4c111020e 0x17224b5c111020e 0x74c2b7496d8876) (w 0xa0c143891492df 0xd0248ac343067a 0x256c14189718656 0xd5c2424973922a)))))) (q (q (q (q (q (w 0x98c13780b892eb 0xa7401f82b292ef 0x98c11488e391c6 0x24841a1833d061e) (w 0xaec135816092f3 0x116c22c887692f7 0x25f621b83b890ef 0x174415d818b0a91)) (q (w 0x25fe23c847301a6 0xaaa4c0c2450b49 0x8fc421485b90b6 0x21e2421c6130c1e) (w 0x25e243cc1bd0386 0x9140da4979860e 0x179415982b5007e 0xad24c1c6130c1e))) (q (q (w 0x8a2471c29d11c6 0xcea4c2c2870506 0x7042b34987862a 0x215a4c4c5390b52) (w 0x10d41e3498b89d2 0x16642e1498d885e 0x26460e0893c931f 0x264e0be817b03d9)) (q (w 0x17ec28584671101 0x1e5c39489849103 0x1abc2cf49958d8e 0xa5c16046af8d22) (w 0x26660698476932f 0x14824cdc4b108e5 0x267e258899d89d2 0xb024d0c80508e9)))) (q (q (q (w 0x18c0f949a38baa 0x2676259899c934b 0x2824d3c23b0369 0x7042b449a987fa) (w 0xc8427a86229357 0x26be1ce83bc935b 0x26c624a84e5101d 0x26ce26d80ff0901)) (q (w 0x18724dac4d7105d 0x26de2e1894b9296 0xb0a4dcc5cf057d 0x17e419249bb837e) (w 0x14e42d48564937b 0x2706196833a937f 0x18824e1c4350a4d 0x16242e149c58636))) (q (q (w 0x151c3a049c78b0e 0xcfa4e4c17b0302 0x94c30f49cb862a 0xd1c23949cd84a2) (w 0x94c31149cf8696 0x26e44e649d184a2 0x152a4dcc251049e 0xc6415f49d38056)) (q (w 0x17bc1cf849493ab 0x275614a89d493af 0xac1b486350d0d 0x162c2a34687868e) (w 0x276e12882be93b3 0x21da4eec5390a8d 0x273c23a847906ca 0xc1c18286fc93bf))))) (q (q (q (q (w 0x278e183884693c3 0x15124f2c3df06d1 0x6544e949e78a72 0x27a6215869493a7) (w 0x152a4f5c307113d 0x187a4f6c3e707d6 0x162430e4325864a 0xfac2a249ef8b1a)) (q (w 0x27ce1cf856c93e3 0x18724fac5970c15 0x27de27885250816 0xd3a4ecc58713b1) (w 0xa40f749f98086 0x7400c86a493f7 0x1d4447449fd8026 0x60c4fc48e9860e))) (q (q (w 0x27fe2fc861e93f3 0x280624183f909c1 0x280e35d84db0db5 0x1a52502c01d06a1) (w 0x28261cb8a078d16 0x7400980190d59 0x22bc4a64a0b8fc2 0x406080829f01da)) (q (w 0x275a4a6c45908e5 0x169c30e49d788c2 0x120c1fc837e941b 0x283e00780ed0902) (w 0x1a42508c0190d65 0x1a52509c4f109d2 0x266a50ac4f109d2 0x60c159499b88b2)))) (q (q (q (w 0x285430e4a17830e 0x1b841828a169433 0xe641d08a049437 0xe6428684948743) (w 0x21241c083be940b 0x15b413681dc9093 0xdc1dd4a1d8ae6 0x3b42414a1f8782)) (q (w 0x288602883bc81db 0x1e7a511c0ab017d 0x1341c949cf939e 0x289e0e382c2944b) (w 0x28a620584070ac9 0x722515c3830765 0xc405f4a2d871a 0x13cc2924a2f8182))) (q (q (w 0x108424983a889e7 0x34409f449380be 0x28ce21b851c9463 0x6d251ac0f90569) (w 0x10e42924a3786e6 0x30401880a09473 0x2840614031817e 0x11042994a3b8106)) (q (w 0x48251fc509147b 0x15c0584a418106 0x2916213826f1487 0x282213c4271485) (w 0x8f401c83ff02b2 0x291401cc0bb0182 0x20c29985350242 0x4543af4159889a)))))))) (q (q (q (q (q (q (q (w 0x1b8c3ae80df1236 0x184c25784d5099e 0x256c1148343047e 0xb4c3aa832b064e) (w 0x1c843b489790ea6 0x98c187828a847b 0x25a211fc3070686 0x18342f0855b06ee)) (q (w 0x8a41a185a30476 0x1d54195832712b6 0x56411f875305a6 0x1c843b48625047a) (w 0x8f607a812082b3 0x5643b54a4380fa 0x2916312892082b3 0xb4c3a98a478ed6))) (q (q (w 0x48403e89690eaa 0x20643ae4a498e42 0x25a408a80f70ebe 0xc1c3a982d30eaa) (w 0x29243b58625067a 0x1a620acc70302b2 0x1d4c52181050216 0x564086875505a6)) (q (w 0x14441e6845082b3 0x1d7c40c87029493 0x4545244819822a 0x133c29a852f0836) (w 0x25cc08688190eba 0x56439087690c4a 0x2a4222803882b3 0x1a6411f801900e6)))) (q (q (q (w 0xc1c07380f5067a 0x18943908769148a 0x1d4a11fc4d3098a 0x5643aa823f05a6) (w 0xd0c1318960847f 0xb4c3a98307067a 0x1d543908769047e 0x1d7a0acc62502b2)) (q (w 0x43c381423f8226 0x14e029891e9033 0x188a0acc1590ed5 0x25a43aa491f92b2) (w 0x147a4acc0f705a6 0x13bc21c8173095e 0x1c0c3ad86c3090e 0x1d7c03e8079006e))) (q (q (w 0x1d5408a8969021a 0x4840ac876105a6 0x10e43ad451f92b2 0x292608a88ca92b3) (w 0x200a525c4370a49 0x1d8408a875f1492 0x147e28f875d02b2 0x1722524c0790241)) (q (w 0x1dc1a94a4d887a 0x147c1698754949f 0x1a6414f88068a3f 0x218418280511232) (w 0x1a62430c51f0ea6 0x484082810b00f2 0x16ac1c3856494a3 0x29562d4862294a7))))) (q (q (q (q (w 0x294407a80e70d31 0x5d438186c30216 0x13bc4014a5182e2 0x42452bc7030ebe) (w 0x44c52b4a59820a 0x25643614a578216 0x3d40908a4300f2 0x149c52b8a590d32)) (q (w 0x21843718a510972 0x1d8428f87530eba 0x1dc090486182b2 0x1d6a4acc04306fe) (w 0x29444ac83731126 0x27e425784d70dc6 0xa7c2ff881f1366 0x1d8415a82bb0bd6))) (q (q (w 0x1d4c43080f902b2 0x147c3a983070a3e 0x10c2a881b482b3 0x154602881208a3f) (w 0x28da0acc1590ed5 0x22bc0da486186ea 0x5d421e852692b3 0x16c42fc88369367)) (q (w 0x122c3118621081e 0x29462fc8620946f 0x5c452bc4f51495 0x296e1c188bc94b3) (w 0x77405582610171 0xbec4c2889484c3 0x29762d7861c85f7 0x16bc1c28411082d)))) (q (q (q (w 0x105e230847e8823 0xcea17dc2fb1219 0xdcc23f490d930a 0x29861af847894bf) (w 0x298e24c849d08e9 0x29960be817f057d 0xd0c19e82e91095 0x29a631287b694cf)) (q (w 0x1042404a6b8a5e 0x1ec4384a6d88fe 0xad414f89f894df 0x29ce2428a718576) (w 0x229253ac0cd0689 0x29d253bc3470692 0x29d253cc48114da 0x29e43cf4a7581ee))) (q (q (w 0xd2c18686e91122 0x29f60b9889694f7 0xd1404884f50d92 0x4c409981610e12) (w 0x224423b86e901a6 0xd2c53d8a790f3e 0x1edc25284a9068e 0xd140d785a48267)) (q (w 0xad415d829f048a 0x39c07a83448953 0x1dbc18386110952 0x129425583cd0266) (w 0x29ac3d341338f6e 0x4ce25384a50266 0x129e07e8375090d 0x12a61a683470a89)))))) (q (q (q (q (q (w 0x29ae1a58349091d 0x14b253cc1a90575 0x11042964a7b8852 0x17bc4f94a7f8a0a) (w 0xd2403183b49503 0x7d42b74a83868e 0x740098344950b 0x2a2606f82aa950f)) (q (w 0x1e6a545c4af139d 0x10e41dc4a839506 0x1e6c09d84d10f4e 0x1e403e810f0d92) (w 0x29ac3d1812100c6 0x29d41a380d1068a 0x6c2099c1331516 0xc34309413b848a))) (q (q (w 0xd2443683b48d93 0xd12546ca75068e 0x2a343cd837501a2 0x48253aca75090e) (w 0x2a0c1a28a8d80fa 0x26aa541c12101a2 0x183a547c34d0692 0x26645414a91861a)) (q (w 0xd1c1a58a750f3e 0x106c54341338266 0x14d4297848707e2 0x299c15d4a758f66) (w 0xa7c0d3834494cf 0x1212541c2b50576 0xdec2424a938aa6 0x2a5e1b98482952b)))) (q (q (q (w 0x175a54cc4db0c21 0x2a6e1a6834b0bea 0xcf254ec4450a65 0x98c42a4a9f85d2) (w 0x1ecc396833d0686 0x12041fc848290ab 0x280650084809543 0x1252551c07b0241)) (q (w 0xfec2d24aa580be 0x2aa620d8018954f 0x2aae21484e50a55 0x21fa556c3730aa9) (w 0x81a557c34b0692 0x181c15a4ab180ea 0x3e42ff84870bd6 0x2ad623089b49567))) (q (q (w 0x4f62fe84ab0279 0x1184255c0f31089 0x2ae614785d6956f 0xcea55dc34d0696) (w 0x44c3d14abd8652 0x248255fc133155e 0xe8c1df4ac181f2 0xb9c08581389587)) (q (w 0x1e9c26786250c1e 0x4cc00a813d157e 0x4ce312852e802b 0x4e61a3834b08ed) (w 0x37c3b7830714cd 0x1ecc312813901a6 0x1e9c00a879f0dd2 0x2a7c42a4015957e))))) (q (q (q (q (w 0x1354312830d0c26 0x5655f87a7002a 0x14d429783fb1551 0x24ac30941398c16) (w 0xb9e53587a2827b 0x13444e748558226 0x543db4a67895e 0x29ae1b98486802b)) (q (w 0x645434a9f81f2 0x1ebc5478756950f 0x80c1348340951f 0x2a1e3d98a869553) (w 0x2a3e2bc857f151d 0x156255fc465152d 0x14242964ac58a7a 0x3d442a8344958f))) (q (q (w 0x29143db4ac981ce 0x20ea564cac90e5a 0xa241a14acb8c4a 0xd1c1a58998959b) (w 0xc343db49998f3e 0x299c4cc801502be 0xd2c06f84769333 0x26643744a67868e)) (q (w 0x2b243b7879f14ce 0x118c09c8a749333 0xaac069848712ae 0x1ecc3db860f05da) (w 0x2aec2fa82d3051e 0x2b243b7899914d2 0x133c3db41398f0a 0x182a09cc9990272)))) (q (q (q (w 0xfc41fa847f0bc6 0x29a603e83bc9333 0x22d2384c3210e11 0x18fc338423b8476) (w 0x281438489b08ce3 0xd244df87af0bde 0x29dc3cd83990f0a 0xefa384c1390f4e)) (q (w 0x3a41e88077151e 0x1eac1b98a9701ee 0x29dc3cd83990e12 0x4e43d387850e5a) (w 0x135c2648a8708c2 0x4e455787a68e13 0x1c2638487a30e5b 0x3e418388551505))) (q (q (w 0xb5416987570ede 0x219a384c7850e12 0x1c243db47af8642 0x215607c81208e13) (w 0x57a384c7091515 0x17ac40f49b181e2 0x12a62cb84a8903f 0x34c448883d0f3d)) (q (w 0xbb418687b50dd2 0x1edc09c87a70696 0x1e14384872d0f46 0xa3c54d87090c22) (w 0x12a625487850f6e 0x11a43c2c4b9139d 0x20f24e7c1390f4e 0xc444d8483d81f2))))))) (q (q (q (q (q (q (w 0x1dbc3db8709002a 0x1e143744a058952 0x1dbc41e879f140a 0x4e43d387ab0952) (w 0x12a639687a30e12 0x57a20bc373082d 0x1ba423b80d3061a 0x541a3834b14ce)) (q (w 0x29dc3cd84170f3e 0x12a43db81390f4e 0x1e16384872d0f46 0xc1c4d889cf0dd1) (w 0x1e6c20b879f002a 0x1edc09c87a714ee 0x1c2439687a30952 0x45400ac7850ede))) (q (q (w 0x156409d85548273 0x4e4173413b8bce 0xb9e0748abe8273 0x14c2254c0f71519) (w 0x133c23f46e98852 0x1cb607c82b68e13 0x1e1601b80410241 0xada3cdc0f913c5)) (q (w 0xb0a3d5c1a901ce 0x7435449cf9022 0x28163ea80190026 0x299e07380f50d51) (w 0xaca133c2670b71 0x20ca53ac1a9053a 0x17c4167483384fe 0x10423e838094ef)))) (q (q (q (w 0x15c42f783a88703 0x12641e34a838ade 0xc7c41b4a8787d6 0x10c0d84a8b8632) (w 0x1e8629e87a0951b 0xb6410b867305e9 0x38431a4a8f84ba 0x111c00c4a9b81b2)) (q (w 0x20441604abb8882 0xfc0198200957f 0x1d663ac82aa9593 0x2b3e21c81730a49) (w 0x20ba3d0c57b0f41 0x26ec0ce482f899a 0x198c32f86330c9a 0xb0c026848e95a3))) (q (q (w 0x2b56203839495a7 0x24da56bc3830921 0x13d42904ad981ea 0x5f41c4856895b7) (w 0x16a42b345698302 0x2b7e1af854895bb 0x1a6a570c18102f6 0x278c07380f50222)) (q (w 0x3d434d4ae38e9e 0x75c4794ae581ce 0x2b9e27786fe91e7 0x2b72415c82b0919) (w 0xb0a56ec18102fa 0x5fc0be871f05aa 0xb0a574cae30e4e 0x1832575c17f02fa))))) (q (q (q (q (w 0x29d4576c4d30b4a 0x9fc419896105d6 0xc1c1a1833d061e 0x18943a4817915d2) (w 0xad40d0888292c3 0x220e3a481790576 0x202a4f9c53d13e5 0x3c4403888310de)) (q (w 0x754572888290df 0x22f439c488383a2 0x3e45728735074e 0x202c2ba82b50706) (w 0x147245ec9610e7a 0x2ba63088ae5895e 0xad439c85e509da 0xd5c39a80f91252))) (q (q (w 0x10dc2a48ae10b2e 0x15ec39887411392 0x1cf40c0817b0afa 0x296c39a418192c2) (w 0x17bc07c85710e72 0x202c45e82b50bb6 0xb5438f88830302 0x258439e8ae30e4e)) (q (w 0x202e0ba88968e83 0x21bc14486df0d7e 0x258439e81810676 0x253c4c9486f860e) (w 0xc5430d886f0e3e 0xc1c2d3874114ca 0x2b8c3938add0e8a 0x171c21e86be8e83)))) (q (q (q (w 0x264a35fc2710512 0x9c435f871f05aa 0x6040d082028d7f 0x299416a871f1106) (w 0x1d240bc83150652 0x1afc4d686ff060e 0x1cf456e87450e82 0xcec571872712c2)) (q (w 0x1c9c18387410d7e 0x1d3c4b0873d15c6 0x80e07c88d28303 0x1c9a080c4650201) (w 0xbe453a46bf95d6 0x1d0615082ce8dff 0x135423a80df0dbd 0x1b7e0c08723095e))) (q (q (w 0x200a428c2ed10a1 0x1894297886f89ca 0x1b7e3a784570dbe 0x220e200824b0b49) (w 0x22f60868ae71005 0x22f439382d30585 0x604391817f02fa 0x12dc4e1417d8e7a)) (q (w 0x5f636f817c917b 0x239236fc5e30909 0x19c407242818502 0x834004800505ea) (w 0x13b429040058426 0x5f40028151028e 0x5fc002c2a9055a 0x260c0872302f6)))))) (q (q (q (q (q (w 0x1e92106c41b0a69 0x144423185fb14be 0x14d44cc841b08a2 0x5e44b98133021a) (w 0x1cf4109c4cf0e92 0x1cd43a784890012 0x26575872702fa 0x2600486250e9d)) (q (w 0x1cf2338c3e10981 0x5ec0bf8009000a 0x21fa002c1810e46 0x264fb84070b9a) (w 0xeaa0bdc5f111e5 0xefc1e184190222 0x1cc404383730afe 0x1cd4244855f0ad2))) (q (q (w 0x1c9c16b871f02fa 0x604391800505a6 0x21cc0d5869a82ff 0x15ec29e82e70746) (w 0x1a6e02f83a88ad3 0x15ec2b784230ad2 0x17c43d0853d03a6 0x15a40bf87448ad3)) (q (w 0x1c7c0be87350912 0x14169872705ae 0x84a0bfc1810e46 0x240c41542138c4a) (w 0x17c416785e90922 0x16ec574456989da 0x1884311895b0bea 0x13b42b483150656)))) (q (q (q (w 0x165c56e874503a6 0x1d240bc817f1392 0x84c39e82d70e3e 0x1c8c00282d30e4e) (w 0x1d3c0be87350302 0x45439340058912 0x5f6138834282f3 0x1439c81150d7d)) (q (w 0x84e29e882682ff 0x5e235fc271067d 0x1c8c002873905a6 0x4f2002c17f0302) (w 0xd3429d413d89a6 0x5fe1a6869282f3 0x1a5a0c0c34d06a9 0x5ac213434d869a))) (q (q (w 0xd561fc838082d7 0x26621c0c0f914cd 0xc144d8442787e6 0x1a4e2c38a868a77) (w 0x402109c57b0425 0x3e447641018036 0x1abe2c386ae8d2f 0x25ca38fc27f1551)) (q (w 0x13ec20847238c4a 0x15c42ed85748823 0x15d614f87aa8ae3 0x1042393c465141d) (w 0x1044244411885a 0x64c1b74731877e 0x12c425b83c68e6b 0x1cf629c83128e73))))) (q (q (q (q (w 0x3fc188890f1081 0x220c0b0474589b6 0x1d3e0e088c08e93 0xab23d5c1810bad) (w 0xfec30948278336 0x944453856687f7 0x1d41a9425184a6 0x60c2f580350f0e)) (q (w 0x220e1c485649083 0x1e3c3f389910ec1 0xecc22a8974914f 0x1fcc4fe48e58916) (w 0x23ce1c5848e91db 0x123a481c3f50b49 0x16642a2490f8712 0xb0a4b0c5d106b6))) (q (q (w 0x18f40714973852e 0x67a4c9c0050c52 0x3d45244999845a 0x3e44ac872c9363) (w 0x270e07c8aa292b3 0xf5c1a784e10909 0x13b438849c98796 0x21044e449f789ea)) (q (w 0x217a420c18301f2 0x283e27e89fd8642 0x1ada0e7c1cf0401 0x1c9a52dc10b020a) (w 0x234c1bf4a658aea 0xad42f58aa10906 0x482533c0f914f2 0x21020ffc0f903fe)))) (q (q (q (w 0xc1c4e182071562 0x482420c1a9060a 0x21c39341fb83f6 0x7ec0d482071082) (w 0x7dc09041fb81f2 0x299c07c81ff03f6 0x73c11441f79386 0x27241ec80751066)) (q (w 0x61c2f5829f1402 0xbe418281f7056e 0x3e45338303060e 0x5d436e41cf9386) (w 0x5cc35d41f78d7a 0x1b320fbc1f702e2 0x10dc21e87c7130a 0x4c00e86c083f7))) (q (q (w 0x14ba0ffc6d90032 0x127428e420d841a 0x9642e342f98936 0x173452e449b849e) (w 0x171c11886ae893b 0x166c41b47278b86 0x142a4854707d2 0x17bc1cf81289083)) (q (w 0x272619082c49387 0x28062fb84f70c39 0xe52406c80d0c3d 0x13ec41b4a5d8d1e) (w 0x4a533c00509ee 0x182a53ac44b088a 0x1482543c7a50b46 0x49a550c52507c2))))))))) (q (q (q (q (q (q (q (q (w 0x142d94127800a 0x1dc600287708b67 0x18a243cc00510f1 0x140054629800a) (w 0x21de00288768017 0x18ba31ac0050c69 0x14319462f800a 0x198e00286628c67)) (q (w 0x197a332c0050cc9 0x14316465f800a 0x196e002865a8c5b 0x205210bc005042d) (w 0x144ef4815800a 0x20de002883693bf 0x28da343c0050d0d 0x145474a37800a))) (q (q (w 0x2a2e0028a8a951f 0x2a6a3acc0050eb1 0x145684a9b800a 0x18cc32b81ca800b) (w 0x2ac633686a09553 0x128c28746718ce2 0x143e2bc89f28947 0x15ba4f9c6330cc5)) (q (w 0x2b4629e81d30af6 0x2b763ed81930ebd 0x18e2570c0810401 0x10dc2e346398c52) (w 0x4c00c86b695c7 0xf1a573c7eb003a 0x174c2b34ae98c6a 0xfe41fd4aeb8586)))) (q (q (q (w 0xfee0c982ac87f3 0x582577c5e50c15 0x2282125c24b0492 0x24c05c48a1830a) (w 0x170a578c079130a 0x2bce2d7861d0812 0xd7c23b82a70a95 0x13ec1c2848a95eb)) (q (w 0x2be60cc82a895ef 0x17bc0ea83a70ae5 0x13ac273869495f7 0x2bfe1ac8ae895fb) (w 0x121a3c2c78506f9 0x15da580c37501ee 0xcdc1664b0383a6 0x27c0ad42cd8666))) (q (q (w 0x48433e808301a2 0x37c37d89010aa2 0xcce1e7821f01a6 0x2c162c785950c19) (w 0x2b42583c10f0661 0x15e45564ad18be2 0x1e5a556c5930b1e 0x28aa584c1150f5a)) (q (w 0x17c44b74a2b86ae 0xb2407c884692df 0x17fe2f585fe9617 0x3e42a882b514e2) (w 0x16440fe8a8494e3 0x1842b641fd8b26 0x27e40fe851f0ade 0x177c2f5829f0906))))) (q (q (q (q (w 0x164410f82bb056a 0x62c15940618b26 0x1a54345839483fb 0x8f648c823c93f3) (w 0x19f2542c10b0cf9 0x32c0904b0d8226 0x41c088867c8197 0x2c460e08886961f)) (q (w 0x2c4e0ba84b90a4d 0x1e5a08bc1170cf9 0xb3e0dc81c1059e 0x282c586c0cb1619) (w 0xf641ea83cf10a6 0xaec3c04b1580c6 0x1f5458a80d30666 0x157c2c0837306ee))) (q (q (w 0x62c2ab855b06ae 0x164c2c781ed03e2 0x3dc5874b158ed2 0x18c1e781210f0a) (w 0x282c08d8116962f 0xddc3ea833310a6 0x227c3c08b1706e6 0xf541e7821f0a3e)) (q (w 0x2c3a08bc35707b2 0x163c08b85570086 0x1da40e087970b26 0x48401f8b0e822f) (w 0x163c03181170ab6 0x1da40e087970b26 0x46e2af8580822f 0x156c08d8377161d)))) (q (q (q (w 0x45c0f9818b0aae 0x9c458a81c10f2e 0x1da43f985930b1e 0x184431341178672) (w 0x2c2c14d880709be 0x77c16482d70f02 0xf3c2ca8339022e 0x45e3b4858f07b2)) (q (w 0x2c1418684df0c15 0xf3c2ca85130ffa 0x159a08dc58f07b2 0xaac14685d3059e) (w 0x1ed450587970be6 0x12bc06f85a91236 0xc1c30586fb0f02 0xf541e78595061a))) (q (q (w 0xbb40ef858f07b2 0x46c3f5833d0ffa 0x45c3b482cd0faa 0x156c1b985808237) (w 0xb3e2c9858f0aae 0x173c21a862f1431 0xaa42e381c301aa 0x8457381ed0562)) (q (w 0x1e040d884cf05ae 0xc1c30582ed0df6 0x165410f8b05061a 0x16141ec83d5079e) (w 0x62c3b487b30b1e 0x46c16787fd0b52 0x45c3f9855f04e2 0xb240e089c8822f)))))) (q (q (q (q (q (w 0x43c08a871b0f2e 0xb540e081f08237 0x282c08d8768859f 0x46e1e783d507b2) (w 0x88c3fe88e91609 0x147e4f587fc8667 0x18c0658a431509 0x7044e482cf0e36)) (q (w 0x45c13889490f8e 0x1e5c0e082c90236 0x23d40da48538ed2 0x214c14d821f0a3e) (w 0x1a1a0dac1170a7e 0x12341c482ad08be 0x13f440184911022 0x7b40e1810d0e36))) (q (q (w 0x9c439e89dd07d2 0xb5c08b81930236 0x46e0da87810ed2 0x7b228fc0f70241) (w 0x46c3cb81c105a2 0x9c40da87810326 0x1f5208bc769022e 0x2c3c385807b0a3e)) (q (w 0x1ed438587968237 0x133c46987d501a6 0x10f421d87eb0f8e 0xbb447487810b8e) (w 0x1654138860d0c16 0xa240ff858f0446 0x16a41e783d907aa 0x171a0dac1170ffa)))) (q (q (q (w 0x6d43128ae7087a 0xf5414481ff04e2 0x45c2d483cf07b2 0x64c0f941178ffa) (w 0x1c2e2be828a836b 0x7ea429c63514b9 0x15da0fdc2270e9a 0x155244fc5f115ae)) (q (w 0x4824a4c5930b1e 0xd5c23b89c981a6 0x2ab43ea80871292 0x182a50cc1170fee) (w 0x1c6a52ec58f0b2a 0x1fca542c4f5021e 0x62c0c98b058aae 0x2c2e2c9858f03e6))) (q (q (w 0x2a362ab8a8d0aa9 0x2c562c9858f043e 0x28643f084570fa9 0x164c2c88a81155a) (w 0x155a50cc1170fee 0xecc1c1857103ea 0xd5c50c87c70876 0x164c2c785911292)) (q (w 0xa240ff81170fee 0x7d61e783d907aa 0x1e5c4a4c2d31181 0x1fdc50cc1b903a6) (w 0x6dc1024a81822e 0x15c45418055001a 0xf542c8821f1502 0x7d408b87f70b26))))) (q (q (q (q (w 0xfc4694055854a 0xa9410f8205036e 0x7d402a8a19010e 0x2c1202ac1170fee) (w 0x6e40f6888d0316 0x164c3b482d70b1e 0x2866069886c83eb 0x2c543cb88ed0e6a)) (q (w 0x2c2c0fa856f0be2 0x9c402a876905ae 0xf641ea83cf0b22 0xa9408b87f70b26) (w 0x7d606c87d480ab 0x2a0614782d10585 0x18c0f389c906dd 0x175a4e4c7691502))) (q (q (w 0x117c2468b058c32 0x1c6c0bf810f0fc2 0xb0418c83210cbe 0x2a040dd828f0b0a) (w 0x7cc0c68193022e 0xb02585c27105a2 0x2c2c4048b158632 0x7cc0c9818d0322)) (q (w 0x9c454081bf1392 0xb4414787b30b0a 0x13f424849c98ed2 0xe0c3f0871b1617) (w 0x17c42bb8115021a 0x164c2c889c90f2e 0x24c24e4c1170fee 0xb5c0f880630a3e)))) (q (q (q (w 0x2c3c13881b90ed2 0x2a043cb49319392 0x1da44e481b91262 0x2a3c0a8851c9263) (w 0x18941608ae70c36 0xdbc15482ed067a 0x12324e4c2d3051e 0x19843f0845f09ee)) (q (w 0x15dc32985ef0016 0xecc03283830396 0x27240cd85430772 0x16442d885af1182) (w 0x16141ec83d5079e 0x10ec3fb87b30b26 0xb4c3fe859b0b32 0x17242e381f903c6))) (q (q (w 0x7fc2be87c70876 0x15ec47682710512 0xf3c1ec80551262 0xb3408b87f707aa) (w 0x45408883a89183 0x23043cb85f10aee 0x154498857d03f2 0x1fdc2c983d50b22)) (q (w 0x2b642c14055822e 0xa6c53b81d3161e 0x1fdc16680550f02 0x290438542cd822e) (w 0x3d4111821f059a 0x1e0408b87f7161e 0xe0c58542cd80aa 0x1f8438d82cd0ada))))))) (q (q (q (q (q (q (w 0x16442f88115021a 0xb3608b87f70b26 0xd42460c1df02b1 0x43c1d48a43020a) (w 0x1e02498c3d50e9a 0x1e5a498c93100aa 0x1c6c3f082cd141e 0x138c29749319262)) (q (w 0xc1c18283390926 0x1d340848351047a 0x24c41cf83d9079e 0x1543c081170fee) (w 0x6bc0848350847b 0xd5c1af87f30ab6 0x8f43f581fb0766 0x164c2c7874d08d2))) (q (q (w 0x1f1c02a87810706 0x45c3fb8931073e 0xe04474806083f7 0x1543c081fb0faa) (w 0x17c08b87f70446 0x17602e81dc80c3 0x7e62bb856d03f2 0x1fdc2c982230b22)) (q (w 0x7ee1668061022e 0x7ec2ef88e90569 0x88c02a878101f2 0x12bc30887fc83f7) (w 0x23a415a80d308ea 0x177c2f787e108ae 0x8f62c782230b2a 0xccc31284df0c21)))) (q (q (q (w 0xf641e785950ffa 0x8f40fc43398b1e 0x164402a82cd0f02 0x45c3fb85930446) (w 0x1560fd87d500c2 0x10602080cd06a1 0x1862c9859112dd 0x1c2208bc8b7057d)) (q (w 0x118453641f988c2 0x17c458141fb899e 0x121211ec5930b22 0x17c1d542cd922e) (w 0x8cc11b854687b3 0x138e0e0888c8927 0x1a3a3a6c0830781 0x18e403849178c6a))) (q (q (w 0x18e61c888f080e3 0x2c32478c5df0565 0x4244d8867d00e6 0x25be18286fa9263) (w 0x26fa4e4c1e50acd 0x4543f04a818712 0x2c0e276851c951f 0x166441b4b0b886e)) (q (w 0x64c1544b0d8b36 0x2c6601f81b0962f 0x251a58dc2ed0555 0xf1a1c8c1c30722) (w 0x6fc317494789f6 0xc343084b1d8cbe 0x1fdc1c1823c963f 0x29762678a5c9643))))) (q (q (q (q (w 0x184a591c5b10cbd 0x11d415584af05da 0x8f42be869a964b 0x170a030c3d500c2) (w 0x2c9e2e3823d8462 0x12dc2934b29931a 0x2cb632d86529657 0x72a597c3e10b91)) (q (w 0x18941994b2d965a 0xcb416543338ffa 0x29743ea80550682 0x135436442cb8c4a) (w 0x115c5924b318c4a 0x1e02592c28f0b1e 0xcfa599c3330f6a 0x1f8459982ed160e))) (q (q (w 0x2cc437d80df164a 0x29743ea82cb0f2e 0x163c11382230c4a 0x1ff4199878100aa) (w 0xb04190871a8597 0xb2c3f54a5d821e 0x1e5c08d88c08597 0xb2c199878105a6)) (q (w 0x201c19c411b8fd6 0x1ff414d83070f36 0x21fc5038ad48597 0x262c21a842f037e) (w 0x147408b880514aa 0x184419d84af062a 0x163c2c28595060e 0x46c27680550f66)))) (q (q (q (w 0xccc2578b0a8667 0x1e5c3fe83070c22 0x46c2c785950596 0x200c3ea43338ed2) (w 0xccc3f5c1cf0673 0xcce08d84ed0a26 0x239c503c5cb0acd 0x2c8443f4b258b52)) (q (w 0xc54590c80514aa 0x1455681f49667 0xa40c9818d0fe6 0x1ecc2c287b50552) (w 0x2a6419c41f5851e 0x163c2ca82f10df6 0x7044b9433985da 0x64c0c687f7000a))) (q (q (w 0x1ed415481f50052 0x7d614787b30b0a 0x6fc22f802113e5 0xb0c246867d0672) (w 0xcfc082810b0c4e 0x1543d9858505da 0xa3c08d84ed0a26 0xc6418a83330f02)) (q (w 0x205432f4339863e 0x7d4014818d0f8e 0x1ecc2c287b50552 0xc64147811b09da) (w 0xccc3c08339063e 0x1fcc0c9884083eb 0xce63d985850af2 0xc343da81490df5)))))) (q (q (q (q (q (w 0x292c257861105da 0x13b42c785951616 0xce43e385858236 0x1fdc1c1840f0ae2) (w 0x6ec43f85cb0bf2 0x188458887fd0372 0x221c40286231316 0x1644086879703ea)) (q (w 0xccc3c0811b09da 0x22ec3ea41f58ed2 0x181c37d8b0102e2 0xcec1a08627061a) (w 0x2c3c08d851300aa 0xc3437d47b38e36 0x144c525862702e2 0x1f1c19d83410236))) (q (q (w 0x1e5c27680550f66 0x1e0408d871b0f62 0xce42b646fb8666 0x29542d887f70be2) (w 0xce631185930b22 0x113c2578b1f0061 0xf3c2ca821f1616 0x144c02a858f07aa)) (q (w 0x15dc02c87c70236 0x1ffc36c87f70be2 0x103c19c87c7159e 0x21fc2e585f90706) (w 0x188c4c586210ffa 0x1e5c37d8315100a 0x1da40fa871b0f62 0x13b42c983d50b22)))) (q (q (q (w 0x16619987810236 0xbb43da80d311a5 0x81a0fac0550676 0x29540dc87f70afa) (w 0x1540fa8315110e 0x16143fe41f5810e 0x4343cb81f50f8e 0x13b4199878100b2)) (q (w 0x2c8419841f58236 0x1640fa86fb062a 0x46c27682270446 0xb243f5876880b3) (w 0x46c2768513021a 0x4343cb41f580b2 0x1e0210fc05905a6 0x1f1a0fac21f03ea))) (q (q (w 0x16a43d985cb1106 0x46c0fa84ed11ce 0xb5c3b480610fee 0x16424482cb0f02) (w 0x1e0416b87691666 0x16408d84ed0596 0x1da43f5878080c3 0x1843cb82c905a6)) (q (w 0x46c28984ed00b2 0x18604180c080b3 0x7d628e84af02bd 0xcea10fc059151d) (w 0x46c02a817512de 0x1b62198c11b112e 0x1f84198c3311262 0x29743cb433380b2))))) (q (q (q (q (w 0x1e5c1998781051e 0x1643f08315043e 0xce408a82c88673 0xb2602c87e10ed2) (w 0x1643f083150661 0x6e403d82008663 0x44c08482c30cfa 0xa3c154818b00aa)) (q (w 0x1643f0821f0f2e 0xb2619887810592 0xb24169821f0f2d 0x2c1a10fc3310f02) (w 0x1643f082270446 0x1f82111c2cb0666 0x1e0410f80591612 0x8dc2e4421f8446))) (q (q (w 0xb262578a32844f 0xbb402a89870581 0x1e5c14782d3043e 0x1e0402c87e1022a) (w 0xd7c41040558446 0x1f845428054843f 0x18ba02ac11b00b2 0x1340f8405981c2)) (q (w 0x171a08dc3950096 0x123a111c4130812 0x1a4c2a242cb881a 0x27c4239433188e6) (w 0x1a8425f433386ca 0x2b5424543398cda 0xf561b28472879f 0x26444b9858915d1)))) (q (q (q (w 0xb7c14c44138382 0x7cc12781cc8b0b 0x1340f7458f83de 0xc1c31289828b23) (w 0x67c10782988b27 0x18442fa861c841f 0x7c410581cc8b2b 0x19b62c78999033e)) (q (w 0x27041a186250e25 0x26640f8467d860e 0x278c3fa41f183de 0x85c33946d98f22) (w 0x1bee117867385ea 0x1c9c32c85630b1d 0x1c6e0f78349078e 0x25ea3b4c0770d55))) (q (q (w 0x1bcc3c0c0f1060a 0x1ece078884c8f2f 0x1f1e1b0838515d1 0x7cc38d827b087d) (w 0xc1c3128342887f 0xcf42fe884a8e37 0x2b2c312871b0566 0x6f441b47d5860e)) (q (w 0x103c2e1438f871e 0x76c2b94407880e 0x183c445833c83b7 0x12d425e8ae88fc3) (w 0x8c4fd44b581ba 0x8c01481f28fd7 0x16342c585d68fe7 0x1ff61ac83c68fef)))))))) (q (q (q (q (q (q (q (w 0x1e3c3128a171241 0x197a410c9e3060e 0x17e44e2427384e6 0x220e196833c909b) (w 0x2942445c5b10c45 0x63440449318632 0x1882404c193051e 0xdaa4b7c5f905b2)) (q (w 0x1a8432e8683070a 0x1a0e1f384bf0d3e 0x175a350c69102f1 0xc34373497b82f2) (w 0x9e413a865e9307 0x9ce13b82729323 0x9cc127807103dd 0x7b409c862f0cbe))) (q (q (w 0xdba13bc13910f2 0x11ca4e0c0e10322 0xb8c2eb47fd8ffa 0x135437c42e3857e) (w 0xe2c3e349c58fd2 0x27c624787c786b2 0x1646247804b0b21 0x126419c83eb165d)) (q (w 0x43438e49fb8446 0x19e41924a5d8f32 0x163410a82110b12 0x84625f83390d3e) (w 0x1c4a10ac067076d 0x13b427e84e50266 0x1ba42e14325821a 0x19e62c385890fd2)))) (q (q (q (w 0x139419281330f1d 0xbc4158432589da 0x434389469f831a 0x11d425783248dd3) (w 0x21a2192c80308ae 0x13ec27b845713e2 0x19e24f8c0d901c2 0x1fa44e286798c4a)) (q (w 0xd0419686dc938b 0x18943744a8590d6 0x13540994a85950a 0x9c4542878f0dce) (w 0x27c41ef83e90b92 0x37c27e84ed09ca 0x4b40488a1093e3 0x57c0b084450262))) (q (q (w 0x1b9c36386250a62 0x2a143c787071306 0x27ec1ee827104f6 0x27c423984af0422) (w 0xc9406980df138a 0x13b4272813908ae 0x200c27d84f709fa 0x24cc3cc421180aa)) (q (w 0xa4c31a42118422 0x1b2c15683670d26 0xb2c0c9847508ee 0x9da192c13908ae) (w 0x127c2eb859b0522 0x214c1e3853913ba 0xd7c1b2848f081a 0x2a6c06c80e113b2))))) (q (q (q (q (w 0x64c2c88139064a 0x12fa499c45705ae 0x11cc4f6849915fa 0x2a6c31786a31266) (w 0xc9406f80e101b2 0x8440c989d90b22 0xb5c401813908ae 0xc96341848e8423)) (q (w 0xbbc0a280c91011 0xaac56987f71382 0xdbc22b8475051e 0x13b4192414585ae) (w 0x11d423b8a63028a 0x115c14787f71382 0xb0c0e08852828b 0x70430c87aa864b))) (q (q (w 0x2a6c341c2c30582 0xa3c5698803028a 0x4e410882d708ae 0x1eae13d8176828b) (w 0x12fe4f68499097d 0x11cc1b284f7128d 0x115c14787f7097e 0x2a6c35180df0326)) (q (w 0x1ce41ea44bf8272 0x18bc25f84eb15fa 0x64c1b780d91536 0x27043fb8ad3028a) (w 0x4e422b8211051e 0x228a0a2c2d71006 0x19c1da421180ce 0x7042b543d58716)))) (q (q (q (w 0x243c1d8866c897f 0x27fa1d8c36b091e 0x195c2c781ef0ac6 0x161424781390d22) (w 0xc01680270532 0x193c32b867f0762 0x298c09c86910cba 0x115c23a847707ce)) (q (w 0x83a14cc4570596 0x102410a420f8c9e 0x1a14348836b081a 0x1c0008591041e) (w 0x11dc53183e70532 0x83e09c845708ea 0x1fb43c789eb0ef1 0xa662768802842b))) (q (q (w 0x278c07381110d6d 0xa643f6878f0ef2 0x1de456c81df028a 0xec60ef81450fca) (w 0x514401820f0532 0x19e43f4420f851a 0x115c23a84af0972 0x1e543d986f909ca)) (q (w 0x514401877f0ff6 0x494064420f841e 0x18542d4897a8193 0xb2c4798868824b) (w 0xebc24742cb8002 0x1a4443481250e4e 0x11d409c87f707ce 0xebe22b847714c6)))))) (q (q (q (q (q (w 0xd84013843f091d 0x198434e83af005a 0x4e43fb83e70596 0x115c23b8a6308ea) (w 0x200c27d8803041e 0x1e3c14d8778841f 0x51410781df0762 0x15520efc80309da)) (q (w 0x35c25a420f8bc2 0xec60868704875f 0x34c410843f8eda 0x200c27e8a5d09fa) (w 0x200c27681df028a 0x12d6099877883bf 0x115c23a84af09ca 0xa5c582899689d7))) (q (q (w 0x15ae1ca848e8ac7 0x5e42b1863506c2 0x7ba2c2c4fb08ae 0x25cc31a802d004e) (w 0x19b40e085848cdb 0x1a4433083c70d12 0x4e422b82cb0b0b 0xa343ea467989f6)) (q (w 0x13ac33c87f70fd2 0x11dc1f384af14c6 0x15416a845708ea 0xb2c27d858489d7) (w 0x298c1f384eb0ff6 0x4e422b847508ee 0x1f1c42944eb85aa 0x8c1dc45858056)))) (q (q (q (w 0x1a1618686e48cf3 0x6fc34ec04b03e1 0x6fc34e848e8d47 0x8a2005c64b0016) (w 0x15405e422980aa 0xca602a8328817b 0xc02325c0551129 0x154184430180aa)) (q (w 0x1a7602a88f68613 0x25423eac0551095 0x1544ad484b80aa 0x4e02a8012912b) (w 0x245247bc05512f1 0x154421491580aa 0x24ce02a89849087 0x7200cc0550031))) (q (q (w 0x1541d0401d80aa 0x243602a890c8743 0x1c8a17dc05505f5 0x154419472380aa) (w 0x251e02a8aba9067 0x2af24a8c05514e9 0x154578495b80aa 0x15602a88a092f3)) (q (w 0x22863a58a450fd1 0x46c14a864d1321 0x1a8e3448ad30d46 0x115c00585850f8e) (w 0x264446b45858056 0x186c18c817f1662 0x35c4cb85630dca 0x115c3bc877f0b0a))))) (q (q (q (q (w 0x17123e3c4fb09ee 0x197c4c886910b3a 0x186c18c817902fe 0x25cc4cb85630376) (w 0x115c3e388a10b0a 0x13ec27b80d30272 0x19e22c2c2d509d6 0x115c247467987c2)) (q (w 0x17e414a85d68f8f 0x1a243468663069a 0x1fcc1ca89b904f2 0x1a8c429434d8002) (w 0x264a005c34d0016 0xf541d783390cf2 0x4e4005834d8272 0xb5423984fb09ee))) (q (q (w 0x34c45087c708ae 0x200c0a281df09d6 0x7a40f382388017 0x1a3417983950772) (w 0xfac1f086770cca 0x6ec18c817907da 0x265c2b183390d06 0x1c06b80c712e6)) (q (w 0x34c09c88a10016 0x13ec27b814509d6 0x115c0ef82d508e6 0x12bc25a88030f8e) (w 0x514272845708e6 0xa544c8400b9006 0x31e2e185c9024a 0x1c40f489d504e5)))) (q (q (q (w 0x31a0bcc1390c5e 0x1dfc1e383df07d2 0x2c2c2848e818f 0x200c0a281df08ae) (w 0xafc30d84be8017 0xc1c15c828d064a 0xd640bc81ed0316 0x13dc06988a1078e)) (q (w 0x19240f8866d09f6 0x25cc09c86390c52 0x13ac015800b0382 0x77c16a8803028a) (w 0x19b43178633018e 0x13ac09c84570056 0x200c27d84f7028a 0x2c0e0863912e6))) (q (q (w 0x1dfa063c1df05aa 0x1fac4c983af1142 0x25cc31c80c708e6 0x34c27d800b0382) (w 0x514401845709d6 0x2e0ef82d50272 0x2a063c29505c5 0x67a005c80309da)) (q (w 0x46c2474179846a 0x158a0cfc5911332 0xf1c34a863502fe 0x1fec27b84fb0596) (w 0x2c401813908ae 0x9ce01581df05aa 0x154415cc1050d55 0x241c3c187c91486))))))) (q (q (q (q (q (q (w 0x200c244827306b2 0x9ce069800b028a 0x3741d7834d033d 0xce4328868b01ae) (w 0x4e40a283c70d2a 0x200c22b84730932 0x27c499895a833f 0xaec097803b0486)) (q (w 0x278450d853b02c2 0xf7425e86fd0f06 0x2c0a2871d033e 0x11cc257829901a6) (w 0x115c0ef82d504e6 0x200c27e880309f6 0x1b72005c00b0ff6 0x21b40f8419f821a))) (q (q (w 0x1fac31c86290c92 0x77c16a81c112e6 0x4e40a280d30016 0x90e00986b88017) (w 0x77a0cfc19f0dcd 0x200c00584ed09d6 0x1e5c3bc400b828a 0x9ce27b89f883bf)) (q (w 0x20843cc810d120d 0x122427684fd087e 0x11d406981451006 0x104c2b542cb88ae) (w 0x103413942e3800e 0x1c4b9848f0382 0x1e16a813908ae 0x9ce1838a1711ed)))) (q (q (q (w 0xb140c7831f14cd 0x2b4c0df8591052a 0x13ec34a862f05e7 0xd9c1b2800709ee) (w 0xb2c16a889908e6 0x2c09c880308ae 0xb2e52186aa800f 0x85433e803f134d)) (q (w 0x297441085930f1e 0x51427684fd087e 0x2c29f81e31006 0x1e0a10ac007095e) (w 0x42c16543258266 0xeba165c963020a 0x12f4165847705e6 0x122448387810dfa))) (q (q (w 0x12bc29f813908ae 0x2c10a82d5000e 0xb2e0f1880309f6 0x2b4c2c8828d03f9) (w 0xd7c171862e83fb 0x7f41d7847706ce 0x77c25e86950d16 0x14fc09c814508ae)) (q (w 0xb540038499095e 0x13ec14c800b042a 0xb2c18381e31006 0x2c29f82cb0b26) (w 0x2e0f18007095e 0x51400583250ef1 0xa6400384af09ca 0x7435940079006))))) (q (q (q (q (w 0x6435a400b8026 0x22820efc013003a 0x4ca0fec47501a6 0x13b43f481fd095e) (w 0x1394003877f0ff6 0x1e22b8803028a 0x2b4a0a2c57d0775 0x1f220fec28f05a6)) (q (w 0x7f454d421591a6 0x7400c82428597 0x19603283b68487 0xcea171c32f0681) (w 0x1a62179c3291066 0x822192c013003a 0x2bb2197c95b034a 0x20cc42186ff0bfa))) (q (q (w 0xc1c38d827f061e 0xcf419388328673 0x20cc4b8434d8686 0xd361a682fd112a) (w 0x2b12165c4570595 0x15840e543b78af6 0x61c0c182b687c3 0x6c00886b2856f)) (q (w 0x8a404d86b287db 0x5840af812f025a 0x8543b543ed87da 0x10360d483b6842b) (w 0x11dc1d9838b075d 0xc041f6441388ae 0xf842eb43ed8e52 0x7400c801e87c3)))) (q (q (q (w 0x15ec2ac44b58026 0x1c3444c8714897b 0x248c25e87f889d7 0x258c3e481a90712) (w 0x15fc48144bd86ae 0x14ee04383bf077a 0x2a192c0190649 0xc9c114400b8032)) (q (w 0x15ae2d685c68ac7 0x200c08284fd0e05 0x34c52185510d32 0x1daa2c2c0070ea6) (w 0x115c23a84af0266 0xa643b0886f000e 0x72a2c2c0070b0a 0x72e4b9899704aa))) (q (q (w 0x34c14c8a470ec1 0x72a14cc0070e42 0x1d544798635121e 0x1a441e3810d0cae) (w 0x1d5c27e84f70e06 0xf9c1b0880302b2 0x2bdc14c847708ea 0x115c3a985850eb6)) (q (w 0x4bc17941cb800e 0xa1414cc15f025f 0xa2404f42f38676 0xa640ad833b07fe) (w 0xce204fc12f0652 0xc7c1f042998c4a 0xce616082c30c32 0xf8637e89e30dcd)))))) (q (q (q (q (q (w 0x25fa1ffca5b0e25 0x1bf436d843b0826 0x1fd44ad809f0512 0xa643e4890712c6) (w 0x6840d383ff11a6 0x122415d8a790306 0x13b427e84fb0272 0xebc31a87fc87ff)) (q (w 0x85406e80d711e6 0x34c1ff830713c2 0x13dc09c800708ae 0x12f4247421589f6) (w 0xffc18388d308ee 0x1ada10ac21508ae 0x13b427e87130216 0xebe10a80f501ce))) (q (q (w 0xa64483810b0d55 0x85407a80e70912 0x8560e58953075e 0xcf41a182850651) (w 0xbf4419884a875f 0x18941d7c3af0616 0x104e08586b887ff 0x1de438283ff0f05)) (q (w 0x13b427e82150e4a 0xcac2b141cb8396 0x72e0e58802842b 0x2bfa25eca170531) (w 0x1424121456386c2 0x7541f645858a06 0xffc3cc459183a2 0x1c322c9c78f0e52)))) (q (q (q (w 0x4343814639821a 0x1c5a328c7550c93 0x123c48783830f42 0x434099871c8cdb) (w 0x19e627e84e5095e 0x234c275866d0e19 0x19e4086891b01a6 0x13b437484fd08ae)) (q (w 0x1ca41ff44eb89fa 0x13ac2c987068cdb 0x1712275c4fd09da 0x13f432845938b62) (w 0x13ae401800709d6 0x253a328c2330339 0x19e631185c7062a 0x175c0c08af515f1))) (q (q (w 0x186418c865b0d26 0xb04329865904aa 0x115c1c483390586 0xaf400a828f05a6) (w 0x7f4003848f09f6 0x6060e584eb08ae 0x1a342eb85610729 0xb0c16086570c32)) (q (w 0x60424784fb0672 0x7f414782d3000e 0x200c27581cb08ae 0xfa409285c28303) (w 0x13ec1e3836507be 0xb2c239828f09ee 0x540fe80e10c66 0x60423a80d9057a))))) (q (q (q (w 0x200c0e584eb08ae 0x1fa414c87fa824b 0x16343a5861d09da 0x1c09287670b12) (w 0x1512003c1250efe 0x13f438c418186be 0x175c1478795021a 0x115c003858b0b1a)) (q (w 0x16342c4861d024a 0x23bc2b74007824a 0x8c015897c824b 0xa6629b85728397) (w 0x27a165c1a51169 0x3ee18280fb082a 0xc44484433981e2 0x115e2d488f8882b))) (q (q (w 0x1aca0f0c57d03c1 0x7a275c10b020a 0x42c38e45618216 0x1636194833c8b13) (w 0x1aaa15cc10b0571 0x182a30cc07b00ea 0x159a329c7a51256 0x151233ec5ad038a)) (q (w 0x172c42046a38b76 0x6a60d488f08dd3 0x90a37fc39d0031 0x122a3a5c4c509a6) (w 0x7978706 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075619436198885535255141498222140396290052),(3,712789),(4,436896998047211552),(5,981897982156128310),(9,119860593524869),(10,1491011),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,62871669684270893469147278),(28,8154397711225463095432),(32,7342691439533838475398),(41,9076843046387410083975),(42,1040433780048076967),(44,119989023840511190087385094),(46,100067236446375),(48,936859235224002702),(50,360328107061813255),(56,21763099804354644795244548),(79,465517444817275579891757252740),(94,4422080338314117699579800034803847),(99,3615931166055868063782),(100,3025491225114111541267),(101,1204360),(118,959382182505652371),(125,6678482552090996744340),(128,959377233696587923),(139,423372453591834662),(141,807167736100484485986466005033),(146,74357498236005667568992422),(147,144295011278645570961300738314786977251345),(148,1108009218089869510),(151,56825859963046335436005531),(153,139103322226908),(156,67),(157,70126147096801536703266948),(158,1153060607928934588),(162,8523332621290513662121),(170,360328106927792145),(172,11274756136),(174,66498963570875804693971084),(181,14966702223),(188,10773389486384832880644),(189,8781695141208258961583),(190,17181409329),(191,218259904036963),(192,486444291670581321),(196,124804368744580),(206,10773348923201055662084),(207,85765531090972),(212,1112515014659842217),(216,810742502202318980),(217,1026919682631073957),(218,3726494533608741871624),(219,1026919682631049348),(228,10846928735012546469894),(229,53331213066245),(230,10847144912193109417990),(231,123159597981865),(237,74357498236005667501957255),(238,819750800968704134),(239,1035947774888738918),(240,70427345403420581702197382),(248,722987208154421992249087819780),(250,56825306493162428996239440),(251,711654512695975969),(252,1139534415213011140),(253,1139534415213011077),(254,391858251249393671),(255,981897982155816976),(257,117111478722729),(262,140752589652175),(263,1130533264413204676),(264,436889300727308295),(265,8523427204579471057065),(266,105015642783906),(267,1806001728584532012),(271,454910297179234340),(273,6375989296),(275,43984559145005),(276,102266259734690),(285,9335097462319832506541),(286,60478508638253),(287,92368037134376),(289,981897982156111924),(293,1067474069576982676),(296,3800281511003158863910),(299,252231819058339855),(301,990909029768831124),(304,450660955346230907172350394502),(307,16040706225),(309,125355601207437),(313,1153060608130064552),(315,144296838845400748734396817453733248024580),(320,7674633757517367353480),(332,9076843046385531273315),(347,12148039828),(348,16912736388),(356,121502545199177),(357,9335097462319832473769),(358,66498779337617297264885796),(359,463901001410486280),(369,140749300949151),(371,125908377215123),(377,544751048198735984964343668884),(380,53332421533776),(381,1153010575720292497),(384,1139514621251829917),(388,103915527094429),(391,1153060604975915181),(393,454917442998018089),(402,981897982156013608),(404,105014904504479),(407,574473396168357883242259669128),(408,8275473211800005024569481281175618),(409,454917444139106381),(412,815244452159545501),(418,80273342496835),(422,1153060605110067362),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,125359158239381),(436,11953868503918762827780),(437,11953940561512800755716),(438,11953940565911115702276),(439,30240126828564),(446,954875284611965060),(447,1026932878649892996),(448,99515802632276),(455,144296839210555928168030771995941166981159),(456,463926292795170823),(457,12027664488512367419398),(458,12027736546106405347334),(459,12027736550504854511622),(464,65894390187793823386845316),(468,963883583378350214),(469,1035945575865442438),(471,1153060604170485919),(472,100617393963038),(475,1040457421158686884),(483,15053020595190753755202),(485,923326993851793540),(487,807167736690847856388574085126),(488,932334193106534532),(490,391853304319385607),(491,986377388634980484),(492,126458200178887),(493,119860593524899),(496,815237304393580572),(502,5131994378353703160141550911012918),(507,67707446857794294348103816),(508,1153060606586691772),(509,3726494533608876089364),(511,1139534412125585567),(515,7248404551),(518,1040457421158785193),(520,5839118409),(521,810735353900073012),(522,139100368961693),(523,1031445275377049801),(531,1153060607123661005),(543,98959670804510),(555,8255234118),(585,55531914371117),(589,5369094183),(590,6308913231),(593,1008928926910234782),(595,990909029500035205),(596,14295834757),(597,139102516822173),(602,981897982155915292),(606,1139534413400809641),(607,495452588557656105),(620,959379434061930644),(625,31133566349611409837785129),(629,100066229518390),(633,436893149621911583),(647,9076870067985376272585),(655,14295302277),(657,3579091739247529664529),(669,8744662023328234832041),(680,1212551),(688,716158112457850908),(689,2150158272886700121074969509773318),(692,8523251546599468048471),(693,56630217932847),(696,1071984270166769830),(698,125906229469331),(706,8302039248048468779060),(708,16912539678),(710,1153024870243909791),(711,727939572774482327862392193030),(712,42041521148065037662562302152787787830),(713,7248150575),(714,9335115471767988977758),(719,1639370194458083372),(722,130307430383788),(729,33551491928950896100589612),(731,16040902862),(732,16040706222),(767,117111143178419),(770,77682819007702244307738820),(780,138549807693961),(788,1751936540138848260),(789,436895898602283028),(790,1751958533056086060),(791,1787965337157812228),(792,3394583746320766631956),(793,1823994134176776196),(794,1842008532686258180),(795,486444291267928132),(796,109963444289566),(799,3252501),(800,3350811),(803,3318049),(804,100616588558366),(805,1153018272503029917),(806,3252517),(808,10773348932546904498180),(809,9445872513899271299292),(810,3252519),(812,3350823),(813,1769972931565568044),(814,14352044320389790793794),(815,1783483730447679532),(816,14499618272979467206722),(817,1819512527466643500),(818,1842030525603495980),(821,3350833),(822,9335065911280092307510),(824,2150165702038314504837535380291612),(825,3910984495092619116572),(827,3350845),(828,103361475756112),(830,56631425949743),(832,3252549),(833,1010189298707611370011329183785),(834,1139514621653581852),(835,25390246441303524251942918),(837,3252551),(838,3318087),(840,14942340130748496445506),(841,15053034108739421585474),(842,14610298737421724516418),(843,8117526758669507674244),(844,756685010740740136),(845,117661570236615),(846,1153022121733275805),(847,2066274051777483743252),(848,262474119626695511910847709250),(849,499955090552660036),(850,1026900988382969956),(851,900800198816596040),(852,954843394345042004),(853,138548264091780),(854,963850593599782998),(855,32946918338680239438708780),(857,819735405523927094),(858,1035908187637710950),(859,1008886589873487968),(860,810728206269186100),(863,140750240579633),(864,657604719426961424),(868,1153060608667254941),(869,3984951614273510252564),(876,1026920230775717942),(879,1130524467044843668),(884,2494998855066181673283503614443556),(885,1031448572636463213),(893,3910984495092820459548),(895,981896882443313287),(900,1139534415078768836),(901,70428452293635046798360720),(909,139103321890992),(911,1153049059701104804),(913,1139534413065109649),(915,33249149793584996378312770),(917,486444289657053225),(918,117110136520868),(919,3726548580653097984041),(920,70126110207819738898407560),(922,454893802491289620),(924,123314344747336099095494722),(926,463926291520200745),(928,1107989974488637606),(930,1153060607123431581),(932,8744783632612264747156),(933,9335065932723052249140),(934,1044949476249747601),(935,463901551636160553),(940,17613609731753707957505723450309787652),(948,1135017616814973060),(952,17613609731753707957505723451719188486),(960,1026941673467609245),(962,116561924391109),(963,8412530547011919970441),(971,109407715909714),(973,139102516601013),(974,108314177585284),(976,1040457421293019305),(978,9445872513899271258316),(980,9445872501804441968788),(981,10625545285380646092828),(982,4161200181),(983,72573539311671),(984,3691421727),(985,139100503318685),(986,32989040254996),(988,959359089606967336),(1002,105015844151461),(1008,1153060607593250910),(1017,252227970163449861),(1019,7181320242),(1023,463922444504809545),(1024,463924093772251215),(1026,6308913214),(1027,12148162717),(1028,144290690881961556985304696379937570996228),(1029,53332622417937),(1030,60477300736055),(1031,51681207713847),(1032,6308945971),(1033,138003474981012),(1034,14647138180724012105732),(1035,34088619008053),(1036,118208774602782),(1037,116557091602462),(1038,959382182840926341),(1039,120960574726323),(1041,8707894651363880632489),(1042,900801844728102964),(1043,3726494533608875917317),(1044,74357498236005668642955430),(1045,7382745175),(1046,60479448473670),(1047,1013427028241260745),(1048,81919253839900),(1049,102266461036706),(1050,819737051435286580),(1051,262470492037476332793191841836),(1052,117110606307475),(1053,1153060609606779061),(1054,120960709206197),(1055,55529901023268),(1056,2150185511497016057562679470309412),(1057,77380587498732848208527522),(1058,1139527817807241364),(1059,103366375415956),(1060,70126110207819738898301060),(1061,1153018273174143135),(1062,6308716575),(1063,127554691555464),(1064,1153060607592603709),(1065,252563344724350999821138575364),(1066,14295670920),(1067,6308978750),(1068,9335052421375286984858),(1069,3136252770294392332308),(1070,40136737955848),(1071,6308945982),(1072,7859218307238809895077),(1073,711649014467035166),(1074,14429487134),(1075,8859074590),(1076,2150183033198643116711202311913476),(1077,140754468339869),(1080,10537205893),(1081,8560320698775009566884),(1082,373831758179115028),(1083,262468981064678267941168398340),(1084,2150190453584585897409895756611588),(1085,270246767659229220),(1086,77380587570812985120686244),(1087,53332153090118),(1088,1139531116677685405),(1089,140750106321055),(1090,9335097462319832735940),(1091,279253966913970214),(1092,67077524930641),(1093,6308741167),(1094,3726494533608741871654),(1095,9335160511064878760114),(1096,436895898602479645),(1097,53332488560672),(1098,139100905914530),(1099,53332622442513),(1101,8412616116498780954676),(1102,8412616117598292582454),(1103,71939609680746621948379223),(1105,53331213467656),(1106,53331213467716),(1107,69521499588933697965695072),(1108,8523296573793340145704),(1109,40136738152465),(1110,454910296977907782),(1111,99517749108884),(1112,109960827248721),(1113,8117414155483744444549),(1115,6308741171),(1116,436895898602676292),(1117,436900846605959197),(1118,53332018831392),(1119,6715317457704702353462),(1120,15100870713),(1121,117112082432093),(1122,8560320698775009263749),(1123,8117414156583860076691),(1124,1031445275242299525),(1125,963862685744357416),(1126,554659404659050865896937603208),(1127,16913195038),(1128,118211727753246),(1129,13490266260),(1130,1013430876867526815),(1132,118211795779732),(1133,59380406312996),(1134,126455917699124),(1135,60480052453446),(1136,633901773896626827518304231602),(1137,1026924081684324520),(1138,544757998046121431976292982854),(1139,8188125278),(1140,12685058222),(1141,1062975421308764229),(1142,1026940575633997924),(1144,135802303979684),(1146,12148162693),(1149,1153060607928934601),(1150,1153060609606516845),(1151,1153045214095081631),(1152,13490167941),(1154,54432000286788),(1157,140750240473255),(1158,855787295776981137),(1160,140753394696365),(1161,1040435979809603759),(1162,1153024870982107281),(1163,1472713363241877508),(1164,103366240837765),(1166,126458065182804),(1167,74357461319984126634999870),(1168,1153060604975792276),(1170,8781690634858913120422),(1171,140753528930479),(1172,118211795779765),(1174,17181409343),(1175,1153056756819443887),(1176,6308716599),(1177,102266460979345),(1178,954842291477291049),(1179,1031423832416747653),(1180,6912868400),(1181,56629748170769),(1182,60480052568102),(1183,8560329696077853819015),(1184,117659959279749),(1185,7248601136),(1186,1107986125593821247),(1187,1013429776953188487),(1188,3691421734),(1189,9335043396576530505822),(1190,50583642480708),(1191,12752224305),(1192,1013429776952729733),(1193,1482915),(1194,12282405027),(1195,1139534415078768788),(1196,8412674663849934520452),(1197,846773498512949407),(1198,959382179284066437),(1199,100067638190121),(1200,55530907869257),(1202,963869838073380998),(1203,135802303979668),(1204,100616589312040),(1205,100617394618420),(1206,59378527240209),(1207,6308732987),(1208,140749770719407),(1209,30790016876563),(1210,990909030103941189),(1211,860283745827127432),(1212,6862968007225662095493),(1214,53331213451272),(1215,6936790978778857381956),(1216,130307430383781),(1217,1139514621787815964),(1219,12617908287),(1220,56631627276329),(1221,6510305342),(1222,15053020599039849799746),(1223,60479918178381),(1224,1783483730447704105),(1225,19949194611137382822494212),(1226,837769598127751184),(1227,34088619008019),(1229,53332421550148),(1230,53332421115933),(1231,53332421550112),(1232,423388948212465684),(1233,45633893761079),(1234,617023938496897060),(1236,887303695062114436),(1237,463924642386993193),(1238,60479649538079),(1239,7674777890300112208007),(1240,12147892357),(1241,53332488200209),(1242,1139527817807634633),(1243,9335043396576530382928),(1244,30790016966703),(1245,252231819058290695),(1246,11732683208271681929246),(1247,6913040454),(1248,382836208453361669),(1249,1040455223679312073),(1251,876624),(1252,4058747620857078947877),(1253,140750106263615),(1254,8187682863),(1255,423386197487181862),(1256,6308634671),(1257,486444287844851717),(1259,1040453574143418569),(1260,7181475876),(1261,2066283061726054572070),(1262,59380540940324),(1263,262473817100029646078455365636),(1265,139100503318676),(1266,11953868506667541897220),(1267,59380540940356),(1268,980480551227314684194674253890),(1269,139100503318692),(1271,876638),(1273,262463237744553761983627837444),(1274,1153060609606778989),(1275,117658348167263),(1276,2150187984958800258232302042628102),(1278,51682885427231),(1279,7382483003),(1280,7382720599),(1281,995412625301143568),(1282,981901280825409620),(1283,67627347927078),(1284,2150187984959095415146879673450502),(1285,981902380337037398),(1286,16040018014),(1287,5838921759),(1289,14942340134597927993410),(1290,14610298741271156064322),(1291,12617949347),(1292,172041),(1294,609136625549358428175966994566),(1295,1044949476249747589),(1296,936859236700815495),(1297,7674638264415529607308),(1298,12027664488512367419431),(1299,463901551636135943),(1300,56631426162767),(1301,109414628065353),(1302,727939875633203098366972854311),(1303,936845489248256133),(1304,119859250970779),(1305,53332622934089),(1306,117110606307506),(1307,2150168177918503760565026880471084),(1308,436900845800652817),(1309,515044718975902386180072808580),(1310,1153045214564835529),(1311,1153045213558153375),(1312,13490094225),(1313,13490364549),(1314,1139534412930891924),(1316,9933299845),(1317,53332622778400),(1318,59380137852945),(1319,7785431311700773118084),(1320,6308741179),(1321,56631426146377),(1322,6912983102),(1323,53331213156383),(1324,53331213148189),(1326,16911876126),(1327,1031445275242807497),(1328,454914145604149268),(1330,959376683940782227),(1331,262472003526792244406432153644),(1332,936859236700815493),(1333,1031445275242733716),(1334,120960574963845),(1335,11342684293),(1336,14295728309),(1337,66498779337639292866560134),(1339,1040435979809603750),(1340,1031427680908943508),(1341,123709958094929),(1342,53332622434321),(1343,1013430876867518665),(1344,56631627538505),(1345,589329584920792348176835461254),(1347,9445872513898734256301),(1348,3136216739298148761629),(1349,262470492037476332793527459884),(1350,71335183677961894102401192),(1352,1153060609606779037),(1353,71637304411861567680061588),(1354,8449599694789078581381),(1355,1031441426750709908),(1356,9335178530960543547549),(1357,15089819494550180372486),(1358,1153045214564835473),(1359,1031445275242733749),(1360,53332622811168),(1361,11342610565),(1362,1108007568553951367),(1363,130307430326444),(1364,252559716987521837668862312452),(1365,1153045214429700177),(1367,6510272579),(1368,12876304794493026664514),(1369,1157564206750924981),(1370,1139528917520589001),(1371,139102651064477),(1372,549493036112338997),(1375,423386197889843255),(1376,1153060607123431586),(1377,8560329692229227577479),(1379,1013430876397756575),(1380,792726454291046533),(1382,140750106206353),(1383,436900845800644625),(1384,1071983720276615337),(1387,13355434071),(1388,125906229543045),(1389,53332488224799),(1390,8412679160296561352741),(1391,454917444139032612),(1392,792726454291169425),(1393,60479649685552),(1394,121502545199184),(1395,1008926177124515936),(1396,262470492037476332790507159556),(1397,495452587618132006),(1399,1153060608667254963),(1401,8188166223),(1405,8560329705974398263431),(1406,119687567288493311217205314),(1408,120960574890117),(1409,53332488675408),(1413,53332488675401),(1414,269902968825080357342314709038),(1416,3800308533151081603113),(1417,436895898468065297),(1418,32439351566386),(1419,3726512549656854413353),(1420,810742502202318997),(1421,851211119455780884),(1422,17613609726801645310645872814238875652),(1425,1783486482448072748),(1426,6912983078),(1427,7382630445),(1428,123314492361823284776943661),(1429,436895898468458528),(1430,262474118076930293647676858374),(1432,139104060448925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a3e3c5a70ae1 0x176c2ac47eb805a 0x200e0dc82c28ffb 0x5a6179816902bd) (w 0x1d02179c5af106d 0x147219bc833066e 0x44435243cf879e 0x1a9a410c0cb0e83)) (q (w 0x21be083886d8222 0xaba44cc199106d 0x71c4f948a18316 0x1f1e1c187c6838f) (w 0x225245ac0ab0451 0x10d451b48d7925e 0xdc4107860a91df 0x8cc339420f8b42))) (q (q (w 0x156247bc2d911e7 0x64440448f98316 0x240e13188429013 0x169221cc43902a9) (w 0xc3c19449079222 0x2382484c71b067a 0xc3c11485fd053a 0x199434148e1942e)) (q (w 0x158e1a38562921f 0xc1c38d828311c1 0x244634f877091c3 0x214615888510d95) (w 0x246e1468945116d 0x852120c2410361 0x8ee19e83430476 0x225410a892702f5)))) (q (q (q (w 0x5ee29e823b0616 0x18842d885af0dd1 0x15ca11dc84d0c46 0xb5c0ac46e983b2) (w 0x213c41982069247 0x249e0438055109f 0x17842ad83770f39 0x8543ea85a30c1a)) (q (w 0xc9e19e8343064e 0x24ae0d682150679 0x23e0ab808f024d 0x1842092c1250ae5) (w 0x6435341278b4a 0x22124a2c01d0026 0x6e43e3488586e2 0xbce2d882f28f8f))) (q (q (w 0x258e30585e11519 0x1e924bdc8090551 0x22ca4c2c60b07ea 0xf44d448b381de) (w 0x143e2f7850e9333 0x13aa4d3c29b15b1 0xd2c43b44eb821a 0x264e09c899290ef)) (q (w 0x138a038c13900e1 0xd2442944e385a2 0x32622f80c890a7 0x29f2493c57d124d) (w 0x444bc49a989ea 0xd1e1a3886892f3 0x1d52434c34913f1 0x161c586466d8cda))))) (q (q (q (q (w 0x9460e28250938b 0x16421c7c349071d 0xb44404459183a6 0x21064ec88409013) (w 0x12142a98245154d 0xad42f286110bd6 0xc4407f82bb09b6 0xc461688b1081ff)) (q (w 0x238225ec3070979 0xd7c23b48e18c4a 0x278620c856c93ab 0x27b6219806b15d1) (w 0x27c62fd84c50ca5 0x1a6a483c9070c19 0x16a442944238846 0x8dc2e2469b8b5e))) (q (q (w 0xecc4f683b490a7 0x4841aa83bc876b 0x176c2f4892e86ab 0x246e48d88a08bb7) (w 0x238a497c5f7106d 0x37c37342ff85fe 0x1dca4f6c76d11c7 0x1bda4f9c6ed01be)) (q (w 0x1bd24fcc77d01be 0x188a4fdc77b01be 0x13b443f81170f8e 0x1314281852e9423) (w 0x291e2208ac69437 0xe5252dc4ed0919 0x64c42843958d1a 0x73602481cc8d1b)))) (q (q (q (w 0x182a428c5fb0f49 0x11142964a638bf6 0x132426b83248a5b 0x3ac232884494eb) (w 0x1b2626d86c8908b 0xcfe19f82831085 0x5c37084db0d51 0x1492421c01b0022)) (q (w 0x11744c64a858012 0x20aa1e7c51d079e 0x1a6e27684910d36 0x2a3e2cb85bb0b29) (w 0x1654337825d0c59 0x166c4b782f5116e 0x1b2c15882ad0b2e 0x6442c74aa78326))) (q (q (w 0x24407e8160955b 0x13142698a0481fb 0x14f42bc88729577 0xcf4481834290e7) (w 0x132426b84b49207 0x14f40d588c4957b 0x169c56b8570958b 0x13b452d85cd0c3a)) (q (w 0x133c26a86ee94b7 0xd6c21983ee958f 0x17dc250435b8b32 0x198a1f7c4f708ba) (w 0x20fa565c2ef05e2 0x66e0cd882706c6 0x205422e89610d29 0x20fe2768411091a)))))) (q (q (q (q (q (w 0xc542bb85e914ed 0x20ac40283830b4e 0x25862f8848d0922 0x231a3e3c7c71055) (w 0x126c12f40eb81d6 0xc7c12b89b90b62 0x53c17a866f0c5a 0x25bc21b8b0b1496)) (q (w 0x2014508466f89da 0x13424848c789da 0x283444f4a118586 0x20b244fc5e10bea) (w 0x1e8456883830b4e 0x283621985c6905b 0xf6c00c801d069d 0x296a568c37b06f2))) (q (q (w 0xd2c2454ad383a6 0x63400243498692 0x189448140058326 0x5414780048697) (w 0x10ec0324005857a 0x122e22e848c80cb 0x18f40724ad589ee 0x2c8a072c1390c52)) (q (w 0x10cc2e485c70b3a 0x2b4a314c6951322 0x117c246463d8afa 0x14944ce89e89323) (w 0x6ec44349e99542 0x12ec41b4ad3863e 0x14440c283d695af 0x189427e820d12c2)))) (q (q (q (w 0x44408688630266 0x133c07480f70912 0x2ba6272813295b3 0x255c22a8aed891a) (w 0x1ada56cc4cf15b2 0x18a2578c0e901ee 0x2bd6246845d102a 0x1d8457a881d0f7d)) (q (w 0x12340e98455093a 0x13f4426802112c2 0x41c57887130d6e 0x2b643f48111021a) (w 0x29c05c481d8272 0x2e6176834a814f 0xa3c0b68b1b0679 0x47435986250266))) (q (q (w 0x204405c82aa82db 0x3dc0b6801715d2 0x133c24480d301d2 0x11542678aec8173) (w 0x2e640e80b912ae 0x25dc0b6c2830681 0x2254050811f08a2 0x2a1c4ab84ab14be)) (q (w 0x118c4f889410c1e 0x109c12185850bf6 0x18940998535041a 0x122426780b90e4a) (w 0x283454540b9903a 0x199227bc4f70c36 0x265c4c8868304aa 0x1cd4404845f12e6))))) (q (q (q (q (w 0xdbc3da8233051e 0x1c4c0858af08b0b 0x26ec2c249418f62 0x16161478b15051e) (w 0xa3c4dd8b151011 0x26440f284f6941b 0x25ce5068973132e 0x13de27b861b10a5)) (q (w 0x2bd4248838b1551 0x253c27b4a879322 0x1044543831505da 0xc7c16187e90272) (w 0x13de14782c10632 0x10140fe8395091d 0x1bcc57384551596 0x136c26484d70906))) (q (q (w 0x13dc3df8b0106ea 0xa3c160831f0fd2 0x1a0c4c841fd8042 0x634002866508be) (w 0xaa45518761162e 0xc7c18c802103fa 0x157c08282c10d6e 0x1ec4389828f0fd2)) (q (w 0x1ec4389810b1282 0x207405c87790f1e 0x15ec2a9871e8173 0x118c4f8860b0e12) (w 0x83444a85110bf6 0x18940fec1330696 0x56416987290cda 0x1e3a1cac95f099e)))) (q (q (q (w 0x7f21cac39505a6 0x1de4267862507fe 0x257c0ac83950e4a 0x2e6244881d0172) (w 0x7f60c988db162d 0x1cbc1cac0d312e9 0x64c2a3448f8d1a 0x35406d863289ef)) (q (w 0x154e1bf87088a8f 0x1c3c18a84fd10bd 0x1c3128883067a 0x151c565466d85da) (w 0x184c125858c8a8f 0x34c2a38ac70dde 0x1d742c28ad31376 0xb4c3d8870f075e))) (q (q (w 0xbb4336878b051e 0x1dd439b87d30272 0x1e2a125c0070c4a 0xffc1a6870f0f62) (w 0x163631280070e6e 0x19b61588a1903e5 0x25b4455859711d5 0x14f40bd85790f76)) (q (w 0x19b40c581930f9e 0x1cdc39186cf126a 0x243a336c7cd0c4a 0x117c4cb89910632) (w 0x2c5c154818d141a 0x19b43c5828f15a6 0x1d743e981390496 0x1dd43e6858d1246))))))) (q (q (q (q (q (q (w 0x2c5a125c0b9000e 0x9a444a458d851e 0x209a336c3410686 0xa4c343468381b6) (w 0x118c23f46878562 0x34c346471f8992 0xe561ca872a903b 0xb3622a85d10599)) (q (w 0x1b520d0c1a10565 0x136c548485f887a 0x17944c0860c91b7 0x26ec2a348eb8576) (w 0x243e1478ad306de 0x1c4a4a0c5e308fd 0x2c64242484b9096 0xc8455f49758ab6))) (q (q (w 0x135c573498189fa 0x29b42a949978992 0xdcc38f4553899e 0x6a618381a89433) (w 0xf6c00c834f08fd 0x178c07b80e9084e 0x194c3d4853513e2 0x1cc0534653899e)) (q (w 0x133c10640a787ae 0x2a1e220852a93e3 0x2a46267820d0ca5 0x154a554c72308a1) (w 0x133c4c284270bc6 0x26161ed83528aa7 0x1474218842b078d 0x27a40a1814907de)))) (q (q (q (w 0xaa401486350c5e 0x28444c881390f6a 0x1bec3f943ef851e 0x25bc4c886fb81ca) (w 0x4e42768ad3121e 0xba3f9c28f1376 0x18bc0ca836300d6 0x12cc1c2838b0d2a)) (q (w 0x239425d814d0292 0x1e6c3c7414d8a3a 0x10c425d8526832b 0x243e0568038870b) (w 0x121c0858105069d 0x6543bc49e99602 0x24f20cac92305aa 0x27a255fc9dd03ca))) (q (q (w 0x25ea56cc0f309b6 0xa3c4dd89910632 0x26ec528880892f7 0xa3c4c8897b0552) (w 0x91c018497b93de 0x24cc5114a51817e 0x5c4361870315d3 0xbf444a86e302ea)) (q (w 0x1c12576c721061a 0x5d40b886c515d2 0xc3417e88950dca 0x8541a04ae98e4a) (w 0x2bde39087b10eaa 0x24cc57b8a230e05 0x225c17e88950d86 0x2be627687210ea6))))) (q (q (q (q (w 0x1b5458080831041 0x292c44b87910f82 0x13b417681fd12f6 0x7340f64aff955e) (w 0x9e44ee81cd83e6 0x27f44268665031e 0x288c3824b0593de 0x1a441e38657160a)) (q (w 0x1b941268933133a 0xc3417e88950d8a 0x2bfc3bd8725112e 0x165c292800915f2) (w 0x169420083f507ba 0x13b44f78aaf0492 0x5c408687149447 0x25ec3c8830d0dea))) (q (q (w 0x2abc27682ed03fa 0x10045118aed15d2 0x165c12485a507ea 0x15b40ec83a88493) (w 0x7664da85830ade 0xc9447388950eca 0x2bfa1d4c4890e42 0x100627685250b76)) (q (w 0x123c3c8874311ad 0x2252247c2ed12f6 0x90c39288dd03b2 0x18742d383a9091e) (w 0x17d42fd84ed155e 0x2bbc2ec85e10bc6 0x76624482490c16 0x9264a185a9157d)))) (q (q (q (w 0xc20ecc30703b1 0x10a41d4c933015e 0x225c29288d78d86 0x15b2511c7210792) (w 0xc420c84430b06 0x1b0c55fc933015e 0x1d943718a2302ea 0x239c364830b112a)) (q (w 0x288e27683c90e42 0xc2c44a83a90d89 0x1c94214843d0d92 0x169c51184010a4a) (w 0x17f430184ed0c3a 0x1e942ec85e10bea 0x2afc36244018792 0xc2c44a86e502ea))) (q (q (w 0x123c39288dd0d92 0x18742d38a230802 0x17842ec84ed155e 0x17f42fa85e50bc6) (w 0xc1c1e487a50c06 0x5d446b41d983b2 0x225446585210a3a 0x29d437182fd0616)) (q (w 0x136c25784890e42 0x173c444440189ae 0x23b41218b1703fa 0x17f64088b16891f) (w 0xc2c17e83a91129 0x10f436287250753 0xea442f46038852 0x123c30185fd0e86)))))) (q (q (q (q (q (w 0xbb4276851d0852 0x132426b8401060e 0x7660ec84af09b6 0x26a436289330681) (w 0xc2c10a810d0e0a 0x248c4af872505fa 0x7660ec830702b2 0xe5649183950d19)) (q (w 0x2bf4340843713c9 0x1cac4ec89d307be 0x148429381930d96 0x248c0fe86cb028e) (w 0x76427687e0891f 0x169411588ee8bfb 0x262c40285f50c1a 0x13b44f78aaf0c42))) (q (q (w 0x135c276851d125a 0x7660ec85fd095e 0x20c22a87970779 0x2c0451d45a5936a) (w 0x1a122fec6c70f12 0x20441554603860e 0x26542fe46858292 0x1d0e4a0860e8bfb)) (q (w 0x21f23cbc0830785 0x294451785a10362 0x2bdc38187a58156 0x10a436183730506) (w 0x292c29288970eb6 0xc2c390889509da 0xc1c3a98401061a 0x1d6c06989e88803)))) (q (q (q (w 0xb8e14182e290bf 0x5d40b886c30e06 0x225418686e30802 0x12403844018e42) (w 0x7cc0f680db01aa 0x20dc0c682790d3e 0x2a844f78aaf133a 0x292c42685250012)) (q (w 0x12d2444c4ed112e 0x125c1b985a50752 0x222435d86710dda 0xc340038895049a) (w 0x2a8429089ef155e 0x292c29280090852 0x2952004c4ed112e 0x21cc44487470646))) (q (q (w 0x240c186e10e66 0x26276830d1496 0xb9c580811110c5 0x16921d4c7070e1a) (w 0x17f4363878906f2 0x26f44734379821a 0xde41d445fd94aa 0x14842578aaf12f6)) (q (w 0x225c52585250852 0xc2c17e830d09da 0x1db2004c00905da 0xde614189fd12e2) (w 0xa0c1bc87a50e09 0x225c25784290d8a 0x1dcc1b985210a4a 0x243928a4b112a))))) (q (q (q (q (w 0xc2c186840109da 0x75c2b44009860e 0x5b444b86c486f3 0x257c3928215112a) (w 0x100427680091246 0x5b2004c3070616 0x7dc4c187a5842a 0xc2c186816302e2)) (q (w 0x1e943834873912a 0x13b434247a583ee 0x1e2421480609113 0x2ac4448b0b0a3a) (w 0x13b40ba86c7132a 0xbb43d2810d1306 0x225418582fd061a 0x434380406190e6))) (q (q (w 0x184370872902e2 0xbb42768aaf12f6 0x17d44fa4061861a 0x1b1417187048f4b) (w 0x1c940ba8171112a 0xc1c20080610c06 0x1b12030c1d90012 0x8540ba889502da)) (q (w 0x248c4af86030e4a 0xc2c183800900c2 0x1232004c1d90802 0x1232030c8e70b9a) (w 0x17343ff42e388aa 0x17fc51a440191ce 0x161415387f28bff 0x13b44f78aaf12f6)))) (q (q (q (w 0x1ccc19f86cc854f 0xc5430785e314be 0x12bc30785f50c42 0x7645258521112e) (w 0x292a19fc00909da 0x136c0fb458589da 0x1fce48189151106 0x168c2e483290d7d)) (q (w 0x2c2c25786130b2e 0x115443f46bf886e 0xe41c188d7952e 0x23be04180ad077a) (w 0x1474214843d0d86 0xdcc3a184af14ea 0x27f438186bf0eb6 0x13b439087f30eaa))) (q (q (w 0x24b613889ca8d7f 0x165c2fa85c90c42 0x2c2c25786130c1e 0x1c1a4a0c4ed086e) (w 0x10f40b886c711de 0x1474373800b0852 0x1d0c25784db09ae 0x13b43c483730e3e)) (q (w 0x210c0b8870092e3 0x25c43f987e11106 0x1c35f82a71282 0xdcc47746bf89da) (w 0x1dcc38282430d8a 0x1fcc4b889fd1582 0x10f421484d70992 0x210e27684af0a3a)))))))) (q (q (q (q (q (q (q (w 0x210c0c38a350e49 0x13b435f89410fc2 0x1afe0e08b24830f 0xcfc004818703b1) (w 0x76650b8724830f 0x1fcc4af88351241 0x248c0ac82d503b2 0x24003833f030e)) (q (w 0x61e0e08aea8013 0x1a641de839d0649 0x2c0404185a50e3e 0x12bc214837305ce) (w 0x292c29085250eb6 0x85e10b867a867f 0x85447389130fcd 0xa442cd878f14ce))) (q (q (w 0xfa414685cf051e 0x1e9c3978b1703fa 0x1696126873f0fd2 0x19ee47387a51285) (w 0x178c2c0837312e9 0x165c30589630bc2 0x5b23d2c55f1286 0x212c27e8a55062a)) (q (w 0x5b6138827b0da6 0x1f9405c87e70f4a 0xc1c3bc89230b4a 0xbb4185873f112a) (w 0x18d23f0c0090ec2 0x7b406a80db0386 0xf1c357818d0d3e 0x250c50085c707c6)))) (q (q (q (w 0x1f9c0b687f38b52 0x1f844cb84050172 0x1bcc3bc89230b4a 0xc341858307112a) (w 0x1d8439f87e90f4e 0x1de20b6c2ed0012 0x178c2f28395146a 0x1d84309860f0b2e)) (q (w 0x169600487e502da 0x21e43f0c0b90fcd 0x166c14882930056 0x7f458b872f0562) (w 0x223415287e90f4e 0x280442041fd8326 0x1f842d48539037a 0x1e9c44681fd05de))) (q (q (w 0x5f40c982a5080a 0x3e44758a3483fb 0x135c4cb81fd0ef2 0x5b43b087e50b4a) (w 0x24b430f41fd8012 0x2e43f385a90f4a 0x184c30785a30bea 0x2e2149c16d0012)) (q (w 0x5f43f945a58012 0x265c20285a50fce 0x1fa43d382a50526 0x14fc0b680090ec2) (w 0x5f639f8ac082db 0x1de20c3c5a9030d 0x240fe816d02fa 0xe5414987e482db))))) (q (q (q (q (w 0x236c2cb87790bc6 0x1bcc26d86c90e8a 0x654004876102da 0x217a004c0090ec2) (w 0x1d9c39087b507de 0x2b2c18f888a82db 0x27a406988270c66 0x5b4178866f0eb6)) (q (w 0xa3c50889910e06 0x1c843b187570f62 0x5b624488cb0ece 0x5f619a83791129) (w 0x10dc3ad8b0112d1 0x14940b88648832b 0x232c0b68755032a 0xe4090416d8912))) (q (q (w 0x1b0c38180ad0106 0x1d6c214843d02e2 0x29d4585851d0a42 0x1224465816d095e) (w 0x6561838a7082db 0x12aa0b6c16d0ea6 0x7f63a48a990bc6 0xa4e18684db01e6)) (q (w 0x27920b6c16d0dc6 0x2b940a6433581b6 0xde655884c0829b 0x64c39783350561) (w 0x29cc02980c2866b 0x17ac499826b0f86 0xaec4b389890bd2 0xc1c3c48a3505fe)))) (q (q (q (w 0x1ccc366877313c6 0x12021cac583104a 0x4443b643ef85c6 0x1ae4085870513fa) (w 0x130658083ef01d2 0x1c1ca85a5832a 0x54454786ca872b 0x1a041ca833505da)) (q (w 0x4e400389ef0d2a 0x1e4219ac429095e 0xfbc15380e90e82 0xcd43e08b010b4a) (w 0x1c525842f087a 0x12cc2578aa102da 0xac219ac5250a42 0x1cba2d2c14f0292))) (q (q (w 0x183e0c98b170d0e 0x183c0a3881107f5 0x170444681f30092 0x14742478435086e) (w 0x12609c81930b4a 0x4e40a68003107d 0x104c382400393de 0x53607c80f701d2)) (q (w 0xfba001c1710006 0xcd40248171029a 0x1474257800702da 0x24cc13580be829b) (w 0x251405682ff0576 0x1ccc36687730e1a 0x290436240ad904a 0xbfc041890e85ff)))))) (q (q (q (q (q (w 0x29c436287050486 0x132426b8607015a 0x10a421b8007072a 0x240038049029a) (w 0x5c40ba816d0a26 0x6543bd4049866a 0x1c540868791054e 0x1c19a81710092)) (q (w 0x1232024c4ed02da 0x1be455380d3059a 0xe6c1aa40ad8326 0x10f437686bb0106) (w 0x2af428e8b0b0852 0x1bdc0be80ad095e 0x1c15386e700c2 0x29c437240ad8dc2))) (q (q (w 0x2b614980ad0c06 0x536035836312f9 0x22166c7491531 0x1240b68513015a) (w 0x5b614986f4815b 0x2b2166c4db0599 0x126024816d09da 0xd2431a88111421)) (q (w 0x12ec28e40ad9322 0x9542fe42ff886a 0x1b0a19acb2514aa 0x232c0248897067e) (w 0x1bfc1de433f8912 0x16fc08d8490872b 0x18424685cd0c3a 0x10bc4f786610d12)))) (q (q (q (w 0x148429284b31496 0x1ac1b6439b8272 0x123e21b88a30766 0x1bda1cdc4ed0735) (w 0x19c22d2c57901e6 0x14944f78a850916 0xe6c00383490a42 0x2a8219fc4ed067e)) (q (w 0x3cc243439b89da 0xcfe1cd833e8b83 0xc1c51a829d1219 0x201415583150ea6) (w 0x1b0c24687210baa 0xcfc0ba814f0292 0xe6e24488cb1616 0x17f624488cb0915))) (q (q (w 0x123418689871009 0xde41f585c904e2 0x10dc1cd86e30bfa 0x1d9c4658b0b0822) (w 0xe6e09c80070912 0x7cc2c782791515 0x18d4035897d005a 0xf1c200845f100a)) (q (w 0x22222c7c6910cae 0x163c24645fd829e 0x197433f848f0716 0x4e400382ff0966) (w 0x104421b851d13de 0x21343228176891f 0x22ac0358af50c5e 0xde41f383d512fa))))) (q (q (q (q (w 0xf5609c845d08be 0x156c2ae853d0b01 0x7cc1ab85970316 0x9ec03681550b92) (w 0xf542464155875a 0x10dc28e8411091e 0x12429f800713de 0xe6e276839b067e)) (q (w 0x136c1eac0f307dd 0x1124221832487df 0xe0c3dc88d688bf 0x20c22f83bd0216) (w 0x5d40b886c30e06 0xfbc371445f86e6 0xdcc465871f08be 0x7c21f7c4890eb6))) (q (q (w 0x134025851d0bfa 0x46c43485bf0002 0x193c344849105fe 0x127430e86910cc2) (w 0x27bc09c85cd08ba 0x14fc246806105fe 0xcfc024839b07de 0x3f4437411b89da)) (q (w 0x1b344d4863888bb 0x1dcc153878908ba 0x1bb426d830d01fe 0xb8c52f42a7800e) (w 0x21fc2e688e685c7 0xef42bc83830dee 0x2af404184430786 0xdcc17184db1406)))) (q (q (q (w 0x121c2d2813a85c7 0x16a45808a5f153e 0x9ec28e85c7095e 0xa9c1b982e3087a) (w 0xe6c08d833f07de 0x2a52024c4ed0092 0x1e6c3c9411b88aa 0xc52542a78efa)) (q (w 0xa4c3bd86e50007 0x1240ac8923086e 0x1b6400183e085c7 0x248c21b82e301f2) (w 0x124149815905aa 0x12bc580896a8007 0x5c41d842e38a42 0x1dcc37282e3067f))) (q (q (w 0xa4c0ac892312be 0xe0ca80030092 0x6564c58805146d 0x1c1404881730d89) (w 0x136c0b0810d12d6 0xcfc30186e51062 0x564491895f0b0a 0x1ae2171c0070092)) (q (w 0x1dcc17381110952 0x13b4001895f05c6 0xb8e024892302b2 0x5c44ca895b0e0d) (w 0xa740d68a4b02ea 0x28d43cd83e10576 0x56416a84ed060e 0x12407f80f9056e))))))) (q (q (q (q (q (q (w 0x17ac54b8788856f 0xc1c51a879b056e 0x13b400182e301f2 0xe024815905aa) (w 0x12638b8747075d 0x21c36082890401 0x60c0c28733087a 0xade00d8011002e)) (q (w 0xb8e0a781490f69 0xe6e52584370a3a 0x149429084b31319 0x1c54341869a8763) (w 0x66e06d819a87c3 0xdbc3da81990cdd 0x8c4be43ef851e 0x5b41f780e506c6))) (q (q (w 0x27bc4c880070736 0x164a0b6c28f1422 0x2b2c35783ef9372 0x1a0c1b787b5032e) (w 0xec434880ad01b6 0x2a1414789ef133a 0x32c2b041979542 0x1bb436e80871602)) (q (w 0x4e429084af032e 0x16a4500445d93fa 0x27bc347898d079e 0x2940f043cf8a3a) (w 0xa0406082090402 0x1f040c58289010a 0x36c341836f0daa 0x147421483cf015a)))) (q (q (q (w 0x4e40ba83e105c6 0x28444fe8991057a 0x3dc2b040a5851e 0x1b7404388d30196) (w 0x5b422e80a50dda 0x2964fe80030526 0x14843b984af0981 0x2a2c31040db9496)) (q (w 0x15242a585cb0b36 0x2b41b1897d004a 0x104458584b3078e 0x1ae2056c2ff13de) (w 0x234c065810b01ee 0x1b1404080ad0ee6 0x1b9438280db02ea 0xa4c4fe80a50ef6))) (q (q (w 0xc28981cf0272 0x2b61918622814b 0xd0c1a0826f1129 0x36e14480810182) (w 0x1b3431e80610dad 0x36c0b6c8970d8e 0x14942148a4b056e 0xebc1a6870683c3)) (q (w 0x25843a3436390e6 0x10041b181850e52 0x2b340fb43cf9282 0x1221b1c3af06c6) (w 0x1ccc493806102e2 0xd8c10d82250dc2 0xa4c00181e1079e 0x15c3594049814a))))) (q (q (q (q (w 0x7863c48b010196 0x86e3e08b011041 0x1a0c30e83690d45 0x12342ea85cd0ba2) (w 0x27bc4ce865d0cfe 0x1bda112caa10a4a 0x89437683638c7a 0x3040f0821b00c2)) (q (w 0x292c0b682890102 0x14942908429095e 0x20fa0b6c139150a 0x27bc3c886e70336) (w 0x86e0a786848337 0xcb41228ae103ed 0x227c19b8611042a 0x74c2f8817d0ad2))) (q (q (w 0x66c10d86e10dee 0x4e45858401095e 0x1c1c07b84ea82fb 0x1b9c3c4817111a6) (w 0x18f403087168337 0x8960b8810d0e1a 0x894376806106c5 0x1240b6817d0336)) (q (w 0x2941498003000e 0x18f452587728093 0x1b9403082a7067e 0x29414980490eda) (w 0x1260018513039e 0x1b72052c02901c9 0x1e74243416d87aa 0x3960e580e482fb)))) (q (q (q (w 0xcbc10381d11129 0x10043be857b0397 0x1c9436282890102 0x144c0e7839b0e0a) (w 0x5d40b880490006 0x8cc33742459496 0x27bc07287b506de 0x28441228991000e)) (q (w 0x136c0b440e5851e 0x29e40ec86e50e0a 0x1c07288310c06 0xc024824513fa) (w 0x10dc10d851c81cb 0x144c0e7843e82d3 0x5c40b4821b8006 0x1bda0b4c0e51496))) (q (q (w 0x9163738401105a 0x15c40ea80d10239 0x852153c7930af6 0xa2404a833b0e8e) (w 0x5cc15387a10dae 0x43438b42a782c6 0x16442b8432f8f42 0xcbc38387930af6)) (q (w 0x57c4db85a7054e 0xe0c1c4830d02c2 0x12bc12280f311ca 0x12424484370a3a) (w 0xc07281691496 0x5a62bf83c281cb 0x73c09c81970ee5 0x65e00180e50a26)))))) (q (q (q (q (q (w 0x5a61b9808702d1 0x1242928429032e 0x2c0420941978006 0xb8c3b9870505ce) (w 0x8ac0ca4337895e 0x225419d895b062a 0xbfc04082890502 0x5a43e2870d0d9a)) (q (w 0xcdc28e8429056e 0x65c0b88175039e 0x12409c80030a26 0x2c042b0419581ca) (w 0x1a9a0cbc6ed05ce 0x3ac399812f0136 0x29ac085816102be 0x5b40cb80f3061a))) (q (q (w 0x1bb421481688137 0x5b625784db0a3a 0x112438f84430969 0x1bb435d837302d2) (w 0x27f40b6809a832f 0x3940248003032a 0x21bc08d848c832b 0x3dc074886c8237)) (q (w 0x1e2421481690236 0x148421484af02d2 0x39402480030a4a 0x4341d4411b832a) (w 0x10a40b486388503 0x66c14084af0a3a 0x21ba140c14102e2 0x5843c486cd0122)))) (q (q (q (w 0x65c079830d14d6 0xa040b6809b02e6 0x3940ca811b0137 0x1b02024c0030092) (w 0x5c0c1818515c2 0x1ae2072c01b0022 0xe2c08286350042 0x46e09c88e50216)) (q (w 0x46c07b80e90825 0x1c143bf8411078e 0x12ec25981cf0272 0x46e28e84af0a26) (w 0x5b60e782930dc9 0x283c0b684370235 0xc28982d31322 0x74c4b0411b8092))) (q (q (w 0xa4c37384010dee 0xc08d8a4b02e2 0x13ac010881482db 0x1c1c20886950272) (w 0x8020c2c1390f2a 0x1c5c0e985f11236 0x1af404082890802 0x614086821b032b)) (q (w 0x5d40b680030236 0x292c0a781490976 0x67a0cbca330966 0x46c0b681970526) (w 0x5b61e988cc8237 0xba435c813f00ae 0x204144833b01a2 0x1b1426d815f01fa))))) (q (q (q (q (w 0x20c43018a790dca 0x144c0b1817102e6 0x20414481ca80af 0x27c37240d18af6) (w 0x1b140ba88310c06 0x15ec56282cb01a2 0x1c94200877d0a7a 0x1c1d680570e0a)) (q (w 0x144c1698057839e 0x169c153409f8006 0xc344db816102be 0x3cc47283830712) (w 0x5c421b824509b6 0x292c04f80030912 0x652068c0490236 0x5242598185021a))) (q (q (w 0x14740ba814f05fe 0x8641f64185886e 0x1ca4383812f0216 0x57c1c18389065e) (w 0x914079830d11ca 0x10dc28e84af030a 0x46c525809f0006 0x144c02b80d10092)) (q (w 0x15e08d8a4b0006 0x21c58080cb0825 0x283c0e787730e0a 0xc2898521095e) (w 0x27e02482d300ae 0x15a2068c1cf0ee5 0x12344548805062a 0x78c3c480610f86)))) (q (q (q (w 0xa240f080c08237 0x18435a412f8d8e 0x5f4074863d0222 0x46c0438b01025e) (w 0x15c00182b7087a 0x12bc2928429013e 0x42c382409f8a42 0x3dc41886b902e2)) (q (w 0x21c46980cb01f2 0x34628982d301a2 0x1e2414982250dd9 0x7c0b888628237) (w 0x3cc275819b0222 0x21c46980cb01ee 0x7c04d811a803f 0x12402b809f01a2))) (q (q (w 0x224a001c003000e 0x179c442401f895e 0xe27680028093 0x15e3c989fd0e2d) (w 0xeac00c80491369 0x5a438f83bf0832 0xd4a024c373010e 0x22bc430409b8026)) (q (w 0xa6c07c872d1566 0x3461c488de813f 0xc08dc7bf0b52 0x1c22097c0030fce) (w 0xecc3ff835708aa 0x14d4297842909ca 0x298a0b4c389099e 0x109c2e189450b2e))))))))) (q (q (q (q (q (q (q (q (w 0x16a410685350852 0x85a0bec4cf02d2 0xcd40de85f904f2 0x61659288e70cf6) (w 0x77c50d872300ad 0x14d4272842708a2 0x1d1c267820d0a5e 0x1894097817d00af)) (q (w 0x3e43d4412f825e 0x65607b813a82fb 0x5f43d4881d0ef9 0x194a0bec7ef099e) (w 0x83447d83251432 0xc3b084cf0c4a 0x27c3c74197825e 0x27e49182d50ef2))) (q (q (w 0x1de44ff82d90c1d 0x166c2cc879b071e 0x26fc453893d1402 0xeb400385a90492) (w 0x2404f83910fd2 0x1f940cb8003025e 0x172c473419b8006 0x1fcc2e384fb1452)) (q (w 0x10a405e419f8b52 0x165c2d085a30b86 0x1b4c48882ed0c22 0x67c138827b04ea) (w 0x14fc3f487a70b52 0x178c03b80470de6 0x170435b877901a6 0x2c0454f8a6b14be)))) (q (q (q (w 0xdcc38f82e70006 0xef421280c0817b 0x9ec36980830886 0x17fc3bc819f04e2) (w 0x1bcc00187e90f4e 0x2f426d89970c0e 0x27c0cd853f06e6 0xc0048197025e)) (q (w 0x2f63128a90813f 0x2aac2e3419b813e 0x27240e5c5a90cf6 0x16a415882ab0ba6) (w 0xf941ef802e83c3 0x324514883704ee 0x7a42e785cb0bf2 0x239c0c281c303ca))) (q (q (w 0x13944f786bf164a 0x28042e184290a56 0x9d413c85a90272 0x165c0f086030396) (w 0xeb43a1860b05da 0x297c2f183731182 0x18942678a6b01a6 0x4bc0cb809f0336)) (q (w 0x1d94312817c805f 0xc01787e71182 0x168410681de813f 0xdcc38f86250c16) (w 0x133c04f8a5f0bc6 0x4bc001802f0fce 0x1f9454087be805f 0x4443c7409f8006))))) (q (q (q (q (w 0x42c38940c98f62 0x1de40908af10192 0x27c0438003039e 0x12204fc0bd005e) (w 0x122408d80498afe 0x32604f802f0006 0x46e39983ff0e19 0x182097c62502d1)) (q (w 0x124097811b09fa 0x324017809f0912 0x18940248056813f 0x1f9c0178489017a) (w 0x2e2017c09f0006 0x126001802f054a 0x1de4183881f1469 0x1de202bc0030092))) (q (q (w 0x15c303804914e2 0x2e2004c0090006 0x24001802f039e 0x1842024c0bd0013) (w 0xaec2f285eb1526 0x2e202bc307146a 0x15a001c02f0006 0x2400184cf01f2)) (q (w 0x151c58b40038092 0x18b4333400987f6 0x12642b823a805f 0x271a02bc4f70fe1) (w 0x64c56f40b9886e 0x1f7c08a8794817b 0x46e43a84748193 0x11fa097c1bb1639)))) (q (q (q (w 0x14b20b4c487032a 0x41c354417d8a12 0x656134890a830b 0x2aa2099c4c50265) (w 0x4ca0cbc3cd07a6 0x1c3bb419b8a02 0x1c35441c38eea 0x15e40bd41cb8006)) (q (w 0x16a44e287dd0fb6 0x171c2e485b10b5e 0x1c442148197109a 0x14bc50d853509ca) (w 0x9ec3d184c5092e 0x1b44312834d0ebe 0x5ee0cd873b0e46 0xc12580610fa1))) (q (q (w 0x5ec09984e5000e 0x17ec262883b0a26 0x1c39b417b8c4a 0xc1c49541978e76) (w 0x141454341e193d6 0x85e1af89e683cb 0xbb444a824d011d 0x86e2828a3c811f)) (q (w 0x10140b780df011d 0x1bc43bb86d10e22 0xc9c08681151416 0x23ec09c817b0e46) (w 0x32426a84af0c4a 0x1cea047c2bd000e 0x23e003808f022a 0x176c3e885791519)))))) (q (q (q (q (q (w 0xc2c3048895033e 0x1c8c19387cb126a 0x1f4c3ae87750436 0x5ec5028ac70e6e) (w 0x133c31288fb0272 0x23e047853f1182 0x1894047895503c1 0x10844d28354811f)) (q (w 0x2b7413d816f8a66 0x282c3bb86d10882 0x40a0cfc8c10ebe 0x1c0cf4225803a) (w 0x64c0b7419f91f6 0x1d743e789350882 0x2304391819f140a 0x5ec47d81150386))) (q (q (w 0x18940478273099e 0x23e2678115032e 0x12f406580110205 0x23c04388d3069a) (w 0x23e31284cf09aa 0x281400381151415 0x4c1a783530e12 0x23c10683db003a)) (q (w 0x5ec312811111f6 0x43408a8510811f 0x5ec312852f041a 0x5ee08a819682df) (w 0x21741af81550fb5 0x1b443de843b00da 0x1c8c04780070ebe 0x133c0bd834d1182)))) (q (q (q (w 0x9ca0cbc62502de 0x133c0bd834d03c2 0x1f420cfc62502de 0x24d4367824b1276) (w 0x78600387bb0eba 0x67c0f081970f95 0x5ec312834d0e46 0x144c047816f099e)) (q (w 0x224090408f822a 0x65402e416f8206 0x12542f3857680bb 0x115423a417b8bde) (w 0x1754155889a832f 0x241c176847508f2 0x65c24a85d90ffa 0x179c24a41978b02))) (q (q (w 0x1e2a0cfc5590ffa 0x24d43ba87d109c6 0x65c0f0c7cf0eba 0x1604069803f033e) (w 0x37c39e86e28477 0x9140c38752848b 0x27cc4fd89f906be 0x67c0f0819713da)) (q (w 0x160411d8121006a 0x106420e805d02f6 0x5bc00985050a66 0x18943c281130212) (w 0x134c25788c1011e 0xb1a01ac4c509aa 0xa3c43281c10642 0x4c19281df0016))))) (q (q (q (q (w 0x17626284d30e96 0x1f3c43e818b03e5 0xfc40368935036a 0x1d74367877507ea) (w 0x14d446087bb140a 0x18942978501041a 0xfc443e89fa82df 0x1b8c25a8b1707ea)) (q (w 0x1ed415480df0316 0x61e176830d051e 0x23040c3813d08a1 0x140429a8625041a) (w 0x61e0b786250a5e 0x27b434681550f21 0x1d54363813d061a 0x23c0c3800b0f12))) (q (q (w 0x14d4214820d1182 0x5bc312852f0a02 0x16bc11a892e830f 0x188c0f9884d0c42) (w 0x2254126827b12da 0xf7409e832100da 0x1dcc12187050d8a 0x61c3bf876d0ea6)) (q (w 0x83427285010a0e 0x23c00a80350a5e 0x112c0cbc6251182 0x83429a87250486) (w 0x67e312852f0a02 0x77c0dc85ef123d 0x218c1908311022e 0x2c1ed83510312)))) (q (q (q (w 0x254400c801d064a 0x141c0cf81870896 0x14bc10684e50a02 0x2304312808f0a6a) (w 0x17bc02e418788d2 0xf6c1a88353092a 0x14a44a88019003a 0x17626284d3088a)) (q (w 0xa3c0cfc3210581 0x4c0058863036b 0x23fc2828019003a 0x2304312808f0a66) (w 0xd20f0c4c509a6 0x61c234808f00ba 0x784282874a806b 0x18940c380350a66))) (q (q (w 0x141454e8196806b 0x18942678abb0e6e 0xd3c0fc405d806a 0x281400c801d07b6) (w 0x11420c3c44b12a2 0x14040c3816f084e 0x17429a852f041a 0x2a7201ac625006a)) (q (w 0x7040ef405d8a0a 0x2c0ee8a8303da 0x1741338019064a 0x1834159818b0a9a) (w 0xa2c175829d11c2 0x240c13184c50452 0x9c4187833d027a 0x1c6c139830703b2))))))) (q (q (q (q (q (q (w 0x23c4608035054a 0x2b2405040358c4a 0x36c33689770896 0x21ac090830b112a) (w 0x2041a1834101ca 0x17631280b30512 0x14d426784c50449 0x21ac02e84bd08a2)) (q (w 0x2ce312803504fe 0x14d421381090205 0x21ac25e80b309a6 0x2ce01a862504fe) (w 0x42435987ad0d71 0x12f404780b30aa2 0x189413f8341062a 0x2b2455140b3806a))) (q (q (w 0x189413f81950166 0x225409e40b3806a 0x36e31280110026 0x1b8439b80df0f69) (w 0x225421387290e4a 0x4f429a82ed061a 0x12f4312808f09a6 0x12d406f89a081cb)) (q (w 0x14cc25784d509ca 0x1c2435484510a6a 0xd4c431834f0642 0x7400c800b075e) (w 0x36c07283db0486 0x18940cd808f0166 0x2ce01a805d097a 0x1e2436388fd12d9)))) (q (q (q (w 0x1b1206dc3150f5a 0x23c06d877312da 0x9c419e805d097a 0x18342cb80350686) (w 0xcf441982eb0c4a 0x189401a88950686 0x1c943d8870080bb 0x65410040db8e52)) (q (w 0x1ec551803f04fe 0x42406d83d100ba 0x12f4059810f0226 0xd6312808f006a) (w 0x176043827f0401 0x77c27285a702f5 0x9ec0e088b70b8e 0xc840ff82c50582))) (q (q (w 0xef44328429089a 0x4c00c834f0742 0x90a059c3db003a 0x15e413988ed0326) (w 0x7cc0ef85ef143a 0x20c0ff827b059e 0x230419280b300c6 0x6241d0819500ba)) (q (w 0x741ed808f0016 0x66c47d80130032 0x17631280350436 0x18c167892503bd) (w 0x230419281dd0166 0x23c00581890742 0x9c40098019003a 0x23ec1ed88950686))))) (q (q (q (q (w 0x18940cd80350436 0x40c29d8b308017 0x2c46984bd050a 0xe842dc88950686) (w 0xf6c1a9834f0e12 0x23ec0098019003a 0x189401a821b0336 0x9fc43581028017)) (q (w 0x18e31288d3097a 0x1c6c18387d50679 0x88402e80630362 0xd3c384800b0432) (w 0x6400e83db06a6 0x23ec10d819b0026 0x188a005c625006a 0x125201ac4f10b5e))) (q (q (w 0x1e2a02ec35106a6 0x552031c78d000e 0x140c09940b38876 0x1994358859e81b7) (w 0x40e21a898e81cb 0x4ce00380030f99 0x4f63bb80030385 0xdfa0b7c1150d65)) (q (w 0x36402c417b95a2 0x61e1c6862e80b3 0x65606c845b08e9 0x219a0cbc1751471) (w 0x27c3a841dd8022 0x77204fc1dd0abe 0x1ec404f8737000e 0x14740b28526813f)))) (q (q (q (w 0x77e0e5875082cb 0x4435981150e76 0x27e04f80170036 0x766392830703b1) (w 0xb0204fc09f0ea2 0xbc13e41e18f5e 0x7fe18c89fe805f 0x86e2b38a250ac9)) (q (w 0x30a110c4d1090d 0x8961be83fd07e2 0x77a11dca7b0b8d 0x77e00b801b0022) (w 0x45435987b103b9 0x77c35689530d72 0x4600b801b0022 0x16a40dc85770d69))) (q (q (w 0x1acc40682c50b4e 0x441a881890232 0x219c19086b2802f 0x16e200dc489022a) (w 0x7762b9856d04da 0x1aaa0efc68b0435 0x2c3554245860e 0x1ad42f780168493)) (q (w 0x187c27a85a910c6 0x924573801b0c42 0x441eb83d10796 0x62c4e289dc84cf) (w 0x1a640d488f10d4a 0xafc35a81c50382 0x46400b86b30bde 0x9141a284f510c6)))))) (q (q (q (q (q (w 0x6c4c580350d56 0x2b9c13385f90b9e 0xf5c1e883cb0492 0x45c35940178022) (w 0x15dc2f681b90536 0x188c35a85a70bde 0x99c2fa801714aa 0x6c1a983510312)) (q (w 0x27140c040178022 0x15f435486a50d4e 0xb5434c8929081a 0x15b42f6829b0d66) (w 0x1ad42d385b10bde 0x188c2fa85cb0bf2 0xd140c4862114aa 0xd41a7835306a2))) (q (q (w 0x924573801b1316 0x441eb83cb07a2 0x6840934117802e 0x6a42ec85df09be) (w 0x1a6402e89290672 0x218c08c86b305aa 0x5c08b84e509ea 0x2b9c3558245069e)) (q (w 0xf5c1e583d10492 0x205c35940178022 0x6c00b86b9022a 0x1ae4169816e8037) (w 0x1aaa00bc01b002e 0xf2c00b8a0b0396 0x5e00883d707a2 0x2a9200dc5051549)))) (q (q (q (w 0x3dc241405d8a02 0x101c0258a08822f 0x12c421b88ad12fa 0x1ab2093c35f096e) (w 0x1ab20c0c0e701ea 0x1ab20c4c1070222 0x1ab2039c07900e6 0xad20d0c07500f6)) (q (w 0x11ca0d4c5e50c02 0xa0c18441cb843e 0x4fe252813e843f 0x45a076c46501d9) (w 0x3cc110411786ea 0x8bc11682b08443 0xfc0678350848b 0xf241e984e0807f))) (q (q (w 0xe841cc8012819f 0x99e08a876c8493 0x9a608981090d71 0x239a139c10f0e09) (w 0x1a2c3308a150bee 0x77c32f42778d12 0xa0627a827283bf 0xa4e29288bd1429)) (q (w 0x22b44be8067072d 0x193450a429b886e 0x79412142a783e2 0x250c11689dc83cb) (w 0x26fc3be42b38b36 0x170a15bc383073e 0x9dc10d42c7886e 0xbae13c85c8859f))))) (q (q (q (q (w 0x87e34e821f1229 0x4f217fc17304e5 0x2924362430b8016 0x3bc214852702e6) (w 0x10a429381710dca 0x9a41858779095e 0xc9e09e810f0e0a 0xcbe293817104e5)) (q (w 0x1e0a19ac51f04d1 0x10f42914327864e 0xd42d889c4866f 0x7e43bc43398a8a) (w 0xf7c1b2851d0eea 0xd5c3c1813d07ce 0x7e421b8778867f 0x1e0c09e877506d2))) (q (q (w 0xadc0a2434186ae 0x172421483411136 0x19fc0c7822d0ea6 0xb419f865d106e) (w 0x23744e2854506ae 0x1dbc02485b10b5e 0x172c31189310efe 0x4f419086210bee)) (q (w 0x90a0a2c53f0f06 0x1de20c7c50b0a1a 0xac1a342b78336 0x1de425c832e867f) (w 0x184430586030c4a 0xc9c214813d0bf6 0x12c446e87268683 0x1de417f8527096e)))) (q (q (q (w 0x110c220850f0d8a 0x1dbc1218405083a 0x105c3ba84290a7e 0x180a1a1c13d064e) (w 0x1de436286111626 0x221422384490bc2 0x1dd421483410686 0xd0609e8327082e)) (q (w 0xd162d3850f11b9 0x220438284f5136e 0xd1e09e86e50c06 0xd1c25c832f0279) (w 0xd3609e84170eea 0xd041fa8343056e 0xade09e8429064e 0x18940cd820f03c9))) (q (q (w 0x267c39341e5827a 0x1dbc21e82ff117a 0x83e09e83450a7e 0x1014107874d0d89) (w 0x1c94107c2430492 0x1dd40f28779056e 0x213a17fc13d082e 0x159c04e81b9010a)) (q (w 0x69418682fd0b52 0xec308877d0482 0x178429b853d0aba 0x168444283710806) (w 0xa0c0558a508077 0x5c427a88ba813b 0x2254301809d0e0a 0x105c3ba8725061a)))))))) (q (q (q (q (q (q (w 0x84c3a9409d827a 0x20dc10d82790efa 0x21344e8876d0b96 0x122427a89ad0c3a) (w 0x1dfc3308689075a 0x4dc45a41a58ede 0x63c44088590062 0x10bc13881a50e0a)) (q (w 0xd141a685c5086a 0x27430885970b46 0x4f423384970e4a 0x2c4c1a340318bf6) (w 0xbfc01886c5087a 0x1dd40f287790076 0xc615b813d082e 0x1b9409e84af065d))) (q (q (w 0x11ca01dc0310996 0x77204ec62b067e 0x1df42f7839f0a7a 0x4f424483450436) (w 0x198434483d3075a 0x17443b7877f092e 0xec21a842f013a 0x132c26486e50eea)) (q (w 0x14fc1d6877f092e 0x1df201dc031095e 0x221429b853d059e 0x1dfc3b7846909be) (w 0xd1428983ad0912 0x2762178435027a 0x2ad41b982490775 0x5d43cb86c4826f)))) (q (q (q (w 0x137c04e83710a4e 0x1dd428984af0282 0x276392813d026e 0x27437284dd041d) (w 0x1c9409e81370eea 0xc601882b70076 0x4f4018800b0ef1 0x4f435f82668063)) (q (w 0x1df42bf87530502 0xc2c3bc80310af2 0x9b42b94031827a 0x17bc1cf853d0af2) (w 0x293a01dc5b70b72 0x514133409d80fa 0x13d4018877b027a 0x4f2018c30b0ef2))) (q (q (w 0xc60188705021e 0xeca09bc3591171 0x13c4215861d081e 0xee40258396831f) (w 0x10ac28e41a58766 0x91c05041dd89e2 0x14f42bd8afa83cb 0x40c0ff8836841f)) (q (w 0x16a429c82b30cfa 0x84e07b895c8207 0x9a408f803711b1 0x8cc2a54037866a) (w 0x11fc02084ac823f 0xd408187268083 0x1dfc3b788dd086e 0x13ca081c98b0efa))))) (q (q (q (q (w 0x15ec16542478856 0x13b454242678a7a 0x616088818484d3 0x9b623b85d50559) (w 0x9c63db80030f3d 0x76e2f883a303b5 0x1842159c467111d 0x1c3af42b789ae)) (q (w 0x18da17fc75d0597 0x3dc1e8432786be 0x1894484432f81d2 0xa7c00b4335860e) (w 0xcfe15d81af056a 0x6221a0c4cf1575 0x60c01f4189822a 0x87610e8978807f))) (q (q (w 0x2b4a02ec46700b9 0x161c072434385a2 0x72e1af81ca81cb 0x121a2c3491029) (w 0x2764024400585a2 0x2ce0f180b28093 0x30c05d82650161 0xd1e009801684cb)) (q (w 0xd263fb86a10bad 0x2caa1a6c0070f9d 0x276c0f643518862 0xd8e07a8aa286ab) (w 0xda62bc83770ab1 0xb6e16d82d90581 0x17bc29e85791051 0xdfe07a82ba86e3)))) (q (q (q (w 0xe3e00380030fa1 0x1492041c08310a9 0xe4621e817309de 0xe663b580030eb9) (w 0x4c609884c70959 0xe8623184c314bd 0xe8e07a80e70d55 0x1da21d4c7ab0b8d)) (q (w 0x186409043ab80fa 0x1c3eb8a65075f 0xeee00387d70406 0x2fa1e5c1711495) (w 0x130c5688445015e 0x1fb427783ca815f 0x3b41418999015e 0x23d435580890d2e))) (q (q (w 0x1d440b189650f0e 0x1f241dd86fd0912 0x29c418188e90aa2 0x22609080070fae) (w 0x2be10985eb11e9 0x484044871d0572 0x1aaa044c0070fae 0x2240808a430aa2)) (q (w 0x2261dd80070fae 0xb4c43d854706dd 0x44c08486aa81db 0x259440380888203) (w 0x2bc08082b90fc6 0x22607c85510242 0x1c3f18109075d 0x22ea109c0890fae)))))) (q (q (q (q (w 0x116c2b1428382e2 0x3d4080430388b2 0x1f5c00387e30426 0xc0c23a42138112) (w 0x44c3f1430388f2 0xebe04487d7000e 0x158c31a83310fe9 0x175414b81bf126e)) (q (w 0xb04162828d0ba6 0x1f2419084ff09f2 0x4041d5871d0042 0x1fec0908109021e) (w 0xe8c00387e30f6e 0x84c3b582d5075e 0x203a010c0890fae 0x43c38e81018642))) (q (q (w 0x1f5c00387e30042 0x84c3b582d50112 0x8408a87988043 0x2243eb80070fc6) (w 0x2261ce83c08043 0x11e44ea83eb10ed 0x2a2c160421386be 0x4f2198c5d508b2)) (q (w 0x257c1d1c783022a 0xc2e18587828757 0x1df42a485ef0531 0x79e0dc81c103ce) (w 0xd7c2a485d30585 0x31c2d9829a8533 0x103c34a88770d16 0xa640f5854115c6)))) (q (q (w 0x1dbc3bf85990b36 0x19c0a6899b0912 0x10dc1d9838303ce 0xeac185877912fa) (w 0xe8c3b6877306be 0x1e0c0188583027a 0x49a063c1e30a7e 0x1de40638637042e)) (w 0x12243b7877f0616 0xc43b9835f027a 0xc78f06 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16980287575),(2,2150079035656319750811386629996548),(3,712789),(4,17614319630945116237413140402324873222),(5,16980386007),(8,163),(9,119860593524869),(10,1491011),(11,9798992004),(12,119860593524871),(13,9076811512392852299911),(14,119860593524883),(15,121502545027104),(16,2064565),(23,32038674262801896899411984),(24,139101711269940),(26,6510207038),(27,118211795648564),(28,8154397711225463095432),(29,1076486219453022409),(31,896314743211597958),(32,41542878107970445532528149560772698246),(36,3726665677542347014175),(41,9076843046387410083975),(42,1040433780048076967),(43,8412201745201760739369),(44,14647097636781151133702),(46,1108009218089869447),(48,6912983127),(49,117661972742198),(50,40136872173575),(56,2656412220204165152772),(57,963850594338021462),(65,117111478722705),(68,8560226112736668483719),(71,16980385975),(77,65894242622850079749456006),(78,950370033166598281),(79,1335399),(82,3099219652963989602310),(83,542270936400149693301561327748),(86,60479448145951),(87,117110136184965),(89,1031364450600689681),(92,7181443145),(94,3726683702386955296809),(99,810703463968571433),(100,7181353014),(101,1204360),(103,1135030266232430748),(104,60480052453449),(109,139103322202271),(114,4021840609816753848364),(117,8117526762517597233299),(118,262463237633904823839481896966),(125,6678482552090996744340),(126,8117526762517462917253),(127,139102516584605),(128,51680805052447),(129,569506823312168248774127706164),(139,117112082866309),(141,3394583748519991353364),(143,486444289657118765),(146,9076843046387410387110),(148,1108009218089869510),(151,2150098843603716459575852614696964),(152,75566165760667020611018909),(153,139103254085719),(155,436895898602676297),(156,67),(157,70126147096801536703266948),(158,139102583685172),(159,995397782834733202),(162,6641282781778540920863),(170,69217201639274392783757329),(172,11274756136),(174,66498963570875804693971084),(178,436899746759041055),(180,70126147137343280272277672),(181,14966702223),(182,554663333667964613441755398280),(183,968354193227153462),(188,10773389486384832880644),(189,65894316409826377138217092),(190,1013430876330254481),(191,218259904036963),(192,963869836059918422),(194,116560514547796),(195,119989687954832939647385604),(196,12282003542),(199,549492486155345988),(202,50583239565331),(203,436900845800628241),(205,139103322202327),(206,10773348923201055662084),(207,30790016974879),(208,963863238788849750),(210,98531217821736868141146180),(212,1157564209300938900),(216,810742502202318980),(217,1026919682631073957),(218,30790016999455),(219,1026919682631049348),(225,117661972725812),(227,17614360195764928077432756408097587204),(228,10846928735012546469894),(229,454914145604149284),(230,727939572774482331711354249252),(231,123159597981865),(236,16979877940),(237,8560329705973458854023),(238,53332488609865),(239,18279035132505850278052481566780014636),(240,594522433571446834),(242,918838238302544004),(248,722987208154421992249087819780),(250,56825306493162428996239440),(251,711654512695975969),(252,1139534415213011140),(253,1139534415213011077),(254,76472970796831935483322516),(255,7382458423),(257,117111478722729),(262,140752589652175),(263,1040457422433755271),(264,436889300727308295),(265,2211045120614873819911350741155844),(266,105015642783906),(267,486445391383535689),(269,98531513046213137300832328),(270,95117487751301),(271,1153022120793710737),(272,123709353918621),(273,6375989296),(274,64080448024510723427205252),(275,43984559145005),(276,102266259734690),(285,1013431976713895984),(286,60478508638253),(287,92368037134376),(288,851279296895164548),(289,981897982156111924),(290,252230719479586836),(291,436892599463444511),(292,8043748802220925706402),(293,1139537711398125655),(296,463901551636127791),(299,252231819058339855),(301,990909029768831124),(304,450660955346230907172350394502),(306,62871743390167550533894278),(307,1139537714687090857),(308,53332153065504),(309,125355601207437),(310,3136252768095167610900),(312,5839159363),(313,118209580007454),(315,98833596927163654625394754),(320,968372882441494580),(321,436900846605951005),(329,119687567288487813189222432),(339,1182075624587707867878065599613260606554046468),(345,9335160511064878801074),(347,9335178530960543686844),(348,16912736388),(355,60480388079689),(356,121502545199177),(357,117659019157544),(358,76473782489599975722557588),(359,18279035132505850683916883285152170050),(365,33539064528951),(369,418865005472260125),(371,125908377215123),(373,59378996977705),(377,33551602609415338357899308),(380,53332421533776),(381,1153010575720292497),(383,117661972627496),(384,1139514621251829917),(385,32039928803546089866297350),(388,103915527094429),(391,1153060604975915181),(392,463904850171043881),(393,454917442998018089),(402,981897982156013608),(403,486444291267928137),(404,105014904504479),(407,959380530956247174),(408,2150145892881844370974054875062316),(409,454917444139106381),(410,1139534412930891935),(411,436900847075696657),(412,2251597559515532718143743237537850),(415,1031427680908771462),(416,1139534415615606868),(417,30240126918697),(418,1787980734951661572),(419,981897982155833478),(420,2474706541639984282934696663859250),(421,1139534415548350626),(422,125358553464919),(423,887298196832829572),(424,436895898267099168),(425,950348591616016516),(426,16926990841658739140116516),(429,454914145067278348),(433,12148088965),(436,8523427210626784854149),(437,11953940561512800755716),(438,11953940565911115702276),(439,30240126828564),(440,1040457422434017446),(444,262471399174598936929398964252),(446,954875284611965060),(447,103366241058949),(448,99515802632276),(450,436891499951816733),(455,139103656788055),(456,53332152672273),(457,12027664488512367419398),(458,65894131933376791251583111),(459,12027736550504854511622),(460,92364815892520),(461,3579091728800491675677),(464,1031448024424554697),(465,12282396724),(468,87046717656260029073047580),(472,123314344747336647575863325),(474,17614096554155175573891340048665821190),(475,1040457421158686884),(483,15053020595190753755202),(488,932334193106534532),(491,986377388634980484),(492,126458200178887),(503,59377386446895),(507,67707446857794294348103816),(508,1153060606586691772),(509,3726494533608876089364),(511,1139534412125585567),(512,56631157776457),(515,7248404551),(520,5839118409),(522,139100368961693),(529,131406002454727),(531,1153060607123661005),(540,436889300593090577),(555,8255234118),(581,6308978775),(585,55531914371117),(589,5369094183),(590,6308913231),(593,1008928926910234782),(595,990909029500035205),(597,139102516822173),(606,139103321890985),(607,495452588557656105),(620,959379434061930644),(629,10671390774),(647,1071983720276877513),(655,14295302277),(675,262463237855265752723526688774),(680,1212551),(681,77380587534781988608811208),(692,8523251546599468048471),(693,56630217932847),(698,125906229469331),(706,53332153016352),(708,16912539678),(710,3726512549656988655657),(713,7248150575),(714,9335115471767988977758),(719,1639370194458083372),(736,120960574849181),(769,139100904914972),(770,77682819007702244307738820),(788,980480550969006219568494362665),(789,436895898602283028),(791,1787965337157812228),(792,3394583746320766631956),(794,1842008532686258180),(795,486444291267928132),(799,3252501),(800,3350811),(803,3318049),(805,1153018272503029917),(806,3252517),(808,10773348932546904498180),(810,3252519),(812,3350823),(813,1769972931565568044),(814,14352044320389790793794),(815,1783483730447679532),(817,1819512527466643500),(818,1842030525603495980),(821,3350833),(825,3910984495092619116572),(827,3350845),(828,103361475756112),(830,56631425949743),(832,3252549),(837,3252551),(841,15053034108739421585474),(842,14610298737421724516418),(844,756685010740740136),(847,2066274051777483743252),(854,963850593599782998),(855,32946918338680239438708780),(863,56631157514281),(869,3984951614273510252564),(879,1130524467044843668),(884,74357498236005667501891719),(885,1031448572636463213),(893,144293681705804253919104083220442311180294),(901,70428452293635046798360720),(909,139103321890992),(915,33249149793584996378312770),(917,486444289657053225),(920,70126110207819738898407560),(922,454893802491289620),(924,123314344747336099095494722),(926,463926291520200745),(935,463901551636160553),(940,17613609731753707957505723450309787652),(952,17613609731753707957505723451719188486),(960,1026941673467609245),(963,8412530547011919970441),(973,139102516601013),(982,4161200181),(984,3691421727),(985,139100503318685),(986,32989040254996),(988,959359089606967336),(995,8560329633398040092711),(1013,25691887528330433782775813),(1023,463922444504809545),(1024,463924093772251215),(1025,91812979466290),(1026,6308913214),(1027,12148162717),(1028,2150098843603716500108249126813702),(1029,53332622417937),(1030,60477300736055),(1033,138003474981012),(1035,34088619008053),(1036,118208774602782),(1037,116557091602462),(1041,8707894651363880632489),(1042,900801844728102964),(1045,7382745175),(1047,1013427028241260745),(1051,262470492037476332793191841836),(1052,117110606307475),(1054,120960709206197),(1058,139102516387987),(1059,103366375415956),(1060,70126110207819738898301060),(1062,6308716575),(1064,9445872501804106473676),(1065,60477233561645),(1069,3136252770294392332308),(1070,40136737955848),(1075,8859074590),(1080,10537205893),(1083,32039670540121858879045636),(1084,2150190453584585897409895756611588),(1085,270246767659229220),(1088,1139531116677685405),(1090,9335097462319832735945),(1091,279253966913970214),(1094,3726494533608741871654),(1096,436895898602479645),(1098,139100905914530),(1100,17614319690372888063741565640496234533),(1102,8412616117598292582454),(1104,743126927422144532),(1106,53331213467716),(1109,40136738152465),(1112,109960827248721),(1113,990895282651799685),(1115,6308741171),(1117,436900846605959197),(1118,53332018831392),(1119,6715317457704702353462),(1120,15100870713),(1121,117112082432093),(1122,8560320698775009263749),(1123,70126220370307542717759543),(1124,1031445275242299525),(1127,16913195038),(1128,118211727753246),(1130,1013430876867526815),(1132,118211795779732),(1134,126455917699124),(1137,6715317451105015078933),(1139,8188125278),(1145,3910984495092619059228),(1147,3910993503941141241884),(1148,1044961022799544357),(1149,1153060607928934601),(1152,13490167941),(1153,1153060607593250978),(1154,54432000286788),(1161,1040435979809603759),(1162,1153024870982107281),(1163,1472713363241877508),(1164,103366240837765),(1166,126458065182804),(1168,1153060604975792276),(1169,11274756149),(1176,6308716599),(1177,102266460979345),(1180,6912868400),(1182,60480052568102),(1183,8560329696077853819015),(1185,7248601136),(1187,1013429776953188487),(1188,3691421734),(1189,9335043396576530505822),(1190,50583642480708),(1191,12752224305),(1195,1139534415078768788),(1196,8412674663849934520452),(1197,846773498512949407),(1199,100067638190121),(1200,1040432130377367639),(1202,963869838073380998),(1203,135802303979668),(1207,6308732987),(1209,144294180511140777748496927745627511922725),(1214,53331213451272),(1215,6936790978778857381956),(1216,47832514355231),(1217,1139514621787815964),(1218,65894242622850078675615876),(1220,56631627276329),(1221,6510305342),(1222,15053020599039849799746),(1224,6308945939),(1225,1918587496001439842308),(1229,53332421550148),(1231,53332421550112),(1233,45633893761079),(1235,125906363785349),(1236,6509813777),(1237,463924642386993193),(1238,60479649538079),(1239,7674777890300112208007),(1240,12147892357),(1241,53332488200209),(1243,9335043396576530382928),(1244,30790016966703),(1245,252231819058290695),(1247,6913040454),(1248,382836208453361669),(1249,1040455223679312073),(1250,32946955232168386186657838),(1254,8187682863),(1255,423386197487181862),(1256,6308634671),(1258,454910297112125460),(1259,1040453574143418569),(1263,262473817100029646078455365636),(1264,74357719601440902302277839),(1265,139100503318676),(1268,8117526769664624156820),(1269,139100503318692),(1271,876638),(1272,1153060607929000143),(1273,7379508363184359145493),(1275,117658348167263),(1279,7382483003),(1283,67627347927078),(1285,981902380337037398),(1286,262463237670807323034782048274),(1287,5838921759),(1288,3468379729814993911815),(1289,14942340134597927993410),(1290,14610298741271156064322),(1293,1153060607929049247),(1294,609136625549358428175966994566),(1295,1044949476249747589),(1296,936859236700815495),(1299,463901551636135943),(1301,109414628065353),(1302,727939875633203098366972854311),(1304,119859250970779),(1305,53332622934089),(1306,117110606307506),(1311,1153045213558153375),(1313,13490364549),(1314,1139534412930891924),(1315,1013430876330598559),(1317,53332622778400),(1318,59380137852945),(1321,56631426146377),(1322,6912983102),(1323,53331213156383),(1324,53331213148189),(1325,1044962118283829335),(1326,16911876126),(1327,1031445275242807497),(1328,454914145604149268),(1330,959376683940782227),(1332,936859236700815493),(1333,1031445275242733716),(1334,120960574963845),(1335,11342684293),(1339,1040435979809603750),(1340,1031427680908943508),(1341,123709958094929),(1342,53332622434321),(1343,1013430876867518665),(1348,3136216739298148761629),(1349,262470492037476332793527459884),(1355,1031441426750709908),(1357,15089819494550180372486),(1359,1031445275242733749),(1366,5963280980168559283894661152817157),(1371,139102651064477),(1372,549493036112338997),(1377,8560329692229227577479),(1381,14905446626656480772125),(1383,436900845800644625),(1384,1031444175731146949),(1386,745559),(1387,17614238568165740544017971682778382365),(1388,9335011878529454563485),(1389,53332488224799),(1393,60479649685552),(1401,8188166223),(1408,120960574890117),(1409,53332488675408),(1413,53332488675401),(1426,6912983078),(1427,7382630445),(1428,123314492361823284776943661),(1430,262474118076930293647676858374),(1432,139104060448925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f406380370ee9 0x6f42b340c78f06 0x4f43c141278b5a 0xdaa0a6c037027b) (w 0x19c15341bd8056 0xc0c1ac8361037e 0x1db43b7877f08f2 0x7c20f3c3a312be)) (q (w 0x193431781bf00ce 0xe8c4af876d0ede 0xc6414a82e483e3 0x7c431482958bf2) (w 0x51c06b80dd0286 0x77428e84e903ce 0x1db43b7877f0972 0x35e21b83a3018e))) (q (q (w 0x1a540bb83590871 0x1ac07140dd8c8a 0x4dc1ac845b12fa 0xd840bc81f281c7) (w 0x10e4036827b149a 0x38c32e864302ee 0x13c406e863f0c9a 0x1dbc3bf84f509d2)) (q (w 0x35c1d1895f018e 0xa5c401857681bb 0xe0c4db89930b4e 0xecc301806b00ce) (w 0x17bc29e878312fa 0x14743be84af08e2 0x1dec3b680dd0d7e 0x10dc1d1895f018e)))) (q (q (q (w 0x127443b40dd81ae 0x12dc28b806b00ce 0x38e23c897d08ee 0x8ac17581b10dd5) (w 0x22cc2d885af106e 0x14f43c18603136e 0x14743be84af0962 0x1dbc3bf86bf1262)) (q (w 0x1d4c063877b0eda 0x50e37284370746 0x51e278851703cd 0x51c0a180b30d89) (w 0x374071835706b2 0x70c3ba877f01ae 0x1d4c4af80c70ef6 0xed206bc7790746))) (q (q (w 0x7c40008361072e 0x18544d18349052e 0x1a2c39385a90c36 0x267c1a8829309e2) (w 0x1dfc21b80d71496 0x1c063876d0ede 0x1d4c4af87790eea 0xc43c140c78746)) (q (w 0x31e06387730063 0x9e013802d03e5 0x1552063c14d018d 0x17bc29e856d1456) (w 0x4da06bc5a711ba 0x35c393861f0b9a 0xdc3ba876f0a7e 0x147206ec4371316))))) (q (q (q (q (w 0xc43b984370502 0x13d40a240e38ef2 0x1dec13983a30eda 0x3920a2c7790287) (w 0x170c18f81478462 0x237408185c703fe 0x51429f857b0207 0x31c0718775096e)) (q (w 0x10dc01b83a30eda 0x51601887730ef2 0xe8c3b6855f0205 0x8c45714103886e) (w 0x10dc2cb80e501ae 0x1db418f83190a7e 0xe94121414d8746 0x169c06b856d0b42))) (q (q (w 0x1c14440814d0b86 0x17bc3c184370642 0x14fc081877d0a7a 0x57a06bc3a30eda) (w 0xacc09a83b7007e 0xecc121830106ae 0xe0c1d281d100aa 0x16842d3856d0ade)) (q (w 0x35c01a80dd0e4e 0x17bc107853d04ce 0x1c9429f81030efa 0x1e0c25884b70ede) (w 0x12bc3ba84b90dca 0x10dc01b80c701c6 0x51401887730ef2 0xc609e87790286)))) (q (q (q (w 0x4f4018800b0f05 0x171c118802e8063 0x27dc141402f8b86 0x102c54540378e22) (w 0x1ed4402861d05e2 0x11e42e6845907be 0x12e428e80df1122 0x1564d88866807f)) (q (w 0x14840ba81710da2 0x31e3ec86f10972 0xad202ac16300a9 0x2ea06bc29f01ce) (w 0xa2c22280a900e6 0x13141318a0b0142 0x12f419e830f09a6 0xc1c312871b1206))) (q (q (w 0x1ab4078873b0042 0xd52050c0e701ea 0x134c50540bb8376 0xc1c01840dd898a) (w 0x17400d801881c7 0x176001834c8037 0x39e402849d1515 0x5a081c45711cd)) (q (w 0x1f5a09ac10b020a 0x4c209ec7e3000e 0x94412f41318a06 0xc7c12b85b5038a) (w 0x5164dc825e8287 0xb0416d825511e5 0x288400b414d8586 0x71a0bbc109073e)))))) (q (q (q (q (q (w 0xb4c3d682c304aa 0x133412d4179851e 0x6ee08980168363 0x71652181c38212) (w 0x5a0e3c551002d 0x41c00b41d18546 0x1bc400386ee83cf 0xce01983d083e3)) (q (w 0x1f62107c38f0fb9 0x1743ed422b8266 0x3f4075801680bb 0x41c03c801681d7) (w 0x11da083c1210aa2 0x2f61af80bd0ba2 0x1242121c4e70915 0x154c29a42518716))) (q (q (w 0x44c1a74255899e 0x264dd800884b7 0xa3c15e80150176 0x14c49f425f8326) (w 0x99e15a803080a7 0x9ce3ad835f0eb9 0x111c22089470135 0xa0600989848137)) (q (w 0x7600e8019068d 0xa2e2b984230add 0x7200cc0190501 0x72140c4cb09ba) (w 0xd3a149c4c909ae 0x11fc53684ad019a 0xa5e223801c819b 0xa6639583df0b91)))) (q (q (q (w 0x22600e89470111 0x120214dc4db094d 0x1062fd84c90082 0x2142151c3050061) (w 0x13d440c42a7879a 0xa9e26482a6856b 0x1362161c09d0241 0x44c34c42e581e6)) (q (w 0x248401842eb8212 0xc1608887548603 0x8fe2348399047d 0x1ee4241837505d5) (w 0x11a41cc875f08c2 0xb243ad423f847e 0x11bc3ae823f090a 0xb26069845506ae))) (q (q (w 0x147417c814906f1 0x1d7411f875b1496 0x14720a4c7670eae 0x16642dd814908da) (w 0xc415582c90a8a 0x175c04789eb0ec2 0x25bc31082df0ed6 0x62c2d781590bf2)) (q (w 0x25bc14887550552 0x147425889c51516 0x18742d885af0b76 0x5643b387570c42) (w 0xce20a4c59b0b32 0x19e42fc85f70c2e 0x173c3ab82a90a86 0x173444886e3061a))))) (q (q (q (q (w 0xa460ac876b0292 0xb262d889d10b8d 0x166c3b382910ce6 0x5242e688910bf2) (w 0x188c19188188523 0xa4421785bb138a 0x1d5c0a485f70bf2 0x1d820a4c46905fe)) (q (w 0x11a417f81490016 0xb8c18241498ed6 0x120437182918f72 0x292c28e84af156e) (w 0x11840058761086e 0xe6411f875f0eb6 0x5263b581490eba 0x20f424082910061))) (q (q (w 0xad4525851d095e 0x118411f875b086e 0xe6211fcab70dc6 0xdcc0b44291800e) (w 0x3c6078803082d3 0x171a14fc29f0061 0x1f4a15ac5b1139a 0x92a16fc7fb0006)) (q (w 0x1cdc244822b066a 0x92e0018a0f0e1e 0x9e407342eb800e 0x1ac4be835d004e) (w 0x20ac20786290c5e 0xb7c24684910486 0x94416a800704e2 0xbac27689311322)))) (q (q (q (w 0x7c45378134804f 0xc45858a4b05c6 0xa4412584ed0912 0xc507870f004e) (w 0xd8c40d4243800e 0x9c1488a0f0486 0x250a013c0070006 0x201c0184235846a)) (q (w 0x3e607c80308487 0xc2125c2bb0061 0x69c01840f581ea 0x94614e8030834f) (w 0xc20d6c1ad0061 0xa940db41af835e 0x6ce15281b2836f 0xc2138c9190061))) (q (q (w 0x25fc018429d861e 0xbae4b280308577 0xc217cc7870061 0x211c018430593c6) (w 0xc2e5218030860f 0xc2187ca9f0061 0x1e6c018433994f2 0xd361c08030868f)) (q (w 0xc209dc2a50275 0x73c018434f8aea 0xd564d88030839f 0xc21aeca650061) (w 0x80c018436392b2 0xdae4d380308407 0xc21bcc71b0061 0x1e0401843818f66))))))) (q (q (q (q (q (q (w 0xe2e25e80308707 0xc21c7ca450061 0x3ec018439792ce 0xe6620a803081f7) (w 0x27ca07fc0ff0061 0x28d401843a3854a 0x90615282408757 0xc20d4c1a90061)) (q (w 0xcd401843af9072 0xcfe19f8030866b 0xc2041c0830061 0xdfc01840218042) (w 0x2be057803086ff 0xc20e2c1c50061 0x31c01840a18142 0x6060c08030818f))) (q (q (w 0xc202ac0550061 0xa940b4403181ae 0x1f2c507870e81af 0xa961478a8882d3) (w 0xc021dac27b03e5 0x11d4180c0d301be 0x12bc3e5873b100a 0x14cc27284d503e2)) (q (w 0x28fc38883210882 0x1894047806301ba 0xffc4dd875e876f 0x1c421ddc5d50e76) (w 0x11d42ea83bb033e 0x10141db87bd0606 0x1f7c03184af01ba 0xe2a06ec08f0f96)))) (q (q (q (w 0x374181c8c105a6 0x18943e5873b0602 0x13540f8808f00c6 0xc0629e836881bb) (w 0x201402483331131 0x16c42d786210b96 0x38c48143338c46 0x1cec48143698c4a)) (q (w 0x7c21c5c0dd0c4a 0xe2c176830d054a 0x1cec18180dd06d2 0x37604780630f96) (w 0x1fac1584303827a 0x139452a436981c2 0x23c3f1438b8a5e 0x154435643b78fb2))) (q (q (w 0xc003870e8777 0x1c3c00387108783 0xa5e22082968797 0x5de1cf8a6902ed) (w 0x179c07b82410ab5 0x2322120c47f090e 0x1043fc43cf81ee 0x1d1c230801b0252)) (q (w 0x33200dc9c30a02 0x6c2ec84810226 0x11844e185010e8e 0x11844178a7f003a) (w 0x27c12d847e8037 0x6c2308b0101d2 0xca00dc4610902 0xce23e83bd00a2))))) (q (q (q (q (w 0xcc24183750375 0x4400e82970492 0x6c26684c308c2 0x134c124401b8212) (w 0x1f1c2484033898a 0x174c4d54041939e 0x7043dd8389057e 0x14cc0b5803880a3)) (q (w 0x251c03b80890e16 0xa741a684c504c6 0xde41c7834b067a 0x189447d873701c6) (w 0x36c51f801c8113 0x23ec04487b10e1e 0x1f443e580270f76 0xc2c09a40898c4a))) (q (q (w 0x1f2a04fca0f0e1e 0xf0204fc09f038a 0x18a066c13307fe 0x12240998003011e) (w 0x4643cc40db94ba 0x5ea094c71d0fc6 0x18940cd820d07f2 0x6c26781fb112a)) (q (w 0x1e2c3c6872903f2 0x4643c7401b811e 0x6c099c7d90e26 0x4f200dc0db0252) (w 0x36e234871d021e 0x4cc234800b01b9 0xc7c00d80db000e 0x2b6a00dc24d0646)))) (q (q (q (w 0xfa419840db82e2 0x48206ec47508f2 0x4a607c834f0342 0x1ef403682d50769) (w 0x3e4125818b00db 0x1b4403981208267 0x17ac3c68a970266 0x3e413383af060e)) (q (w 0x1f8a094c1290ebe 0x992094c12901c6 0x5741e983cd089e 0x34077810d0122) (w 0xdac0c4400f801e 0xbe414f80728267 0x96412e888680e7 0xd54433415d85a6))) (q (q (w 0x1f643e580c709ea 0x13d4080416b8606 0x1d7c43382d502f7 0xa8c1258339035e) (w 0x4cc3c6816b01e2 0x4ce09483030fb2 0xa7c12581af0775 0x5ae07882430546)) (q (w 0x1f6437884b91365 0x4a418187cb02d6 0x2a5a099c1330da2 0xcbc090416b81e6) (w 0xb9c04e83bd073a 0x15e41ec801106e6 0x11841b983c3077a 0x66e1738011013a)))))) (q (q (q (q (q (w 0x4a0d0c3f309c1 0x11ec16140138832 0x1d620ddc2e70022 0x6340c885d3024e) (w 0x15aa093c2b10556 0x12cc56b41c184ea 0x7041778b03038b 0x1fb434f8801024e)) (q (w 0x1f8c3b587f90dfa 0x34c2bc80470ff6 0x29ac06b85c106a6 0xdcc49181bb1602) (w 0x10a423084550272 0x118c008819b0136 0x106400c40d785ce 0x15fc41183bf07ea))) (q (q (w 0x27423185e706e6 0x49e0cd82e70022 0xefc09d88850025 0x90415b40138bce) (w 0x178c00c829307ea 0x9ec49c413b88c6 0xc107875f0da2 0x4ec22184610377)) (q (w 0xdcc06b80130af2 0x440cd8429013a 0x4e09382e708c6 0x4a400182430341) (w 0x66c04d8013061e 0x442f5846308c2 0x6ec067401385ce 0x26e21483f308a6)))) (q (q (q (w 0x1fb436d89b30df9 0x26c1de839d0526 0x251c1ca409b895e 0x297c1b983a1099a) (w 0x45c173801700ee 0x110c4d7409d8026 0xef402d8038819f 0x147427785888073)) (q (w 0x1f8c3f680390852 0x12bc04d80cf0526 0x15e4561403980ee 0xe6089803880b7) (w 0xe42bf805f077d 0x27403b805b152e 0x297c08b82e7002e 0x4e1b9801302d6))) (q (q (w 0x6623284630031 0x1daa01cc4ed00c1 0x4543aa405b8016 0x16c148875e80bf) (w 0x27602586348137 0x2362067c4f51099 0xc3407e40d786ae 0x8fc3b040fd89b6)) (q (w 0x1dac148875f0136 0x10d413b8392824f 0x16a42e18407086e 0xc3444886e28253) (w 0x4a42cb861101c6 0x1734026800b0ec2 0x2c9447381030bea 0x49c3ae87570ece))))) (q (q (q (q (w 0x1d74003876b0ebe 0x16841924129824e 0x17d42d783488277 0x21ea0b5c6110b2a) (w 0x57441b822f045a 0x165c2e185c90b5e 0x1b8c258830d02d6 0x10dc09b88910a3a)) (q (w 0x1d9c00589310ec2 0x49c3ae82ff0eae 0x216a0b5c28f02b2 0x11b4073836f0466) (w 0x10dc28e84b708d6 0x2c0b5876108b2 0xbfc29f87570ece 0x4a4093875d0eb6))) (q (q (w 0x1ba2073c76b02b2 0x18441d382290a9e 0x6a419f8251035a 0x1b8c07882430732) (w 0x10dc28e89030972 0x1c8400580e30ec2 0x1d6c17f85ef0a7a 0x4a43b281270eba)) (q (w 0xbfc02f80e70ed6 0x44c50e40e7824e 0x17bc0b5c39f022a 0x49c2bc853d05fe) (w 0x39e094876501ce 0x1894159813b0c25 0x15dc1d2876b01c6 0xb142d3828d0372)))) (q (q (q (w 0x1d843d6880d0582 0x14f407384f50642 0x4543aa81590bde 0x6bc1bf41299032) (w 0x2d41c6806e8277 0x11e44be83b30046 0x12dc1ac83510c76 0x2b8c11887270cb6)) (q (w 0x10dc27484f1058e 0x49c3ae87570ece 0x14c2037c7650b52 0x8c411d419b8c4a) (w 0x116c0c341a18b52 0x11cc1dc83b30046 0x1a4c1ac843308f2 0x68432f866501ca))) (q (q (w 0x1d7427287570ece 0x10a40cd4187824e 0x13940c385c30ed6 0x29ea0c3c7610b52) (w 0x170a0cdc0e709ca 0x1bc0c34147828e 0x4a43b2853f01ce 0x10b40a3822280df)) (q (w 0x39c29f806f078a 0x1be09487650b52 0x51e3b285a913fd 0xc6c3aa81190e05) (w 0x281a0a3c1470632 0x10dc0c3c2b50936 0x61a0d0c7650b52 0x1d940cd81878b52)))))))) (q (q (q (q (q (q (q (w 0x51c03781a10ec2 0x10c41d9406f8252 0x253c2e3414786b2 0x27341278a068337) (w 0xfa4482821a8343 0x199407286890d26 0x7fc02f41a98cb6 0x10f446a876080bf)) (q (w 0x250c2e1827d0852 0x17c32d81a90cd2 0x1d742d487030eae 0x6a63b38489024e) (w 0x10242e1805f01c9 0x17e2d481a9078a 0x6a6204823d0445 0x11d20d6c8d50e05))) (q (q (w 0x1a042e88473037a 0x16a428a8a15059e 0x6bc0d68760835f 0x167411885c70852) (w 0x6a424487570ece 0x6ee093875d0b52 0x6b43b08435035d 0x6a40dd85c30852)) (q (w 0x1d7424487570ece 0x187a0d4c5a9024e 0x1abc0d7849f0036 0x684204894307c6) (w 0x16a40d4805f030e 0x1d7424487570ece 0x1d94073853f024e 0x1d8200dc06f0252)))) (q (q (q (w 0x39c00d84f500b6 0x6e093875d0596 0x1c0c003810f0ebd 0x6c257851d09ea) (w 0x1d6c04d8761086e 0x245a02dc1270eba 0x69422d804b01c2 0x4dc0a3847912fa)) (q (w 0x206202fc43706b2 0x26b43aa406f81b6 0x16a408781150e06 0x14f42bc816a8137) (w 0x26c3b240e780b6 0x26b440c409b81ce 0x17cc3b287550b52 0x1c3af809b0bde))) (q (q (w 0x29a204dc1270eba 0x1104084869906ee 0x134c2628033064a 0x1d84089801b0e42) (w 0x16c148875f0136 0x240434c401b8ed6 0xe0a019c1130212 0x2741d9405b8036)) (q (w 0x1d8421b897d0e72 0x16c06c876b0016 0x12bc57989d50052 0xc9c2a585cb0ba2) (w 0x9cc3ab87670a8a 0x1d8c3ad81270eba 0x84a014c0330036 0x5242788a1500b2))))) (q (q (q (q (w 0x1d5c3b38541004a 0x1d8c2cc81270eba 0x63c34a405b8036 0x9b42a480590b96) (w 0x16643ab876700b6 0xecc4be804b1336 0x1d8c0ac8273086e 0x49c3ae875b0036)) (q (w 0x72c25783828097 0xcc3ad801b0ec6 0x92a00dc1270eba 0x12c00d818b01e2) (w 0x1dac1868b310ec2 0x6e01980290b2e 0xbfa014c237023d 0x1ba00dc1270036))) (q (q (w 0x1d7c00587610972 0x6c371876b0522 0xc0a00dc1270eba 0x72019c469000e) (w 0x133c009820d054e 0x222025c62511f6 0xf2c19086250716 0x189429a82971436)) (q (w 0x295202cc04b0066 0x14cc1e584e50642 0x1641a08441147e 0xcc312804b0112) (w 0x18944f8404b8016 0x16e026806480b3 0xc0c28989810199 0x19600580330e6e)))) (q (q (q (w 0x26ac2e8861b0ffd 0x19400d8051097e 0xc0c3dd80890712 0x164025800b0066) (w 0x441a5405185a6 0x14400580330682 0x6c50682a880b3 0xb4c3da80d500ca)) (q (w 0xbb414782bd002a 0x16418681f10fa6 0x29a032c00b0066 0x64499895701d2) (w 0x109c22881e5003a 0x19412a8535079e 0x16417e830d112a 0x4400580330682))) (q (q (w 0x12e025862500a2 0xcd41c780f902d1 0x12c005803303b2 0x12e20e89e08067) (w 0x552028c1a70495 0x8c04e405983c6 0x1e2a032c3b90766 0x1c368406f917e)) (q (w 0x23c3c640898d9e 0x2bc433409b8066 0x1f2a04ec0f90242 0x296401b87bd0106) (w 0xde38889a90da2 0x1e340c583210091 0xdc37883810732 0x4cc3ed81390e22)))))) (q (q (q (q (q (w 0x15436840378fc6 0xe0c257851d087a 0x4cc39d80f101f6 0xa2c3ee40a7806e) (w 0x17a42c182611312 0xe5c00d826b0f1a 0x20c08580730496 0x3e40e783470756)) (q (w 0x31c40587cb0da2 0x144c01b80a70de2 0x4cc3ed87e301c6 0xdc02a89f6806f) (w 0x6c036878c80e7 0x3e40e7834713d2 0x149c25784b90f96 0x1cc368843d02ea))) (q (q (w 0x1f8c289873b0316 0xaea036c03713ee 0x11c25c89df06ce 0x34c07c81810f96) (w 0x1f6c3ef806d0496 0x13c43f180e30266 0xbdc14a406d806e 0x9ec52689c50b36)) (q (w 0x284c02a86750da2 0x56c15d812306ca 0x62c16a80bb095e 0xa3400d838304d6) (w 0x3ec1cc87cb0f1a 0x3fc1c080f10486 0x13c44fb806d0de2 0x1f8c071803709d2)))) (q (q (q (w 0x1f6c39d87df0272 0x80c1ae40378266 0x58c175811d06c6 0x48404e8551015e) (w 0x1f641db80a10606 0x6a01bc133006e 0x3d409040558412 0x1ce071802080db)) (q (w 0x82036c06d04e2 0x42400b4083871e 0x44c01b806d013b 0x10dc3c44037806e) (w 0x36c376406d822a 0x12e437640a18e1a 0x247457140a78f76 0x31e1388120815f))) (q (q (w 0x31e0638105038d 0x3360ad813f0705 0x1eea06ac13b038d 0x1bbc04f81710b0a) (w 0x8ac1e080030f16 0x1c18280370912 0x71a071c021006e 0x332028c03100a2)) (q (w 0x14406a824b04d6 0x38c133803104a2 0x14608881e68063 0xc412581830105) (w 0xd32018c073018e 0xc401b80070222 0x1e2c019802080e7 0x3e401b800700e6))))) (q (q (q (q (w 0xe43e640738062 0xdc01880f9000e 0x1d400d407380e6 0x20e003803680eb) (w 0xd34088809f0f15 0x27e01880f90106 0x4443c580270041 0x1cc04f88250fa2)) (q (w 0xc407c8083069a 0x43c3864021806e 0xde08a87888063 0x874061841f0161) (w 0x1ce03c8219050e 0x1c1a03cc1150f25 0x44400b4083822a 0x424089816e813f))) (q (q (w 0x31e102801a8163 0x124a066c2d913fd 0x23cc33982ad0ba6 0x1e34001806281ab) (w 0x39e109821681c7 0x1632078c00705bd 0x3403940f585a2 0x1ce12981a0801b)) (q (w 0xa62002c1910009 0xa1400d40f98b32 0x3fe0d1801a81f7 0x6a088c27f0035) (w 0x15ec00d411d8512 0x48e2bf801a823f 0x6a093c57d0035 0x21400d40818102)))) (q (q (q (w 0x21e043801a810b 0x6a03dc07b0035 0x74c00d412983aa 0x4de0d5801a8267) (w 0x6a03fc07f0035 0x81c00d413b8402 0x4fe0f181b28037 0xefa0a3c1e30b01)) (q (w 0x9e42cf4149810e 0x55620785c7080e 0x31c53b80ff0429 0x39e1c380e681ff) (w 0x30a0acc2b5106d 0x13c05f415b823a 0x1ec28f404f8186 0x27e065809e817f))) (q (q (w 0x1e62065c13312c1 0x122406580e381c6 0x5a627e82d705a6 0x1c3c028c0bf00a1) (w 0x5a4383800702d7 0x5aa0b4c2d305ae 0x2ab20b5c0cb09fa 0x19541a2800100d6)) (q (w 0x456a86288003 0xaf427e884d13de 0x5be1e0871c8003 0x104409c816b0002) (w 0x5ae3d880e28003 0x1c244800102de 0xc3e4400182d2 0x400381698f76))))))) (q (q (q (q (q (q (w 0x5be10787f88003 0x5a2000c4890002 0x1c320b4c0070802 0x16a40b484fd01a2) (w 0x287c00b40018002 0x14f401d841d00a6 0xe7c2f7850f0af2 0x4543d8878e8077)) (q (w 0x14f409b88c481a3 0xdec46c4169823e 0x34606887128303 0x6dc11482a101fd) (w 0x6c06380fb0222 0x6da07fc1270266 0x6e00d80c701f6 0x27a01dc1090075))) (q (q (w 0x8ac3f6409f8a3e 0x60e18c87ac818f 0xdba006c0930019 0x18c2015c02d0056) (w 0x64c16b80df0972 0x1f2400987f4805b 0x646169887a8127 0x68623081170385)) (q (w 0xce019808f0f15 0x2522047c3210621 0x1ec00b41a38372 0x2e43e2407580ea) (w 0x3642388064834f 0x1ed40a6836e80cb 0x91c25c873900ca 0xb4c15e80150a4e)))) (q (q (q (w 0xf1a0a6c437051e 0x12dc0328b270b56 0xc5c0b281790962 0xda421b82bd002a) (w 0x1eb43da80d905a6 0x5e6117822682cb 0x1eb418b831d0ce5 0x5340b8816502f2)) (q (w 0x2a400e414d886e 0x13e02780c1012e 0xdba034c06910b9 0xac4be80250046) (w 0x9608e833a8047 0x21608e808500a9 0x272054c0ef0311 0xe7c093814906ee))) (q (q (w 0x1d20b2c3710252 0x842082c121020a 0xb5c3a741a9871a 0x6b603381ee8357) (w 0xb5414780bb01d9 0x5de1ab81768177 0x5a019c0330fad 0x4dc02a41af8a3e)) (q (w 0x5a03fc07f0246 0x4240d7412381ee 0x292a09bc1f70102 0x2c9c41b41af9426) (w 0x22f42d4818703fe 0x13d4278870f0e2e 0x1c1a0d9ca4b086e 0x5fc30a81151572))))) (q (q (q (q (w 0x694235835f0e4e 0x1c3c25b8a150d16 0x13c421b855f0912 0x6de087817f89ea) (w 0x28e18a80a302cd 0x26fc034838d01cd 0x2c9c393827d06be 0x1942d4818715c6)) (q (w 0x12e439c86f70cd6 0x28b2034c43706a2 0x19644df893d03fe 0x12ec34986af106e) (w 0x1bbc03982c7164e 0x1a405787d1123a 0x10dc525852709e2 0x6cc04140698172))) (q (q (w 0x149c52584f50932 0x2e40878073886e 0x12640db40838272 0x20c52585270172) (w 0x1942041c4370272 0xdbc3da89d506c2 0x2be2938065034a 0xc3402788b30139)) (q (w 0x2204386404f823a 0x39e29284f50f92 0x1c34440862705f5 0x59e008851309ea) (w 0x47401280a30181 0x1f24440870d061a 0x39c458808102ce 0x28e289801d089e)))) (q (q (q (w 0x1494018c4f50061 0x12bc02787c88183 0x22c404080310a42 0x28c1e980c10852) (w 0x55c16e812a809f 0x474061808b02a6 0x10a44c680810c82 0x149c0ca80db0d9a)) (q (w 0x1bb405383a31366 0x1eec3e2899f009e 0x1ca027c1390106 0x149c52584e902fe) (w 0x69c09c810f086e 0x20404b815a80e7 0xc429284291162 0x1b9a018c04f00e6))) (q (q (w 0x11ac36e80af0232 0x13d429381390972 0x122421b855f034a 0xfba039ca4b09e2) (w 0x1ed41b78acb0a86 0x664545408385a6 0x20c0a882c10552 0xb4c147802306da)) (q (w 0x1c3c377811900de 0x1a42af81a500e6 0xf1c32686810d16 0x285450984e909ea) (w 0x10dc525852709e2 0x256a034c1390912 0x1ce04c80ab112a 0x13c1ee81a700d1)))))) (q (q (q (q (q (w 0x1cc06140698062 0x1c34040811d07ee 0x1f2427a84291162 0x1bb405388bb0a4e) (w 0xf2401880690f76 0xc60088513009e 0x13e1b788f30f69 0x1942ac81791141)) (q (w 0x1ce429e8837023e 0xd43c885b10f26 0x22dc199862314aa 0x22cc0128225062a) (w 0x33c3638081023a 0x1c1c3cc89831352 0x12dc25884af0282 0x145c4f7851b022a))) (q (q (w 0x1a609c810f0062 0x1ed41b7823305e9 0x25f2039c67700ca 0xbc02780b508e2) (w 0xd42d7831f0b8e 0xd628b89310a36 0x20e18f815d0c45 0x24c403980350e71)) (q (w 0x146c09c814100d2 0xd6018851713de 0x1c1a034c2d30201 0x13d408a808b821e) (w 0x25c036851c812f 0x2d41ac897c80db 0x2c9c2e3802f1516 0x186c04bc319063e)))) (q (q (q (w 0x4e428c84e90f5a 0x24404e409983ba 0x20408e80c30226 0x26428e84291162) (w 0xc401a80b900da 0x43c3d8870c806b 0xc5430d819a80db 0x45403687888133)) (q (w 0x1a44684035806a 0x2643d640a38a2e 0x28cc28c87d7061a 0xc408a878b0146) (w 0x23e201ac0350f76 0x1e4c157853d023e 0x1c9c15a85a91596 0xd5c1ac889d1426))) (q (q (w 0x11e453085d50b9a 0x1e2437388e31122 0x45427484f10272 0x32401885170a32) (w 0x28ca04cc0350912 0x26408a878900de 0x43c36e4099806a 0x264171851700d2)) (q (w 0x25a034c031006a 0x13c428c82bd002a 0x25e05c861b09d2 0x1f143768175005d) (w 0xc7c18c861b012e 0xd404c85190f5a 0x10dc37640978062 0x25c4f7803f0a3a))))) (q (q (q (q (w 0x26403482bd002a 0x5c44684069806a 0xc401a80690dde 0x11cc03284768063) (w 0xe1c0358877078e 0x266c1d983b907ba 0x1554021835706fa 0x12c425040358aae)) (q (w 0x17e44ff82e109d2 0xd8407286af10ee 0x159c0f483b906b2 0x165c01a853714a6) (w 0x70457182c7164e 0x14fc09c81a90b52 0x3240188079086e 0xdc01881470912))) (q (q (w 0x10e10f86da806b 0x1e4c3c8889d0e79 0x1ae066867280d3 0xc401a811500d1) (w 0x1a64a582c6806b 0x1e613c818d0399 0x16bc31488370caa 0x12bc25884b700d2)) (q (w 0x13d4067851d0592 0xc34045843705ae 0x122406480310272 0x1a608a80350abe) (w 0xb5c21b80590085 0x1a431387990022 0x10e01b80310a26 0x1942e5818f0e71)))) (q (q (q (w 0x64c05e83130396 0x10dc08a8791113a 0x10c09c84890192 0x56201bc0370062) (w 0x173422c805f05de 0x1a7c44881dd0236 0x10e21b84b901be 0x157c02181150dcd)) (q (w 0x12240648035006e 0xd601882d70272 0x29c3c4810d0141 0x72a01ac037006a) (w 0x60c02740378326 0x55439c40438686 0x10dc45280730d62 0x11c418c8059896e))) (q (q (w 0xb5c0a08043102e 0x166c0c78a8a80cb 0xc4c39588170b96 0x4e40d3806506be) (w 0x12c401a803105ae 0x6fc0d64065896e 0x2a2c39c818d0c6a 0x17a034c4b70962)) (q (w 0x205c30d87270356 0x147427481dd006e 0x122401bc2d7086e 0xd401880650272) (w 0xc4a02fc03500da 0x1a402c818f0b96 0x36423888170632 0x4e425c86f90086))))))))) (q (q (q (q (q (q (q (w 0xc401a89c105ae 0x4e4244803700be 0x170a01bc031006a 0x186c50980dd07be) (w 0x2b2c23c87ad09e2 0xd0c34f82a5007e 0x1f1437680a70746 0x4e401a805f006e)) (q (w 0xab201ac03105ae 0x51201bc2ab11ee 0x10e18f82570936 0x8a202cc67d03bd) (w 0x44194405f8022 0x1a6008864a80cb 0x2252036c0110611 0x4448a40738022))) (q (q (w 0x25e00883528117 0x85204cc01107ad 0x4456c40a38022 0x4600880fe814f) (w 0x37c41b835908f1 0x13a427882ef05e2 0x2be07b81808157 0xcf205ac42902ed)) (q (w 0x44407d806d00ca 0x742032c62700d2 0xcac088891300fe 0x49c29e81db024a) (w 0x8e2034c5f10266 0x1dc0f3406d8b36 0x19ca03bc09f00fa 0x1b7c166407f82f2)))) (q (q (q (w 0xf60b08169007a 0x17c518826f02d9 0x474012809505d2 0x28c19d40258102) (w 0x12cc179405f812a 0x10f419b80f90b8e 0x3a4091409584f6 0x21c2051c121013f)) (q (w 0x151c156407b80f6 0x9d42c940b98552 0x29443d40bd8d5e 0x1e62052c28f0556) (w 0x6ba060c71d141e 0xd6c50940c3870a 0x30c0a7814b1466 0xa3c0ae80428187))) (q (q (w 0x30c565404385a6 0x214a00ac2bd002a 0x5406a40c3845e 0xb4c14782ad033a) (w 0x8e32f864d0046 0x32637e80030de1 0xac205ec0bd106d 0x1f8a066c245046a)) (q (w 0x30c066409b8136 0x1ae03587708187 0x1f2a061c5a90185 0x15a066c7cd0062) (w 0x1e2a02bc5870b16 0x8cc1b740d5806a 0x13d405640e58f6a 0x39e04d87d8815b))))) (q (q (q (q (w 0x1eea074c0330f99 0x1f7a07bc7bd000e 0xc01940f181e2 0x3e611580e7000e) (w 0x1ae2d480c300d5 0x204c00c81310039 0x7626881b1148e 0x1c60f981bf00e1)) (q (w 0x44c03a8871002d 0x2c3cc40758212 0x34608780d08187 0x1c7203dc07b0311) (w 0x2c08780fb8f62 0x34407381150186 0x2fc27540ff81ce 0x6a080c0510e0e))) (q (q (w 0x2fc090809f0252 0x58c0008087024e 0x2fc09a401b8202 0x6d407f80030e3a) (w 0x3a407f801b05a6 0x200dc0ff000e 0x6c0b48013026a 0x3fc00380e901fe)) (q (w 0x6e07f848902de 0x44c0a483750139 0x14a07fc127073e 0x179c00c80970096) (w 0x12ac422829b0bba 0x663f180c905ca 0x12e040811d00a9 0x20408e81a30275)))) (q (q (q (w 0x144c03280c880a7 0xaf400d80c10912 0x3b202ac55f0006 0x12c463818b063e) (w 0xb4c1478a110272 0x157c00d84ed13de 0x2c2c0cc81c48097 0x20c3fa80ed0822)) (q (w 0x65c36d804b023e 0xb4c1478a110272 0x6c276893113de 0x42c051404b8abe) (w 0x12c3e4808700cb 0xc15e80c100aa 0x12c06587988097 0x157c00d800309da))) (q (q (w 0x2b3c01286d08097 0x57c433816309ea 0x136c186803d02c2 0x6c28987bd0fc6) (w 0x1d4079804b0abe 0x4dc52b86dc807b 0x3243768113021e 0xf62af801b007a)) (q (w 0xf407f81270031 0x16c36840198096 0x62c0cc8053165a 0xc643ed801510f6) (w 0x219c4a487ad02d2 0x10dc02187df05a6 0x157c00d801914b2 0x5602587bd0096)))))) (q (q (q (q (q (w 0x28200fc01f0901 0x4dc0a0801f1186 0x44c087809f003f 0x157c00d801508c2) (w 0x1c4200ac0190282 0x3fc04380650f62 0x57a00ac04b002a 0xc343688161004a)) (q (w 0x3240b980f309b6 0x1c444fb8a591496 0x1e343de87e3021a 0x542af801b0a26) (w 0x296437340198096 0x1e643c48707156e 0x6c00c810f022a 0x1e3200cc0150abe))) (q (q (w 0x4c07f80870022 0x5602580150032 0x6608280ef10cd 0xfc15284b90155) (w 0xf2a012c2d30272 0x7c43d683210032 0x10dc0218025007b 0x3dc0788027019a)) (q (w 0x157c00d8513027a 0x13b40204025802a 0x157c00d812705a6 0xf2c00c8027804a) (w 0x2140444041802a 0x12e415689b30316 0x49c14782d301be 0x1f2c012855f0036)))) (q (q (q (w 0x102012c015004e 0x6c01281f102f6 0x9616980150abe 0x49c1cf87310241) (w 0x940188165010e 0x9600a855f0036 0x2008c0690021 0x543c58001821a)) (q (w 0x42013c007004a 0x9c0318011810e 0x1bc2013c025002a 0x1c443de807b14b2) (w 0x9c3c6810d0022 0x46012855f0036 0x21c403788e308f1 0x21243c5814906ae))) (q (q (w 0x21c0938115073e 0x94008803102ca 0x462af801b002a 0x3e26d800f0311) (w 0xc06080bf0571 0x2fc0f0401580a2 0x6e14782d3002a 0x5400d80510f19)) (q (w 0x1c01c80e8802b 0x6e00a801102de 0xa940ff8b270045 0x1bc42d4843701be) (w 0x1f7c3e583cb0032 0x1f74147814301ce 0x6c3de82d30022 0x1f2c3de814d002a))))) (q (q (q (q (w 0x39c00887dd0fbe 0xf200cc0150036 0x162011c0150036 0x18ac07284f10ba2) (w 0x7fc01180df007e 0x1f7c3e581390b52 0x6c07380110fba 0x5600c83ad002a)) (q (w 0x6600a810d01c5 0x1340e486591319 0x2c94056802f0bee 0x16a453e88e70206) (w 0x6438889f7019e 0x443ee87df0272 0x5600a801b01ce 0x5408780750db9))) (q (q (w 0x6e0d080148033 0x197c513802b0c5d 0x394177819508f2 0x1c3c15284b901be) (w 0x1ec438c80190036 0xb4c14781390286 0x1c5a00cc015021e 0xa3c0878019033e)) (q (w 0x46008801505a6 0x1c7455b801f0db9 0x44c087809f0f62 0x54008803108c2) (w 0x6603a80148023 0x34200dc8cf0029 0x543d8801b0016 0x45c05840118022)))) (q (q (q (w 0x13d445d878b08c2 0x43c373870702e2 0x6600a80110032 0x120427a84af0a41) (w 0x2adc04f81370e0e 0xc42308113021e 0x1e6400a80110032 0x30c3c740198022)) (q (w 0x4600a80110032 0x4600881150029 0x2c041de841b0945 0x561cf89d706ea) (w 0x1c4a00cc07d0139 0x443f3878f011e 0x1cf435f87908037 0x6ac008401f8022))) (q (q (w 0x2a6c59488788047 0xa0c03580e101b2 0x2b400882d70272 0x2c94081804d0b52) (w 0x9627a88e70bee 0x27c00980d7003d 0x13d406780250f16 0x7e01187950e0e)) (q (w 0x7c38b817b0f25 0x4416b801b0226 0x4416b817a8037 0x1fc05a8028803f) (w 0xb440b83190ce6 0x7c38a870f01ea 0xb5c01d80570686 0x5c00a80d10022))))))) (q (q (q (q (q (q (w 0x7e08980190212 0x253431b84051389 0x12bc140832306ae 0x22cc024813f008a) (w 0x1b1c0c9800d0122 0x3bc01d8a7d0f22 0xa0c3cc86e71306 0x1e3c3c584f5019e)) (q (w 0x4409c801f0e0e 0x640848017002a 0x3ea006c01b0226 0x30c006800b8016) (w 0x360878115001a 0x2ec36e401581aa 0x1c7438a8ab70326 0xc840df80af034e))) (q (q (w 0x4243d68949002e 0x44c008800d0272 0x2c0684019821e 0x6608780190017) (w 0x3401a87b111a1 0xb6c03f400d8032 0x4416b834301ea 0x43c006800a8033)) (q (w 0x12bc06d87068017 0x1b9c04f8481021e 0x542308ab70226 0x2c06187990f1e) (w 0xc38e400b822a 0x1bea001c00b0e22 0x140c8836f0172 0x26ec27689311322)))) (q (q (q (w 0x2c07882d70272 0x160088343051e 0x29c02e80090de1 0x4416b81390026) (w 0x219a004c28f0016 0x17405986d101fa 0x1ef421b80c90032 0x11a400287e30012)) (q (w 0x3c43d880030686 0x3600882d70016 0x25f403381eb01d9 0x2c9c4e280bd07d2) (w 0x13a430d8ae3058e 0x1eb41cd831909e2 0x243de8437001a 0x4e41a180050fc6))) (q (q (w 0x2c07884690022 0x2c07187b10006 0xdec04c8ad08013 0x3d405287f5018a) (w 0x42c0be80eb05da 0x1f241ab88ab0db6 0x3cc00e822109a2 0x26ec234800b0192)) (q (w 0x36008828f05ae 0x24c0c6841112e5 0xc006825f0176 0x31c07881390f62) (w 0x2c07389bb01f2 0x2400882d7051e 0x5aa004c00b01c6 0x1c40f6400d8016))))) (q (q (q (q (w 0x19cc03f822f087a 0x18c00882d711e6 0x7d200ac00b0012 0x5c4cd812d131a) (w 0xc04332804706ae 0x62c0c688090ab2 0x14f42bc801510f6 0x13c10780d301b2)) (q (w 0x31c09c89310d7e 0xd0c3e589c10fbe 0xf2c00882d700c6 0x7c418687bd001a) (w 0x5e004800b027a 0x31c02780d90029 0xd0c3e589c10fbe 0x44005800900c6))) (q (q (w 0x2c00480630306 0x26341d488bc8033 0x198c3328a8b0c8e 0x205c0c683190c36) (w 0x13c4274801910f6 0x1f7c0638139002e 0xb5c03183430f96 0x4f402e800d0022)) (q (w 0x170a006c0090016 0x37419883df0c36 0x13c417884790f5a 0xa9406f88910972) (w 0x4416b8139007e 0x1f2c3ef80c700c6 0x18a00bc00b0012 0x6600580090f5a)))) (q (q (q (w 0x21ec0c6812f1291 0xc6401b807f01b2 0x4e400684370032 0x27043ef80c7051e) (w 0xb5c03183430f96 0x5c004800b0022 0x1fc21b8014801b 0x1cd406c88170632)) (q (w 0x31c00b800d01ea 0xd0c3e589c10fbe 0xb5c005800900c6 0x1c002400d8022) (w 0x2403180c7001a 0x2418180058016 0x1c019400d8016 0x160048005001a))) (q (q (w 0x187432a85bd0399 0x1b2c2e7865f11ce 0x1415e83fb0d3e 0x26008819305ae) (w 0x9ec046815100d9 0x41c3688337012a 0x124191800901a6 0x1409c80cf09ea)) (q (w 0x2c00881930fbe 0xe08680028013 0x2dc02f40098012 0x1b44186800f02c2) (w 0x1400987bd0166 0x136c079801105ae 0x7f2006c00b0fc6 0x3cc26d800d061a)))))) (q (q (q (q (w 0xa006c00b0fc6 0x2c00987bd14b2 0x240024003800a 0x34378800300ba) (w 0x1f2c00580c70fc6 0xe005809b0016 0x26a4004c10d0795 0xc2348005018e)) (q (w 0x1814459400d8016 0x2a4083400f86ee 0x7c4002800d0112 0x36005800308d2) (w 0x3425c80db0011 0xc2348005018e 0xc23483030016 0x1dc00040038016))) (q (q (w 0x612006c003000a 0x1cc045853d001e 0x83c2bc8a5b03ae 0x1f5c07484ed00c2) (w 0x340028003000e 0x82c03c400f8016 0x9a41d880bd0cb2 0x36c25d84b302e2)) (q (w 0x2134044800f03e2 0x1f4c15e81390722 0xb5c07484ed00c2 0x3400180070022) (w 0x2429f80050016 0x26005800d000a 0x600180010009 0x75c4468073129d)))) (q (q (w 0x18410785690372 0x4416b80e909da 0x400487cf000a 0x3400180070fae) (w 0x124387400b8016 0x64c0058315065a 0x13b400080090f9e 0x44002813901d2)) (w 0x840068003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h44 h52 h56 h58 h59 h60 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1036 u92 92),(R u101 Z1941 101),Z3188⟩,⟨(R u76 Z184 76),Z1214,(R (R Z2166 u108 108) u122 122),Z3635⟩,⟨Z505,Z1536,Z2409,Z3962⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,(R (R Z2698 u120 120) u124 124),Z4045⟩⟩,⟨⟨Z35,(R u85 Z1066 85),(R u101 Z1995 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R u121 Z1274 121),(R Z2299 u173 173),Z3746⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u63 Z1572 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3982⟩,⟨Z920,Z1800,Z2796,Z4082⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),Z2042,Z3449⟩,⟨(R Z404 u80 80),(R (R (R Z1364 u11 11) u59 59) u155 155),(R Z2354 u62 62),Z3899⟩,⟨Z671,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2548,Z4001⟩,⟨Z945,(R Z1869 u108 108),(R u56 Z2875 56),Z4106⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),(R u121 Z2093 121),Z3522⟩,⟨Z479,(R u21 Z1461 21),Z2379,Z3942⟩,⟨(R Z723 u80 80),Z1727,Z2610,Z4025⟩,⟨Z988,(R u37 Z1907 37),(R u121 Z2939 121),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z1041 u92 92),(R u37 Z1960 37),Z3204⟩,⟨Z190,(R u96 Z1225 96),Z2170,Z3644⟩,⟨(R u76 (R u75 Z542 75) 76),(R u96 Z1540 96),Z2417,Z3967⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,(R u37 (R u21 Z2716 21) 37),Z4053⟩⟩,⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),Z2011,Z3317⟩,⟨Z333,(R (R Z1310 u58 58) u154 154),(R u101 Z2320 101),Z3769⟩,⟨Z622,(R u96 Z1582 96),Z2463,Z3986⟩,⟨Z924,Z1813,(R u63 (R u56 Z2811 56) 63),Z4086⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),Z2050,Z3488⟩,⟨(R (R Z429 u11 11) u137 137),(R u75 Z1384 75),Z2361,Z3904⟩,⟨Z684,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4006⟩,⟨Z957,(R u101 Z1889 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4112 u62 62)⟩⟩,⟨⟨Z154,(R u85 Z1166 85),Z2117,Z3546⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),(R u63 Z2385 63),Z3947⟩,⟨(R u75 Z762 75),Z1734,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4029⟩,⟨Z995,(R u37 Z1911 37),(R u121 Z2943 121),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1052 21),(R u37 Z1971 37),(R Z3209 u122 122)⟩,⟨Z284,(R u57 Z1242 57),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3661⟩,⟨(R u76 (R u75 Z546 75) 76),Z1545,(R Z2434 u127 127),Z3971⟩,⟨Z897,Z1785,(R u101 (R u85 Z2742 85) 101),Z4057⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1080 21),Z2022,Z3322⟩,⟨(R Z352 u69 69),(R (R Z1314 u58 58) u154 154),Z2330,Z3817⟩,⟨Z648,(R Z1605 u127 127),(R Z2485 u80 80),Z3993⟩,⟨Z930,Z1822,(R u63 (R u56 Z2815 56) 63),Z4090⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u21 Z1131 21),(R Z2060 u120 120),Z3496⟩,⟨(R u75 (R u65 Z443 65) 75),Z1396,Z2368,Z3908⟩,⟨Z690,(R u101 (R u65 Z1698 65) 101),Z2583,(R Z4014 u62 62)⟩,⟨Z969,(R u101 Z1894 101),(R u57 Z2926 57),Z4117⟩⟩,⟨⟨(R Z163 u12 12),Z1182,Z2135,Z3601⟩,⟨(R u76 Z497 76),Z1517,(R u63 Z2390 63),Z3951⟩,⟨Z781,Z1750,Z2643,Z4037⟩,⟨(R (R Z1014 u52 52) u148 148),(R u101 Z1932 101),(R u121 Z3040 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R u101 Z1985 101),(R u63 Z3227 63)⟩,⟨Z289,Z1256,(R u37 Z2278 37),Z3668⟩,⟨(R u75 Z557 75),(R u63 Z1566 63),Z2444,Z3975⟩,⟨Z901,Z1796,(R u56 Z2765 56),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1102 u150 150),Z2029,Z3351⟩,⟨(R Z400 u80 80),(R Z1339 u122 122),Z2342,Z3868⟩,⟨(R Z665 u69 69),(R u96 Z1647 96),(R u57 Z2490 57),Z3997⟩,⟨Z936,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2856 u120 120) u127 127),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),(R u57 Z2070 57),Z3506⟩,⟨Z469,(R u21 Z1449 21),Z2373,Z3913⟩,⟨Z715,Z1723,(R Z2591 u122 122),Z4021⟩,⟨Z981,(R u101 Z1901 101),(R u121 Z2935 121),Z4124⟩⟩,⟨⟨(R u76 Z178 76),(R u56 Z1195 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3606⟩,⟨(R u76 Z501 76),(R u96 Z1527 96),(R u63 Z2398 63),Z3955⟩,⟨Z830,Z1755,Z2676,Z4041⟩,⟨Z1022,(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63),(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1037 u92 92),Z1957,Z3193⟩,⟨(R u76 Z185 76),(R u96 Z1216 96),(R (R Z2167 u108 108) u122 122),Z3637⟩,⟨Z510,(R u96 Z1537 96),Z2412,Z3963⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R (R Z2699 u120 120) u124 124),(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R u101 Z1996 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z300,(R u121 Z1277 121),(R u101 Z2304 101),Z3749⟩,⟨Z618,(R u63 Z1573 63),(R (R Z2459 u64 64) u176 176),Z3983⟩,⟨Z921,Z1801,Z2797,Z4083⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),Z2044,Z3469⟩,⟨(R Z405 u80 80),(R (R (R Z1365 u11 11) u59 59) u155 155),Z2356,Z3900⟩,⟨Z672,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2560,Z4002⟩,⟨Z946,(R Z1870 u108 108),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4107⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R u121 Z2096 121),Z3524⟩,⟨(R Z480 u12 12),(R u21 Z1462 21),Z2380,Z3943⟩,⟨Z724,Z1728,Z2613,Z4026⟩,⟨Z989,(R u37 Z1908 37),(R u121 Z2940 121),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1044 21),(R u37 Z1961 37),(R Z3205 u122 122)⟩,⟨Z247,(R Z1231 u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3645⟩,⟨(R u76 (R u75 Z543 75) 76),(R u96 Z1541 96),Z2421,Z3968⟩,⟨Z883,Z1774,(R u37 (R u21 Z2719 21) 37),Z4054⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2016,Z3318⟩,⟨Z334,(R (R Z1311 u58 58) u154 154),(R u101 Z2322 101),Z3773⟩,⟨(R Z644 u5 5),(R u96 Z1584 96),(R Z2482 u108 108),Z3990⟩,⟨Z925,Z1817,(R u56 Z2812 56),Z4087⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),Z2052,Z3489⟩,⟨(R u75 (R u65 Z434 65) 75),(R u75 Z1386 75),Z2365,Z3905⟩,⟨Z685,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4007⟩,⟨Z959,(R u101 Z1890 101),(R u57 Z2923 57),Z4114⟩⟩,⟨⟨Z157,(R u85 Z1167 85),Z2122,Z3551⟩,⟨Z492,(R u85 Z1488 85),Z2387,Z3948⟩,⟨(R u75 Z768 75),Z1735,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4032 u62 62)⟩,⟨Z1001,(R u37 Z1913 37),(R u121 Z2944 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1053 21),(R u37 Z1972 37),(R Z3210 u122 122)⟩,⟨Z285,(R u57 Z1245 57),(R u75 Z2214 75),Z3663⟩,⟨(R u76 (R u75 Z547 75) 76),Z1546,Z2435,Z3972⟩,⟨Z898,Z1787,(R u101 (R u85 Z2745 85) 101),Z4058⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R u56 Z2023 56),Z3325⟩,⟨Z353,(R (R Z1336 u92 92) u122 122),Z2333,Z3823⟩,⟨Z651,(R u96 Z1634 96),(R (R Z2486 u80 80) u108 108),Z3994⟩,⟨Z931,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R Z2061 u120 120),Z3500⟩,⟨Z459,(R u60 Z1398 60),Z2369,Z3909⟩,⟨(R Z693 u142 142),(R u101 (R u65 Z1703 65) 101),Z2586,Z4017⟩,⟨Z971,(R u101 Z1895 101),(R u57 Z2927 57),Z4118⟩⟩,⟨⟨(R u76 Z172 76),Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3602⟩,⟨(R u76 Z498 76),(R (R Z1523 u32 32) u62 62),Z2391,Z3952⟩,⟨Z786,Z1752,Z2644,Z4038⟩,⟨(R (R Z1015 u52 52) u148 148),(R u101 Z1933 101),(R u121 Z3041 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1061 85),(R u101 Z1986 101),(R u63 Z3231 63)⟩,⟨Z290,(R u121 Z1265 121),(R u37 Z2281 37),Z3670⟩,⟨(R u75 Z558 75),(R u63 Z1569 63),Z2450,Z3976⟩,⟨Z903,Z1797,(R u56 Z2766 56),Z4079⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1103 85),(R u56 Z2030 56),Z3352⟩,⟨(R Z401 u80 80),(R (R Z1340 u92 92) u122 122),Z2344,Z3896⟩,⟨(R Z666 u69 69),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2511,Z3998⟩,⟨Z941,(R Z1865 u108 108),(R u56 Z2862 56),Z4103⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1143 21),(R u57 Z2074 57),Z3517⟩,⟨Z476,(R u21 Z1452 21),Z2374,(R Z3916 u62 62)⟩,⟨(R Z718 u80 80),Z1724,(R Z2592 u122 122),Z4022⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4125⟩⟩,⟨⟨(R u76 Z181 76),(R u56 Z1201 56),Z2150,Z3610⟩,⟨Z502,(R u96 Z1529 96),(R u63 Z2399 63),Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,Z2677,Z4042⟩,⟨Z1027,(R u101 Z1937 101),(R u121 Z3137 121),(R Z4158 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1039 u92 92),Z1958,Z3198⟩,⟨Z186,(R u96 Z1219 96),(R Z2168 u122 122),Z3639⟩,⟨(R u76 (R u75 Z539 75) 76),(R u96 Z1538 96),Z2413,Z3964⟩,⟨(R u85 (R u65 Z868 65) 85),Z1770,Z2700,Z4051⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1069 85),(R u101 Z1997 101),(R u96 Z3306 96)⟩,⟨Z331,Z1288,(R u101 Z2311 101),Z3756⟩,⟨Z619,(R Z1574 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3984⟩,⟨Z922,Z1808,(R Z2802 u120 120),Z4084⟩⟩,⟨⟨Z87,(R u85 Z1109 85),Z2046,Z3471⟩,⟨Z406,(R (R (R Z1366 u11 11) u59 59) u155 155),Z2358,Z3901⟩,⟨Z681,Z1659,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4003⟩,⟨Z954,(R u37 Z1873 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4108⟩⟩,⟨⟨Z148,(R u85 Z1158 85),(R u121 Z2100 121),Z3525⟩,⟨(R Z481 u12 12),(R Z1470 u157 157),Z2382,Z3944⟩,⟨Z734,Z1729,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4027⟩,⟨Z990,(R u37 Z1909 37),(R u121 Z2941 121),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1045 21),(R u37 Z1969 37),(R Z3206 u122 122)⟩,⟨Z261,Z1235,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3649⟩,⟨(R u76 (R u75 Z544 75) 76),(R u96 Z1542 96),Z2426,Z3969⟩,⟨Z894,Z1775,(R u37 (R u21 Z2720 21) 37),Z4055⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),(R u56 Z2017 56),Z3319⟩,⟨Z335,(R (R Z1312 u58 58) u154 154),Z2325,Z3774⟩,⟨Z645,(R u96 Z1585 96),(R (R Z2483 u80 80) u108 108),Z3991⟩,⟨Z927,Z1818,(R u56 Z2813 56),Z4088⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2055,Z3491⟩,⟨(R u65 Z437 65),(R u75 Z1387 75),Z2366,Z3906⟩,⟨Z686,(R u37 (R u1 Z1678 1) 37),Z2574,Z4008⟩,⟨Z962,(R u101 Z1891 101),(R u57 Z2924 57),Z4115⟩⟩,⟨⟨Z160,(R u85 Z1168 85),Z2124,Z3560⟩,⟨Z495,Z1500,(R u63 Z2388 63),Z3949⟩,⟨(R u75 Z769 75),Z1737,Z2641,Z4034⟩,⟨(R (R Z1011 u52 52) u148 148),(R u37 Z1914 37),(R (R u121 Z2945 121) u122 122),(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1057 21),(R u37 Z1974 37),(R u63 Z3225 63)⟩,⟨Z287,(R u57 Z1248 57),(R Z2217 u108 108),Z3665⟩,⟨(R u76 (R u75 Z548 75) 76),Z1553,Z2437,Z3973⟩,⟨Z899,Z1788,(R u101 (R u85 Z2746 85) 101),Z4059⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1083 21),(R u56 Z2025 56),Z3327⟩,⟨Z370,(R (R Z1337 u92 92) u122 122),Z2336,Z3854⟩,⟨Z654,(R u96 Z1636 96),(R (R Z2487 u80 80) u108 108),Z3995⟩,⟨Z932,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),Z2064,Z3501⟩,⟨Z465,(R u60 Z1403 60),Z2371,Z3910⟩,⟨(R Z694 u142 142),(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z4018⟩,⟨Z972,(R u101 Z1896 101),(R u57 Z2928 57),Z4119⟩⟩,⟨⟨(R u76 Z175 76),(R u56 Z1189 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3603⟩,⟨(R u76 Z499 76),(R (R Z1524 u32 32) u62 62),(R u63 Z2392 63),Z3953⟩,⟨Z792,Z1753,Z2645,Z4039⟩,⟨Z1016,(R u101 Z1934 101),Z3105,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1062 85),(R u101 Z1987 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z294 u69 69),(R u121 Z1268 121),(R u37 Z2287 37),Z3690⟩,⟨(R u75 Z564 75),Z1570,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3979 u62 62)⟩,⟨Z906,Z1798,(R u56 Z2769 56),Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1105 85),(R u56 Z2031 56),Z3412⟩,⟨Z402,Z1341,Z2347,Z3897⟩,⟨(R Z669 u69 69),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u121 Z2516 121),Z3999⟩,⟨Z943,(R Z1866 u108 108),(R u56 Z2863 56),Z4104⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u21 Z1144 21),(R u57 Z2076 57),Z3519⟩,⟨Z477,(R u21 Z1455 21),Z2375,Z3940⟩,⟨(R Z719 u80 80),Z1725,(R Z2593 u122 122),Z4023⟩,⟨Z983,Z1905,(R u121 Z2937 121),Z4126⟩⟩,⟨⟨(R u76 Z182 76),(R Z1203 u32 32),Z2161,Z3613⟩,⟨Z503,(R u96 Z1530 96),(R u63 Z2401 63),(R Z3959 u62 62)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1760,Z2683,Z4043⟩,⟨Z1028,(R u101 Z1938 101),(R u121 Z3138 121),(R Z4159 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1040 u92 92),(R u37 Z1959 37),Z3200⟩,⟨(R u76 Z187 76),(R u96 Z1222 96),(R (R Z2169 u108 108) u122 122),Z3641⟩,⟨(R u76 (R u75 Z541 75) 76),(R u96 Z1539 96),Z2415,Z3965⟩,⟨(R u85 (R u65 Z873 65) 85),Z1771,(R u37 (R u21 Z2710 21) 37),Z4052⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1073 85),(R u101 Z1999 101),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z332,Z1305,(R u101 Z2317 101),Z3767⟩,⟨Z621,(R u96 Z1580 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3985⟩,⟨Z923,Z1811,Z2806,Z4085⟩⟩,⟨⟨Z88,(R u85 Z1110 85),Z2048,Z3473⟩,⟨(R u1 Z414 1),(R (R (R Z1367 u11 11) u59 59) u155 155),Z2359,Z3902⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4004⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4109⟩⟩,⟨⟨Z151,(R u85 Z1159 85),(R u121 Z2102 121),Z3545⟩,⟨(R u76 Z488 76),(R u85 Z1481 85),Z2383,Z3945⟩,⟨(R (R Z749 u11 11) u143 143),Z1732,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4028⟩,⟨Z992,(R u37 Z1910 37),(R u121 Z2942 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1046 21),(R u37 Z1970 37),(R Z3207 u122 122)⟩,⟨Z262,(R u57 Z1239 57),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3651⟩,⟨(R u76 (R u75 Z545 75) 76),Z1544,(R Z2432 u127 127),Z3970⟩,⟨Z896,Z1782,(R u101 (R u85 Z2736 85) 101),Z4056⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1078 21),(R u56 Z2019 56),Z3321⟩,⟨Z336,(R (R Z1313 u58 58) u154 154),Z2329,Z3816⟩,⟨Z647,(R u96 Z1587 96),(R (R Z2484 u80 80) u108 108),Z3992⟩,⟨Z929,Z1819,(R u63 (R u56 Z2814 56) 63),Z4089⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R Z2058 u120 120),Z3495⟩,⟨(R u65 Z440 65),(R Z1389 u92 92),Z2367,Z3907⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),Z2580,(R Z4013 u62 62)⟩,⟨Z968,(R u101 Z1892 101),(R u57 Z2925 57),Z4116⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1169 85),Z2126,Z3598⟩,⟨(R u76 Z496 76),Z1506,Z2389,Z3950⟩,⟨Z779,Z1749,Z2642,Z4036⟩,⟨(R (R Z1013 u52 52) u148 148),(R Z1931 u166 166),(R u121 Z3039 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),(R u63 Z3226 63)⟩,⟨Z288,(R u57 Z1251 57),Z2276,Z3666⟩,⟨(R u75 Z554 75),Z1565,Z2439,Z3974⟩,⟨Z900,Z1791,Z2753,Z4060⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1085 21),(R u56 Z2028 56),Z3328⟩,⟨Z391,(R (R Z1338 u92 92) u122 122),Z2340,Z3866⟩,⟨Z660,(R u96 Z1641 96),Z2488,Z3996⟩,⟨Z934,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2853 u120 120) u127 127),(R Z4099 u62 62)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R u21 Z1141 21),(R u57 Z2067 57),Z3505⟩,⟨Z466,(R u60 Z1409 60),Z2372,Z3911⟩,⟨(R Z697 u142 142),Z1712,(R Z2589 u122 122),Z4020⟩,⟨Z980,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4122 u62 62)⟩⟩,⟨⟨(R u76 Z176 76),Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3604⟩,⟨(R u76 Z500 76),(R (R Z1526 u32 32) u62 62),(R u63 Z2394 63),Z3954⟩,⟨(R (R Z798 u12 12) u32 32),Z1754,Z2646,Z4040⟩,⟨Z1018,(R u101 Z1935 101),(R u63 (R u57 Z3117 57) 63),Z4149⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1064 85),(R u101 Z1988 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R u37 Z2290 37),Z3742⟩,⟨(R u76 (R u75 Z593 75) 76),(R u63 Z1571 63),(R (R Z2457 u44 44) u176 176),Z3981⟩,⟨Z908,Z1799,(R Z2778 u62 62),Z4081⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),Z2033,Z3415⟩,⟨(R Z403 u80 80),(R (R Z1363 u59 59) u155 155),(R Z2353 u62 62),Z3898⟩,⟨(R Z670 u69 69),(R u96 (R Z1656 u80 80) 96),Z2541,Z4000⟩,⟨Z944,(R Z1868 u108 108),(R u56 Z2869 56),Z4105⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1154 u151 151),(R u57 Z2080 57),Z3521⟩,⟨Z478,(R u21 Z1458 21),Z2377,Z3941⟩,⟨(R Z720 u80 80),Z1726,Z2594,Z4024⟩,⟨Z985,(R u37 Z1906 37),(R u121 Z2938 121),Z4127⟩⟩,⟨⟨Z183,(R u96 Z1213 96),(R (R Z2164 u108 108) u122 122),Z3632⟩,⟨Z504,Z1533,(R u63 Z2402 63),Z3961⟩,⟨(R u21 (R u1 Z847 1) 21),Z1761,Z2689,Z4044⟩,⟨Z1031,(R u101 Z1940 101),(R Z3155 u127 127),Z1031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
