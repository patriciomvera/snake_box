import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (lf 12483674284) (lf 181425459019852) (lf 69826438291535)) (node (node (lf 92918464454789) (lf 126456722931776) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 123709085524113) (lf 16980599003)) (node (lf 12147957909) (lf 35738222026805) (lf 9150562459341049888920) (lf 3350935)) (node (lf 106113677861009) (lf 141300197744801) (lf 1013430876934635680) (lf 3195205))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 14027432077) (lf 62129856946257)) (node (node (lf 13758734477) (lf 131955623329876) (lf 13758734477) (lf 13758734477)) (lf 12550840499) (lf 14698602707) (lf 139104127525053)) (node (lf 819738705199775878) (lf 139100906021045) (lf 1810525) (lf 3244315)) (node (lf 99517413499013) (lf 112713432342661) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 14027448463) (lf 67076786634802)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 972894631594852500) (lf 1153061708850118846)) (node (lf 972865490711134344) (lf 35738356211759) (lf 16980353243) (lf 3211559)) (node (lf 10847144907794660253702) (lf 56630151012359) (lf 2040049) (lf 3342687))) (node (node (node (lf 22541666164741) (lf 138550545711156) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 62128917192721) (lf 17114783959)) (node (lf 46730922074131) (lf 4228358203) (lf 119311441764505) (lf 141303956250849)) (node (lf 990895282853150860) (lf 140200551866551) (lf 8523571287) (lf 3277107)) (node (lf 26940786647049) (lf 1646665) (lf 16980517101) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 14631420108) (lf 13503584176538181550126)) (node (node (lf 92919001391241) (lf 139650862661696) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607913) (lf 8855446076609906933904) (lf 1144052860663316666)) (node (lf 117110136316053) (lf 68723839311925) (lf 761947) (lf 3326217)) (node (lf 1351717) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3342661))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 15906611405) (lf 62129789829168)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 51132995625029) (lf 1139548160517701820)) (node (lf 18143619751945) (lf 139101174472885) (lf 53332555767885) (lf 3178785)) (node (lf 810742502202318980) (lf 14295867589) (lf 56631426072614) (lf 3162451))) (node (node (node (lf 13355835527) (lf 116559507521576) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 1071971074416623758) (lf 2023603)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 4161200178) (lf 5839151175) (lf 141304359002337)) (node (lf 14698111123) (lf 69823216672815) (lf 139103322218701) (lf 3326247)) (node (lf 100616656707719) (lf 12027736550504854511622) (lf 2039977) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 123709085573321) (lf 16577650871)) (node (lf 46732801155093) (lf 4228341811) (lf 136903762043081) (lf 9482770506747171700928)) (node (lf 53330676293657) (lf 1581121) (lf 1576329144852725838) (lf 3244349)) (node (lf 26391030824968) (lf 44535120437257) (lf 16980484301) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 4094009357) (lf 7315529805) (lf 132507191861423)) (node (node (lf 7379454317793297612932) (lf 126457259802696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466419) (lf 6107603027) (lf 68726792364093)) (node (lf 117110136283269) (lf 11658900736126696767540) (lf 745555) (lf 3178773)) (node (lf 29140078338053) (lf 1613893) (lf 1941701) (lf 3260743))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 663631) (lf 17248952559)) (node (node (lf 26940249612297) (lf 138552827412566) (lf 26940249612297) (lf 26940249612297)) (lf 32988906012708) (lf 50583239802900) (lf 8523833407)) (node (lf 17593863929864) (lf 12685058221) (lf 12839366271999406669900) (lf 3326241)) (node (lf 56628003282983) (lf 1630279) (lf 15503777959) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 139649252048936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 62128917192783) (lf 1859795)) (node (lf 10134659219) (lf 105015642742935) (lf 972895731106496662) (lf 141304358904033)) (node (lf 12684894363) (lf 11732696719620923932718) (lf 14832804045) (lf 3260715)) (node (lf 127005338427527) (lf 118210990497927) (lf 16711753897) (lf 3260781))) (node (node (node (lf 79791760533807327459983364) (lf 131953610063926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 2056315)) (node (lf 10182981059645083369476) (lf 12819341499) (lf 136904298930389) (lf 3162371)) (node (lf 1297089473536073752) (lf 35738221944865) (lf 6510223393) (lf 3162431)) (node (lf 792726454291169416) (lf 43985364631560) (lf 1135039063399170220) (lf 83572547584016)))) (node (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6241755149) (lf 140203773255855)) (node (node (lf 11611021453) (lf 139651399532616) (lf 11611021453) (lf 11611021453)) (lf 3959873587) (lf 12470404365078758055954) (lf 563017030879117372)) (node (lf 118207768879239) (lf 106115557187765) (lf 14832853147) (lf 3293461)) (node (lf 11611218085) (lf 46734412128261) (lf 129757540286628) (lf 3195211))) (node (node (node (lf 4764803079) (lf 1966192) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 909391) (lf 1007667)) (node (node (lf 2951695242168969052172) (lf 138553498501216) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 103366241173668) (lf 121510330785941) (lf 1153061709118619886)) (node (lf 720660063086346376) (lf 9298023808194401697964) (lf 139103322218715) (lf 3260709)) (node (lf 30239724199943) (lf 56630687899719) (lf 2040039) (lf 3244383))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622097) (lf 62128917192781) (lf 17114800375)) (node (lf 14161240211) (lf 1107986125593821334) (lf 1108003719927611542) (lf 141304224751809)) (node (lf 990879889287708812) (lf 140200686117051) (lf 8523620443) (lf 3211569)) (node (lf 1384489) (lf 127008023044231) (lf 68727060930605) (lf 3244399))) (node (node (node (lf 110510650499207) (lf 109964048269376) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 132506252353741) (lf 8523833435)) (node (lf 12147925139) (lf 12550824091) (lf 136903762026649) (lf 3252619)) (node (lf 15100813465) (lf 35738154827808) (lf 123709890961569) (lf 3309887)) (node (lf 163831125229612) (lf 7969930299079227113608) (lf 62129856897071) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 126453501706256) (lf 155653) (lf 155653)) (lf 1417261) (lf 1695949) (lf 69826438291503)) (node (node (lf 110510650499205) (lf 131954281152576) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 132506252353681) (lf 16980598971)) (node (lf 14295441557) (lf 68723839311931) (lf 9150593986187843141784) (lf 3178761)) (node (lf 123705863905425) (lf 141300197728433) (lf 1153045214430691488) (lf 3227973))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 14832738501) (lf 62129856946225)) (node (node (lf 918828891648401540) (lf 136353669906516) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 14430134419) (lf 1153060609606910172)) (node (lf 963853893275631750) (lf 16980091067) (lf 53332555817045) (lf 3277083)) (node (lf 12148121765) (lf 14295834821) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 16040714439) (lf 2056439)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 990909030104334484) (lf 1148555360443678910)) (node (lf 972865490711117960) (lf 69823350956087) (lf 123709890928845) (lf 3227943)) (node (lf 10847144912193109417990) (lf 56630687883271) (lf 1974473) (lf 3162467))) (node (node (node (lf 40133852209157) (lf 139650057355316) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 17114783927)) (node (lf 46732801122323) (lf 4094124083) (lf 123709622509769) (lf 141303956119745)) (node (lf 1318945) (lf 140200551833775) (lf 8523538511) (lf 3309875)) (node (lf 26391030841380) (lf 44535120453701) (lf 16175177901) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1679437) (lf 140203907735783)) (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 8855446076609772716176) (lf 2072701)) (node (lf 12147925125) (lf 68723839311917) (lf 6241869907) (lf 3178765)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 1859683) (lf 3162439))) (node (node (node (lf 13221601413) (lf 1490998) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 15906480269) (lf 508967238280806448)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 33538661834773) (lf 46734814781461) (lf 1153060608667254972)) (node (lf 2147688468) (lf 12953559213) (lf 68725987057749) (lf 3211553)) (node (lf 1368103) (lf 13758931077) (lf 60480052314150) (lf 3277139))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 1712209) (lf 2056419)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 3691397158) (lf 5839142982) (lf 141304359002305)) (node (lf 14698373275) (lf 11732417495893935570990) (lf 15101305037) (lf 3162411)) (node (lf 127005875314855) (lf 118211393167559) (lf 1646761) (lf 3342691))) (node (node (node (lf 40134926016521) (lf 117659958689846) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 132505178595529) (lf 2039929)) (node (lf 46732801122309) (lf 4228341787) (lf 119311441666201) (lf 9482770506746634698944)) (node (lf 53330676293649) (lf 35738356260913) (lf 1843297) (lf 3277117)) (node (lf 11879653543) (lf 43985364631620) (lf 16980484269) (lf 3277179)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 6241755205) (lf 140203773452495)) (node (node (lf 1207006484530044932) (lf 131954818023496) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 3691421747) (lf 5704933395) (lf 68727664902236)) (node (lf 100615582834835) (lf 11658900736126696767532) (lf 1007707) (lf 3195157)) (node (lf 1315075283132653572) (lf 46734412161093) (lf 1941669) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 1753174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 7449747535) (lf 9445818464107209818288)) (node (node (lf 44532435656713) (lf 139652339056726) (lf 44532435656713) (lf 44532435656713)) (lf 32988906012692) (lf 46734747664404) (lf 8523735103)) (node (lf 119307280507017) (lf 139100905971885) (lf 12839492374438441861196) (lf 3178789)) (node (lf 30239321546759) (lf 47834058006599) (lf 131407143297191) (lf 3293533))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 53331750395977) (lf 1859763)) (node (lf 14161191059) (lf 855784546461073558) (lf 1108004270019068054) (lf 141304358904001)) (node (lf 10403094669) (lf 11732696719620923899950) (lf 16980353237) (lf 3309867)) (node (lf 127005875298439) (lf 127008023109831) (lf 1117024664419893416) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491191824) (lf 123709085556937) (lf 8523849851)) (node (lf 10268876947) (lf 12685107355) (lf 123709622493337) (lf 3187075)) (node (lf 1297089473536073744) (lf 35738289143856) (lf 53332555735073) (lf 3211583)) (node (lf 385069) (lf 43985364615176) (lf 1957999) (lf 1179664)))) (node (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 14027432133) (lf 1080995317645164718)) (node (node (lf 13758505101) (lf 117661971955796) (lf 13758505101) (lf 13758505101)) (lf 3691405331) (lf 14430150867) (lf 68726725247036)) (node (lf 118209782161559) (lf 12953559227) (lf 14698569883) (lf 3326229)) (node (lf 99517145063557) (lf 1459208065542299652) (lf 1892455) (lf 3244363))) (node (node (node (lf 4765048839) (lf 2031736) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431820814) (lf 647183) (lf 811091)) (node (node (lf 2951695242168969052168) (lf 139653010145376) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 103366241173652) (lf 117112149942421) (lf 9445881521099734106302)) (node (lf 7969714099905612644488) (lf 1564735) (lf 15101305051) (lf 3309861)) (node (lf 56628540203047) (lf 47833655336967) (lf 1892553) (lf 3277151))) (node (node (node (lf 40133852209159) (lf 123157382692916) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446959) (lf 62128917192777) (lf 16712130775)) (node (lf 7748434236364146507923) (lf 1107989974220062870) (lf 123709622509781) (lf 141304224686305)) (node (lf 990895282853200020) (lf 106115691372719) (lf 6510272591) (lf 3244337)) (node (lf 26940786663461) (lf 1035941177416278150) (lf 62129722466349) (lf 3260783))) (node (node (node (lf 92919001325703) (lf 116561118134336) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607919) (lf 123709085556881) (lf 8523833403)) (node (lf 14295408787) (lf 16845856923) (lf 123709622395033) (lf 3260675)) (node (lf 12953329809) (lf 106115691421873) (lf 141302345474257) (lf 3326271)) (node (lf 1433773) (lf 647245) (lf 69826572574799) (lf 109960827043856))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 3288703013) (lf 1794253) (lf 13503521126143398363182)) (node (node (lf 92919001325701) (lf 136352327729216) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833297) (lf 8855446076609906966728) (lf 17114816731)) (node (lf 99516071190661) (lf 68723570860085) (lf 9150593986187708924056) (lf 3211529)) (node (lf 123708011454617) (lf 869299194305052832) (lf 1153045214430625952) (lf 3260741))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 15906480325) (lf 62129722499121)) (node (node (lf 1216014783430647814) (lf 138552693194836) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550856883) (lf 14698569875) (lf 1153060609606910140)) (node (lf 963870385950048390) (lf 106115557138605) (lf 68725987057755) (lf 3293467)) (node (lf 11611185285) (lf 117111478853765) (lf 60480052543558) (lf 3211601))) (node (node (node (lf 10134610055) (lf 105564391079976) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 13893165199) (lf 2023651)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307680295) (lf 990910679573102740) (lf 141304359002361)) (node (lf 155037179535378) (lf 69823350956079) (lf 139103322218709) (lf 3260711)) (node (lf 100617059377319) (lf 12027664488512367419398) (lf 1974441) (lf 3195235))) (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 16577781975)) (node (lf 29138736029701) (lf 4094124059) (lf 136904298930391) (lf 141303419248833)) (node (lf 35736342700049) (lf 864796144299327662) (lf 1576312652178309198) (lf 3178813)) (node (lf 22542538801160) (lf 40136939708425) (lf 139104396091565) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 1245208) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 5436448837) (lf 140203907735759)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 8855301943827497320616) (lf 1728595) (lf 68727732019261)) (node (lf 14295408773) (lf 68723570810925) (lf 8255152219) (lf 3211535)) (node (lf 24741763391493) (lf 1153027620231053472) (lf 23757373539) (lf 3211591))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 1695823) (lf 62129789599792)) (node (node (lf 113261375774854) (lf 131955757547606) (lf 113261375774854) (lf 113261375774854)) (lf 29140480991253) (lf 51132995510293) (lf 2089087)) (node (lf 1677885448) (lf 139101174472877) (lf 68725987057741) (lf 3244321)) (node (lf 30239724216359) (lf 14295801989) (lf 16040911047) (lf 3178845))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 53331750412361) (lf 2056403)) (node (node (lf 5570207763) (lf 139654620758136) (lf 5570207763) (lf 5570207763)) (lf 4161200166) (lf 119311441649815) (lf 141304358969569)) (node (lf 119859250946194) (lf 96114251527134608856891438) (lf 16980386013) (lf 3195179)) (node (lf 100617059360903) (lf 113812943986823) (lf 16712081609) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 114912858284177) (lf 17249018073)) (node (lf 10182836929063844724740) (lf 8254906427) (lf 136903762043033) (lf 9482770504547611443392)) (node (lf 1297071879269580816) (lf 35738356260897) (lf 6510321745) (lf 3309885)) (node (lf 11342766217) (lf 360328107062231048) (lf 15906480301) (lf 3309947)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 3984766962290204639244) (lf 7315497029) (lf 140203773452463)) (node (node (lf 9731940485) (lf 136352864600136) (lf 9731940485) (lf 9731940485)) (lf 3959857203) (lf 6107619411) (lf 68727664902204)) (node (lf 118207768879251) (lf 11658900734477227950124) (lf 745499) (lf 3227925)) (node (lf 1315079681447600132) (lf 42336097181701) (lf 1613989) (lf 3342663))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 647239) (lf 1007715)) (node (node (lf 44533509529617) (lf 126458870415456) (lf 44533509529617) (lf 44533509529617)) (lf 29140413874196) (lf 50583239688212) (lf 69827176546366)) (node (lf 119307280490633) (lf 16980091061) (lf 12839492372788973043788) (lf 3195173)) (node (lf 56628540153895) (lf 56630151028807) (lf 9076870067985174806694) (lf 3342685))) (node (node (node (lf 22541129293831) (lf 105565196386356) (lf 22541129293831) (lf 22541129293831)) (lf 26941189333009) (lf 62127843418185) (lf 1728691)) (node (lf 10403111059) (lf 1107989974220161190) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 12684796045) (lf 11732696719070832541742) (lf 16980353229) (lf 3326251)) (node (lf 819750800968704134) (lf 118211393151111) (lf 1941613) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 132505178579145) (lf 8389615707)) (node (lf 99516071190675) (lf 16845873339) (lf 136903762026697) (lf 3195139)) (node (lf 10805780625) (lf 35738289143840) (lf 53332488618016) (lf 3244351)) (node (lf 483373) (lf 119311039013063) (lf 69826572574823) (lf 92368640737296)))) (node (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14832771277) (lf 1144046262788145326)) (node (node (lf 112711552868493) (lf 123159530176596) (lf 112711552868493) (lf 112711552868493)) (lf 11289668611578937106450) (lf 14698586323) (lf 139105067180253)) (node (lf 118209782145171) (lf 139101174472891) (lf 16846119067) (lf 3162395)) (node (lf 12148088997) (lf 1459212463857246212) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 9597689991) (lf 2064508) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 14027448519) (lf 811059)) (node (node (lf 114910844559501) (lf 131956831289446) (lf 114910844559501) (lf 114910844559501)) (lf 99517749035156) (lf 990910679573217476) (lf 1153061709118619838)) (node (lf 972865490711134356) (lf 35738356244535) (lf 139103053766869) (lf 3326245)) (node (lf 56628540137479) (lf 56629748359175) (lf 1892521) (lf 3293535))) (node (node (node (lf 40134925950983) (lf 126455917625396) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688721) (lf 53331750363153) (lf 16712130743)) (node (lf 1220629) (lf 9076653868811560468630) (lf 119311441764553) (lf 141304224686273)) (node (lf 990895282853200012) (lf 140200686117047) (lf 8523620439) (lf 3309873)) (node (lf 22542605918217) (lf 1035945575462789254) (lf 1639371844329504812) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 117660629778496) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766697) (lf 132505178579089) (lf 13946306041455445753914)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 136904298930329) (lf 3293443)) (node (lf 15100813457) (lf 106115691421857) (lf 141302345441489) (lf 3350935)) (node (lf 1532077) (lf 745549) (lf 69826572574767) (lf 116557896908816))))) (node (node (node (node (node (lf 141838207991812) (lf 136349106503696) (lf 141838207991812) (lf 141838207991812)) (lf 4094042157) (lf 1794255) (lf 13503584177088541343790)) (node (node (lf 110511187370117) (lf 138551351017536) (lf 110511187370117) (lf 110511187370117)) (lf 106114751733905) (lf 8855378520966094717072) (lf 17114816699)) (node (lf 117108257235077) (lf 35738221977645) (lf 1794139) (lf 3293449)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 1153045214162190496) (lf 3293509))) (node (node (node (lf 10000375941) (lf 1376296) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 13758931085) (lf 62129789829200)) (node (node (lf 96216999387271) (lf 139652204838996) (lf 96216999387271) (lf 96216999387271)) (lf 12282388627) (lf 1744981) (lf 1153060609606779068)) (node (lf 1253401) (lf 12953559221) (lf 68725718605909) (lf 3326235)) (node (lf 12148056197) (lf 13490495621) (lf 60480052543526) (lf 3293521))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 16040714383) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551858214) (lf 1761367) (lf 141304359002353)) (node (lf 155037179789339) (lf 69823216705591) (lf 15101305045) (lf 3309863)) (node (lf 96218610196615) (lf 12027736546106405347334) (lf 2040009) (lf 3228003))) (node (node (node (lf 22541666230281) (lf 109963377180726) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 16577781943)) (node (lf 46730922074117) (lf 8254890043) (lf 123709622509721) (lf 9482770506747171700960)) (node (lf 53328528744465) (lf 1144019871287689390) (lf 1576329145255411790) (lf 3195197)) (node (lf 26391030841352) (lf 44535120453641) (lf 132507057627309) (lf 3195259)))) (node (node (node (node (lf 9798992004) (lf 98966247473176) (lf 9798992004) (lf 9798992004)) (lf 7315234853) (lf 6241787981) (lf 140203907735727)) (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 5839167571) (lf 68727731888189)) (node (lf 14295670933) (lf 11658630518499585720364) (lf 6241869851) (lf 3244303)) (node (lf 29139809902597) (lf 1153027620096835744) (lf 1892579) (lf 3227975))) (node (node (node (lf 13221666949) (lf 1638472) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 5436465223) (lf 62129655382064)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 50583239802948) (lf 8523833455)) (node (lf 2147688456) (lf 16980123837) (lf 68725718556749) (lf 3293473)) (node (lf 25841275035655) (lf 954875284611965060) (lf 16040911015) (lf 3244381))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 62127843434569) (lf 2056371)) (node (node (lf 369322658980069395) (lf 139654889193596) (lf 369322658980069395) (lf 369322658980069395)) (lf 100617327796375) (lf 1108004270019068102) (lf 141304358969537)) (node (lf 10805797013) (lf 11732696719620923932726) (lf 139103053717709) (lf 3244331)) (node (lf 127005875364007) (lf 127008023060679) (lf 16174882985) (lf 3195245))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 140754200477912)) (node (lf 10182981044251920580612) (lf 4501284810151336230938) (lf 123709622493385) (lf 9482761497348356702400)) (node (lf 1297089471455625232) (lf 35738356162593) (lf 6510321697) (lf 3326269)) (node (lf 97318121808009) (lf 40136872591368) (lf 139104127393965) (lf 3342715)))) (node (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7315628109) (lf 131407143362735)) (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 5839151123) (lf 68727664771132)) (node (lf 100615582834823) (lf 11658900736126696718380) (lf 16846135515) (lf 3277077)) (node (lf 99517413531813) (lf 46734143692805) (lf 15906414757) (lf 3162443))) (node (node (node (lf 2617319431) (lf 1884262) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 7449731143) (lf 1007699)) (node (node (lf 2951695233922430500872) (lf 131956428636256) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988905898004) (lf 121510599237843) (lf 140204578824383)) (node (lf 119307817394313) (lf 16980091053) (lf 123709890978005) (lf 3227941)) (node (lf 56627600613383) (lf 43435608825863) (lf 1974503) (lf 3211615))) (node (node (node (lf 40133315338247) (lf 109963242962996) (lf 40133315338247) (lf 40133315338247)) (lf 62125695688745) (lf 44535388905489) (lf 1126035161941164210)) (node (lf 14161207443) (lf 1107989974220161174) (lf 1108004270018969750) (lf 141304224751841)) (node (lf 846764701211852940) (lf 106115691405495) (lf 6510305367) (lf 3178801)) (node (lf 1035923583082487942) (lf 127007486173319) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 114912724066449) (lf 8389615675)) (node (lf 117108257235091) (lf 12819325083) (lf 119311307448473) (lf 3227907)) (node (lf 12953329817) (lf 35738289045536) (lf 141302345474265) (lf 3277119)) (node (lf 483375) (lf 119310502125705) (lf 62129856897103) (lf 100065222246416)))) (node (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 15906513101) (lf 1974385)) (node (node (lf 13758472325) (lf 126458065109076) (lf 13758472325) (lf 13758472325)) (lf 12282405043) (lf 14295916691) (lf 141304224653501)) (node (lf 118209782145159) (lf 12685107381) (lf 1126020867820241050) (lf 3195163)) (node (lf 11342749829) (lf 117111747322053) (lf 61029808365607) (lf 3293515))) (node (node (node (lf 10134560903) (lf 2080894) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 16040730831) (lf 679987)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 990910679573217428) (lf 1153061709118554302)) (node (lf 972861642219094152) (lf 69823350956091) (lf 14832853205) (lf 3162407)) (node (lf 10846928735012546469894) (lf 56630687948871) (lf 15503794345) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 131953475846196) (lf 40133315338245) (lf 40133315338245)) (lf 35737416605737) (lf 62127843385361) (lf 17114783975)) (node (lf 29138736029715) (lf 1531963) (lf 136903762043093) (lf 141304224555201)) (node (lf 990895282450497676) (lf 140200686117039) (lf 8523620431) (lf 3326257)) (node (lf 26940786663433) (lf 1035945575865442438) (lf 1639378441399271468) (lf 3309935))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 132506252353737) (lf 17114833147)) (node (lf 10268876933) (lf 1548349) (lf 9150593986187843240136) (lf 3326211)) (node (lf 15101075617) (lf 141300197744829) (lf 1153045214430691536) (lf 3178821)) (node (lf 1532079) (lf 745551) (lf 62129856700463) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb6a468c07f001d 0xb02169c2d30c92 0xb6e08581a10662 0xb02469c29f05ad) (w 0x12ba46ac10b0336 0x80246bc6930c6e 0x3a1acc35906be 0x28a46cc07d010e)) (q (w 0x3a415948db884e 0xaea46fc29311bb 0x198426748e1864e 0x16a431e82ca91c7) (w 0x239e074812a91cb 0x7e41a481ad058d 0x1be4399874f0326 0x1c37886f70de6))) (q (q (w 0x23ae2fa86b491d3 0x195425d819d057d 0x191c32686b88977 0x23be2f086a291db) (w 0x5640b082f30299 0x23ce31c82c891e3 0x12fa47ac0fb001d 0xb2247bc6a30c9a)) (q (w 0x19fc35148f98526 0x23f624784b091f7 0x135a47fc66109a5 0xf2c268c4d10c8e) (w 0x24061d284c089af 0x1f743a249038222 0x19fc36586a68e8b 0x241e08484be920b)))) (q (q (q (w 0x242636786c5110d 0x242446786d91111 0x242e2f088fa9213 0x1f42486c7e90f31) (w 0x61441a47d18fba 0x244633f86a6921f 0x160a489c3291209 0xccc35349158daa)) (q (w 0x227248bc6c90cfe 0x222a48cc88f09ee 0x246648c84fb09e6 0x246e44784eb1151) (w 0x246c27384fb1119 0x21142e588789237 0x247e1e784d4923b 0x248641784fb1069))) (q (q (w 0x2442491c67f0d49 0x1fa438f49258d92 0x5dc416471f8f6e 0x24a60808828924f) (w 0x802495c6490575 0x8cc163492d84fa 0xe7c2624233846e 0x24c614982b4925f)) (q (w 0x1484499c5d50d51 0x24de2f086aa926b 0x24e64318109114d 0x10043a987bf0f3d) (w 0x196c337493b83f2 0x24fe32e866e927b 0x3f44a0c2a30575 0x251607e800e9287))))) (q (q (q (q (w 0xb024a3c3d1001d 0xca43534949832e 0x7e438087549297 0x253624d84be8eab) (w 0xb4a4a7c66305ad 0xcd435349518392 0x2556341820092a7 0x21624abc33b06ed)) (q (w 0x12fa42cc1010206 0x154420449598aa6 0x85c100495b8a7e 0x154407d84c492bb) (w 0xa9c007495f873e 0x258e19a82ba92c3 0x130a4b2c3610401 0x6741d182bf0caa))) (q (q (w 0x216c0c2885492cf 0x25ae0bc883492d3 0xb624b6c1790275 0x147a4b7c6470caa) (w 0x198c16c49718d02 0x25d62a0840892e7 0x7e24bbc63f0965 0x196433747538ea6)) (q (w 0x25ee2a6895292f3 0x147a4b0c96105b1 0x3a0a4c4a50292 0x50a252c119022a) (w 0xb624bec1770202 0xa7c4b1497f8cd2 0x45c089800e92c7 0x5dc197838e9303)))) (q (q (q (w 0x251608889449307 0x10224c2c3a90811 0x154449749878852 0x262e1d184c09313) (w 0x41c4c6c0f7001d 0x2646045813a931f 0x2fa4c9c26906ed 0x58c1bc4995812a)) (q (w 0x26661d684c0932f 0xdda4cdc6730d2d 0xd0c163499d8686 0x91411e8384933f) (w 0x268e079800e9343 0xc244cd49a581fe 0x26a607f8142934f 0x3a4d5c63f0565))) (q (q (w 0x24343eb49ad81a2 0x26c630289af8802 0x1fc24d9c67f0d71 0x1f8c37b49b580d6) (w 0x26e6003874f136f 0x1e5c379877f0739 0xccc10049bb8802 0x26fe29084c2937b)) (q (w 0x1e6a4dec3211379 0x26de2008007136e 0xac24e0c01d03c9 0xa7c15e49c38526) (w 0x271e14982c6938b 0x8024e4c09b0181 0x25d2191c323066e 0x91c05649758aaa)))))) (q (q (q (q (q (w 0x1bfe38086fe9397 0x3a380c2a301b5 0x195a4e6c10b01f2 0x1dfc1cd49cf854a) (w 0x10043cb89d18de6 0x250607c894093a7 0x258a4eac2a50401 0x19cc34949d78216)) (q (w 0x276e31d84b293b3 0xe224eec6810cad 0xc2434b49df86ae 0x278e22d857493c3) (w 0xde24f2c6870401 0x27a60b489e78612 0xfc24f5c26903cd 0x27be03689ed88b6))) (q (q (w 0xa4c16549f18762 0x27d62ec869493e7 0x1a4a4fbc6230d29 0x1bdc00349f98baa) (w 0x18fc25846f78df2 0x91411e83868df3 0x1be637c82b493f7 0x1f824fec48f0995)) (q (w 0x105434949ff8eaa 0x280e3e685dc9403 0x281620087970de6 0x27560e789d505ad) (w 0x3a503c29f0571 0x3a44984a098546 0x283614383849417 0x28224dcc9b903f1)))) (q (q (q (w 0x282616082bb034e 0x15d2507c1a3140d 0x3a437c4a1188ba 0x285631c82b29427) (w 0x27864f0830901d2 0xc2450bc2930565 0x286e22d83ea9433 0xb1a3a7c74f03f1)) (q (w 0x18dc3494a1d8c7a 0x1b41f74a1f8962 0x288e0b181309443 0x8023cdc79b0801) (w 0xc7c1004a258632 0x18dc34b4a278662 0x6a2515c4af1453 0x25dc15a4a2d843a))) (q (q (w 0x28c601682ba945f 0x64a519c21d0575 0x1bc43798a358e66 0x5a44164a37800e) (w 0x116c23087fa9473 0x28f604a81609477 0x1aa251fc291057d 0x1a43fa4a418bd6)) (q (w 0xe4425947f580da 0x291629484ae9487 0x1bce37986f1000d 0x1bc600389d10de1) (w 0x1aea4e8c7730695 0x3940984a478cfe 0x292e29084be9493 0x14f42044a4d81ba))))) (q (q (q (q (w 0x127c0074a4f8a9e 0x294e31f82ca94a3 0xc40074a558996 0xacc31c86968063) (w 0x1c763f2871c94af 0x131252cc29105ad 0xe8c25e4a5b875a 0xacc06e84c294bb)) (q (w 0x127c153865694bf 0x298e03f80c094c3 0x1812532c2230be1 0x126c2694a6793fe) (w 0xbec17c865694d3 0x1764186869485f3 0x100448687b694d7 0x298a536c569121b))) (q (q (w 0xbcc19c4a63812a 0x7541b086c285e7 0x50a19cc1ff0d0e 0x5ac3f94a6f811a) (w 0x29ce133837894e3 0x289253ac55d107d 0x69c15e4a25864a 0x14840b1858494ef)) (q (w 0x29ee0c482b694f3 0x79a53ec49b0981 0x18ec2d24a7f80da 0x17d43164a818996) (w 0xe3c14083589507 0x24f2542c3270712 0x117c1f8493d89ca 0x2a26278866e950f)))) (q (q (q (w 0x2a2e1ab835b0401 0x2a3600580090245 0xa3a547c6150401 0xe341c482430432) (w 0x24f6371893c9523 0x28c614f8a31140d 0x1352549c4a1099d 0x2a56334811d0946)) (q (w 0xb0254bc11d001d 0x1af254cc38f042e 0x2a763348a9b86ba 0x2a7e03680670ff5) (w 0x2a8618d832b0401 0xe3a3c0c7e90f01 0x13c16c4aa382fe 0x180c49d4aa5809a))) (q (q (w 0x18ec2d44aa78c02 0x2aae0da85aa9553 0xaf2556c0410281 0x2abe08281430046) (w 0x2a82558c27b0719 0x2ace1c6838f06b6 0x9ec1008aa113bd 0x16924efcab30506)) (q (w 0x11cc2c44ab58c6a 0x11bc2c34ab78a92 0x2aee29d85829573 0xb5c11e811703ad) (w 0x21c4d44abd85aa 0x16562ca84c0957f 0x17cc560c3b10b69 0x504010813c9587))))))) (q (q (q (q (q (q (w 0x2b1e29084c4958b 0xfca564c1010581 0x2b360358acb88be 0x802567c23d0719) (w 0xe3c1ab835b0506 0x2aa42654ad18712 0xd5e1ab82009553 0x2b4e331835d05a9)) (q (w 0xb0256ac4db14d1 0x2a7256bc0210046 0x17542cc4a9d8daa 0xb4402581d495b3) (w 0x178435241d5848a 0x257611f895c85a3 0xe3c15d82c10542 0x2b7608484c095b7))) (q (q (w 0xfca56fc6530571 0x194c15e4ae18722 0x2b7624d8adc95c7 0xd641c682430d75) (w 0x1bfe37f800695cb 0xb52573c06b07e5 0xb62567c35b159e 0xd6c5124ae983a6)) (q (w 0x2324135880a95d7 0x2bbe1dc84ca95db 0x16aa578c4810189 0xbc41b34af38772) (w 0x25961b1896495eb 0x1aec57bc24905a9 0x2be6331867f06c6 0xa7c469824505b1)))) (q (q (q (w 0x2bf622f8a8295f7 0x2bd257fc66711a5 0x220a57ac8d315f6 0xaf2580c6a30bc2) (w 0x240924a339466 0xcec1694b038016 0x2c1e2fa8628960b 0x2012584c5f30d85)) (q (w 0x234a585c26904ce 0x85c1464b0d92ca 0xa7c57a82ba842f 0x2c363318b0c95eb) (w 0x26f2587c2210d55 0x24fa57cc29f15f2 0x11c05f4b118dc6 0x12c16a4b138082))) (q (q (w 0x2c5e2fa85aa962b 0x12fa58cc45f0fe1 0xc741004b1b8a8a 0x90c5234b1d865a) (w 0x942604b1f963a 0x1fe413588829643 0x2c9633986b49647 0x1b0435e860f13c9)) (q (w 0x2ca62eb89d2964f 0x2cae1928283071d 0x1a8c596c64b0b31 0xca456d8388965f) (w 0x1afc32186c095b7 0xa7c15181248d7f 0x236e01588da8d83 0x135a4e5c0471395))))) (q (q (q (q (w 0x197446944d789c6 0x2b762708adc9663 0x298a470c10111c1 0x199c4ea4a6382ea) (w 0xe0e1c18b1e93ab 0x1a37ec6fd000d 0x1bec00346f58dea 0x1bee3a581f8800f)) (q (w 0x7e23a5c74d03f1 0x1d8414e41f98ea2 0xa763b1829c8e9b 0x10023a8c7970801) (w 0x1e7420047618f32 0x1e5e3cf84008ec7 0x1262200c7a10801 0x1ea424c47998f56))) (q (q (w 0x1e763e3858c8933 0x16323cfc7cb0b19 0x1f242c647a18f8a 0x16363e1858c8f53) (w 0x19f23d5c7eb0cf9 0x1f9c33e47c38fde 0x19f63f6867c8f8b 0x1cfa3b8c7e50ee1)) (q (w 0x1f943c5473f8fca 0x1bee3f286fa8f17 0x12623a8c7e50ea1 0x1f942c644998fca) (w 0x1c4e3f487128b1b 0x1d9a39ac7e90e69 0x1fa43e747678fd2 0x1bd63f486f48f8f)))) (q (q (q (w 0x1d823a5c7e90e95 0x1fa43d047618fd2 0x1f163f487c48f43 0x1cda38ac7e30e29) (w 0x1f8c3a147378fc6 0x1e0e3f187828e87 0x1e723c7c7e30f1d 0x1f7439c479d8fc6)) (q (w 0x1f263ee87da8e73 0x1e423c2c7dd0f09 0x1f7400347918fba 0x7e63ee81f8800f) (w 0x1c1a3b1c7dd0ec5 0x1efc38c47078f7e 0x1c963df87248e33 0x1e1a397c7bf0e5d))) (q (q (w 0x1efc3c947878f7e 0x1e9e3df87a68f27 0x1ef23d9c7bf0f65 0x1efc37e47bd8f7e) (w 0x1e5e3df87968dfb 0x1cf23bdc77d0ef5 0x1df4393473d8efa 0x1d263be87488e4f)) (q (w 0x1c6a384c77d0e11 0x1df43b7471b8efa 0x1cc63be87308edf 0xb4a3afc77d0ebd) (w 0xdec1c1477d93aa 0x194456c869a86f7 0xe0e26284c10a42 0x1efe14b82951371)))))) (q (q (q (q (q (w 0x1f2e15b82b3031e 0xaf23e7c2230d4d 0x253a3edc19d0546 0x9341b247dd92ca) (w 0x1f8e33f89b30d7a 0xdda3f2c3bb0ded 0x45c00747e784da 0xa7c0cd82bc8fd3)) (q (w 0x1fb61af838c8fd7 0xd5a1bdcb1d06f6 0xe3c1c482790502 0x1fbe1ad838c86af) (w 0xe224eac3910985 0x17cc35a437b86f6 0x2cce14882c8963f 0x2fa59ac16913c5))) (q (q (w 0xae259bc23f0496 0x12444db4b39805a 0x116c1f94b3b8926 0x2cfe4bb82b2967b) (w 0x1aac353821b12a9 0x6c40db89b88437 0x2d0633f86bc92ab 0x2d0e14082790401)) (q (w 0x2d1622884590801 0x24d62ba89350c5d 0xde25a3c5f30d71 0x2ccc15f4b4984d2) (w 0x1f4c2ef4b3381ba 0xa6c1644b4b8f2e 0x2d3e0b1812a969b 0x78a5a8c523095d)))) (q (q (q (w 0x19845a04b538386 0xd3c0fb835296ab 0x20ac1ae883e869f 0x2d5e31f82c886a7) (w 0x1a9a5acc189057d 0x7e43b54b5b8d06 0x1c5a5afc31516bb 0x6d42d44b61800e)) (q (w 0x154c08784be96c7 0x2d9e1e588e296cb 0x31a5b4c1b30595 0x2d025b5c0950106) (w 0x17543134b6d8d96 0x2dc62fa85a496df 0x4b25b9c4590ae9 0x1b40974b7581e2))) (q (q (w 0x26fe06e89be96ef 0x1fca5bcc5f50c4d 0x14ac2ba4b7b82f6 0x1bec3b2830e96fb) (w 0x1b9a5c0c2e716ff 0x2e0e1c7838506ba 0xd445c2c1f90eed 0x12fa5c4c2e1170f)) (q (w 0x2e043494b8b81ba 0xcec1c54b818d36 0x2e3e33b8696971b 0x2e460ca86fd0e75) (w 0x2a5a5c9c6610d85 0x8bc35a4a97823e 0x1bec3ab4b95845a 0x1e8a5ccc273172f))))) (q (q (q (q (w 0xd1c16347a38ea2 0x19941e784ce9737 0x2e6e14c8b9a973b 0x134a5cfc29f0575) (w 0x26ca5d0c49b09ba 0x182c4d94ba38d8e 0x28fe0c48a3e974b 0x26f25d3c6c716a9)) (q (w 0xc945934ba98492 0x2eae369835d070e 0xb325d6c63d0b51 0xb1a5d7c22d0456) (w 0x81c34d4bb1845a 0x2ed61818b8e9767 0x4c2078cb6101e1 0x16925b0c06101ce))) (q (q (w 0x2ee621a8bb78872 0xd425ddc33b058d 0xd2c35a4bbd85da 0xafc32786a68697) (w 0x220a5e0c329177f 0x23225e1c6c70d96 0x2f0e5e188890dba 0x231c44386d3119d)) (q (w 0x182c35f4bc39786 0x2f1e24d84c2978b 0xfc25e4c2ff06e9 0xcfc1ba4bcb80da) (w 0x2f3e22683f0979b 0x4ba5e8c06d0261 0x640f24bd380b2 0x2ece1048bb297ab)))) (q (q (q (w 0xe2a5ebc66911a5 0x43c2614bd98da6 0x19ec35a4bdb8936 0xccc2f2892297bb) (w 0x2f86363891097bf 0x2f8e206841111ad 0x1a5a5f2c2131409 0xc0c5e64be78cea)) (q (w 0x94c12f8752979b 0x2fae3638bde97d3 0xd745d58283164d 0xd525d5c6d30cc6) (w 0x192c36147778eee 0x19a454b84d297db 0xf4408f84d497df 0x259435e4bf18cd2))) (q (q (w 0x2f7e33f86c717be 0x2c9a5f9c491095d 0x2e7a5fac6d306b2 0x7925fbc327021e) (w 0x1a042044bf9836a 0x2ff624684ae97f7 0x2e7626e849b1739 0x10225ffc3b109a1)) (q (w 0x1a9223ac46b08ea 0x6bc0f34c018d06 0x157c2ac87969807 0x157c2ac879a980b) (w 0x30262848568980f 0x12fa5a8c49116a1 0x248a605c49b09be 0x18243144c0d8d8a)))))))) (q (q (q (q (q (q (q (w 0xa0c13d8200981f 0x304e32782bc9823 0xb0260ac52b10e9 0xf2c2044c17864e) (w 0x240e24d89029833 0x134260dc30b06f1 0x2ce415d4c1d879e 0x307e0da81e29673)) (q (w 0x26cc610c24d0c35 0x11dc1fc4b5596aa 0x1342611c0830742 0x309e1e88c25823e) (w 0x582614c4a3001d 0x289c15d4c2b8136 0x1e541e44c2d821e 0x30c621a83ea985f))) (q (q (w 0xf9c0974c33889a 0x2ede1da8bb6986b 0x1f4a61bc03b0789 0x177461cc39b0f0e) (w 0xd040dd82c69877 0x30fe0de82ca987b 0x1692620c7530dfa 0x3a217c433085e)) (q (w 0x30a040c0770102 0xb52621c0c5003e 0x17cc2d34c45838a 0x1a5c33886350d86) (w 0x31261848694988f 0x16b4625c44307b5 0x150c29b8408989b 0x314606a814c989f)))) (q (q (q (w 0x314e32d84ed0cdd 0xdd2501c6fb1405 0x11a42c34c558686 0x316636b866e98af) (w 0x3a62dc6cd12f1 0xc9454c4c5d80fa 0x2b6a54cc6d506b2 0x198c5234c5f8dbe)) (q (w 0x318e36d86a298c3 0x319627e865d18b1 0xdea633c5450989 0x1fba1bdc35d0cc6) (w 0x2b4418e8b1d1822 0x2b463338ae88fdf 0x316a574c11b0279 0x1b3c4bc4c5b89fa))) (q (q (w 0xb64020813e92f3 0x31ae08d84d298d3 0x291a1bdc6cb06f5 0x1b743f74c6d8d96) (w 0x31be03f81428fdf 0x1b643374c7181fe 0x46c4b784d498e7 0xcac5728aa098eb)) (q (w 0x31de1c88ad895cb 0x196c63cc4a309a5 0x17dc1da85a498f7 0x31fe1ac838898fb) (w 0xfc0a14c819656 0x165c2614c83827a 0x193c32a86a9190b 0x1fc09c4c878576))))) (q (q (q (q (w 0x93457b4c8981fe 0x322e0888a7695ef 0x1312646c49b09a9 0x2c545984c8f8746) (w 0x75a58ac29f0cba 0x154c4824c918096 0x12c0074c93865e 0x325e39b879a992b)) (q (w 0x279264cc49b0979 0x259435f86bd15ee 0x32760858a769937 0x323a52ec4ef14b9) (w 0x136c4a64c9f89de 0x2b2e0348aca9943 0x1aaa651c23d03ad 0x1a45434ca58a8a))) (q (q (w 0x329e06e8a32950f 0x3232654c331141d 0x2ecc1bc4c8d823e 0x11fc2c34cab8616) (w 0x12c2657c4e3195b 0x2572658c5090a22 0x32ce1c7838905ee 0x12fa65ac6e30b05)) (q (w 0xc265bc4bd005e 0x32e616082bb0546 0x1ad265dc1690255 0x1b644a549f793ee) (w 0x241e2798906997b 0x11fe23f84e30afd 0x32fe08683a50989 0x16123d5c1f90f55)))) (q (q (q (w 0x6741604cc18906 0x331604f88f09987 0x1352663c60d0d7d 0xcbc3554cc98cca) (w 0x247a666c5e11997 0xcbc353491f8cca 0xb02668c6cb199f 0xcb43524cb39966)) (q (w 0x64a669c5eb0cfe 0x19fc4bd4cd58e6e 0x33662f486a899af 0x3fc0b0801f0275) (w 0x336e2388586803f 0x337632d84df09a5 0x130266fc5e90d55 0x238a670c4bf0846))) (q (q (w 0x99c1bb4ce387a6 0x339e2f985a499cb 0xbee17d82f70d79 0x1612674c2930c81) (w 0xd0c4754ceb82fe 0x33be2a184c499db 0x33c6267804d09a5 0x33ce32d849b09be)) (q (w 0x1af267ac069025d 0x1964610c6b91842 0x33e6081895899ef 0x330a67dc49b09c2) (w 0x19346784cfd8652 0x6142c14cff8c86 0x151c64f4d018dbe 0x341623985809a07)))))) (q (q (q (q (q (w 0x330a683c5f51649 0x4246474d09864e 0x342e24f84be991f 0x17c2600c5e11801) (w 0x127c4c54d0d844a 0x344636f894a9a1f 0x147a689c34306e5 0x33c40074d158d0a)) (q (w 0x346604383f89a2f 0xb224fac30b13e9 0x34761498d1b8686 0x33c268fc6730c81) (w 0x9a43164d218942 0x247e251891e9a47 0xb42692c335126d 0x55a693c67f066a))) (q (q (w 0x41c4cc4d29812a 0x34b61ed84ce9a57 0x34be0bb810102b5 0x12ba647c4f7191d) (w 0x13844a64d318a56 0xe8c64c4d338212 0x34d625084d29933 0x502687c0f71a1d)) (q (w 0x31a203ec11700fa 0x17543174c69822e 0xcec1b94d378d52 0x34ee36d89369a73) (w 0x1a8a69ec66905b9 0x34fe33f85e10d8e 0x19ba6a0c1ab0b51 0xd741694d438d8a)))) (q (q (q (w 0x351e2a284bc9a8b 0x31d26a4c1090579 0x352e33480410086 0x1aa2534c66914d1) (w 0x2340a04d4d8a42 0x1d0c0e14d4f89f6 0x354e10f81a89aa3 0x30a26aac19d1389)) (q (w 0x199426884d307b2 0x152c04d81589853 0x67415082b89aaf 0x24b613a892c9ab3) (w 0x10026adc66705a9 0x273a6aec4170a12 0xd2449d49cf8cce 0x8d40df4d5f868e))) (q (q (w 0xfaa6b0c5a50b52 0x175c22a86930826 0xa7c08782bc9ac7 0x359e0b4880c9acb) (w 0x35a607180eb0dfd 0x1c026b5c52b1455 0x25c26b6c49f01fa 0x10224b8c5390942)) (q (w 0x31826b7c46908e6 0xbc41004c6192ca 0x35c635386a30446 0x1a5400c86ff1ab9) (w 0x35ce15886970566 0x2a4a3dfc7bf0565 0xc3434b4d758cc2 0x4f404584fe9aef))))) (q (q (q (q (w 0x139c2684d798272 0x17b42cc4d7b8236 0x192c19786a49afb 0x105c1078a029aff) (w 0x64a6c0c6970d2a 0x1d3c37e873716d2 0x144c3e14d838ea6 0x168432082b31ad2)) (q (w 0x83c34d4d85891e 0x10043a9852f1b0f 0x3ac0718d690dfa 0x10d46c282b30562) (w 0x27f42d086410a26 0xc243d54d85891e 0x19042898d85060e 0x1eae4fe848f0b42))) (q (q (w 0x361612784470c35 0x36261868d870561 0x2b946c5c64f159d 0xd7436a83891542) (w 0xec2654ae58cc6 0x329c2584d8d8596 0x363e290899a994f 0x4c2481c4dd1205)) (q (w 0x352c0a04d9180ce 0x126c26e898a9a97 0x182c32f8a469b27 0x175417f86a89b2b) (w 0x15d431783790a42 0x365e136846102d6 0x1afa6ccc41507d5 0x193426c4d9b8be6)))) (q (q (q (w 0xc941ac4d9d8d86 0x368629588fc9b3f 0x35626d1c5dd0d29 0xd645584d598632) (w 0x2ac66408b2b144a 0x4e2595c4f71315 0x369608b8c8180f6 0x23ba6d3c5f30c4d)) (q (w 0xcbc1c44da98db6 0x29be27d8a6e9b57 0xb426d6c52916e5 0x154c3534daf8d8e) (w 0x36ce33c86409b63 0x247a6dac52b14ad 0x120c2c3491f822a 0x136c58d4db78306))) (q (q (w 0x151c25f4db98936 0x10ae2158d0c9b77 0x334a66ec49b19b9 0x1b1c6ca4cd38d96) (w 0x350e32c8d429a1b 0x343a64cc4dd1931 0x13ac48f4d0f89ee 0x32363348c8c923f)) (q (w 0x34ba693c6c71a4d 0x5f46ab4d2f864e 0x31d63348c749aaf 0x2d525efc66317bd) (w 0x1b4c5584b558cc2 0x2b960bb8ae49563 0x326a6cac2651835 0x100c2444c9b8cc6))))))) (q (q (q (q (q (q (w 0x14bc5f144898916 0x148c29484008917 0x36f62a68d2497c7 0x1aac5df864d1909) (w 0xcd42a98bbf8d4e 0x26d440a4c85821e 0x1e7c32049b5953e 0x36fe3aa879e953f)) (q (w 0x37060db805903c9 0x33026e1c6c91365 0x1b40964cc18da2 0x371e24b84ca9b8b) (w 0xb8c1634dc98772 0x28742d34dcb85c2 0x3736117822d143b 0x27526e7c3b90b49))) (q (q (w 0x139c6db49d5891a 0x37461dd84ca9b6f 0x26da6e9c63b0961 0x1edc2b34dd5877e) (w 0x128426c4dd78ec2 0x149c2574dd98cc2 0x376e37f86f10802 0x12ba6eec29b0595)) (q (w 0x18226efc52f1402 0x1c440764de1846a 0x10c41f84de38de6 0x8140ca4de58766) (w 0x37a639981949bcf 0x39c07480e11721 0x79c0f2812d040a 0x4146374b9180da)))) (q (q (q (w 0x45407a813c98df 0x13cc0c281429bd7 0x37be53a88329bdb 0x2a3e32f8a8f0b69) (w 0x37c6230845d1125 0x12c425a83971675 0x1aa26f9c6910bae 0x198426c4df58a9a)) (q (w 0x11e42a585849bef 0x8ac11a862c9bf3 0x18b41048b4a9bf7 0x14443cc4dfd8c4e) (w 0x37fe18586968f33 0x3806025804f09a1 0x380e01f804309a1 0x381633283cf1525))) (q (q (w 0xf1a703c8f30d69 0x158c49d4e098f2a 0xa5446e4e0b8ac2 0x11ec238840891bb) (w 0x383e32884c29c1b 0x384641084e1115d 0x384426f84f91031 0x226c27688169c23)) (q (w 0x1bf43a381c09c27 0x385e3b187b09c2b 0x384a70cc3bd0b51 0x2232708c66b1c22) (w 0x5340af4e1388b6 0x386e005802d0052 0x1cc70ec6f30e05 0x1d3c3a181be9c3f))))) (q (q (q (q (w 0x388e2728c589c43 0x2fa2712c45b0c59 0x389e1ba8379067a 0x38a622683b307d5) (w 0x274a551caa11545 0x5ec1c54e2b88b6 0x38be31e85a69c5b 0xd62718c1b50596)) (q (w 0xd244e34e3399a6 0x4742694e358376 0x2b6271bc4a30cd2 0x2c6440a4ad98ca6) (w 0x139c2c44b19903e 0x380c09d4e39830a 0x46c16b4e3b8232 0x29a271ec6550c8e))) (q (q (w 0x1eb42984a698236 0x143e2878e3f8ea2 0xac41598019146d 0x2d0c04b80be946f) (w 0x10c43134e4180fe 0x35a43cf4e438bf6 0x1dda722c3b90776 0x13ac4c8477783f2)) (q (w 0x156c2ab879a9323 0x392611786049c8f 0x1b0a725c10514ed 0xe4c4db4e4d92ca) (w 0x394627b84c49c9f 0x2b021d2c3a5020e 0x6ac2da4ac18356 0x1e6c3c783c69ca7)))) (q (q (q (w 0x395e3ce879a9cab 0x271a72cc11b05b1 0x3a40964e5b836a 0x397e3d184629cbb) (w 0x24ea5ffcbff0b55 0x6d40f34e618bb2 0x399618287529cc7 0x324616a8c9105ad)) (q (w 0x50a6f6c1071bd9 0xee41f54e67820e 0x39ae03381e69cd3 0x3822736c06d15c1) (w 0xbc1d74e6f8dfe 0x39ce24b86409ce3 0x4e273ac79d0c81 0x197c6364e7781fe))) (q (q (w 0x2ab60258aac98db 0x4ea73cc11b0281 0x161273dc175134a 0x2d5c2654e7d8a8e) (w 0x151424d8cb69cff 0x25be4b784d29d03 0x1d52741c3411275 0x2782742c301060e)) (q (w 0x1bdc6034e878a56 0x3a2e0b483769d13 0x3a360da8bad133d 0x7a2747c6ff0f29) (w 0x38740384e91831e 0x2aa61e18aa89c3b 0x1d3a749c20b06f1 0x149c3494e958e6e)))))) (q (q (q (q (q (w 0x2eb41634e978cea 0x192415c4bad836a 0x3a6e0da82cc9d33 0xb3274ec06d03d1) (w 0xf6a74fc1b50686 0x17e449d4ea1809e 0x3a9615783789d47 0x341a753c6730d29)) (q (w 0x27c42674ea98686 0x3aae0748b3e93e3 0x502756c1030279 0x12342584eaf80ea) (w 0x3ace06f8c409d63 0x6a275ac1890b31 0x37c4db402d805a 0x3ae614a82b09d6f))) (q (q (w 0xb1a75dc78f0791 0x2e6c5cc4ebd8532 0x3afe2b089b69737 0x119a760c52717e5) (w 0x38409647a38f46 0xfcc20985749d87 0xcfc5ee4ec588a6 0x3b260d582d49d8f)) (q (w 0x39aa765c72f02e5 0x1cc40b94ecd8462 0x19c2314ecf8802 0x3b4e03683f29da3) (w 0x79a76ac4810b01 0x6cc37b4ed78462 0x9a41b94ed98e9e 0x19d428486929db7)))) (q (q (q (w 0x19dc18286949dbb 0x177a770c93b1dbf 0x17f43a74ee38822 0x3b9e103893a9dcb) (w 0xdca774c5d91abd 0x3bb61858eeb84ca 0x18b4777c2090c4d 0x3bce29485749de3)) (q (w 0x3bd6180825b1275 0x3bde01c803714a9 0x1d02175c2eb028d 0x103c3174ef98e96) (w 0x1a4c20786269df7 0x10c46184efd8bae 0x3be40e04c318722 0x2d142eb86269df3))) (q (q (w 0xd1419f87529dff 0x3c0e55a88ea9e03 0x3c02782c48f1bbd 0x1ac1b981e90316) (w 0x15346654f0784ce 0x43452d4f098dbe 0x3c3631a85a69e17 0x18b2787c1b51bb9)) (q (w 0xcf43a74f118472 0x3c5666a874e9e27 0x169a78bc1bd1551 0x4fa78cc2310472) (w 0x6dc70c4f1b820e 0x271c0ed82b09c33 0xe5c25a4f1d86e6 0x3c86109862e9e3f))))) (q (q (q (q (w 0x1362756c1771d59 0x5ac6724f238caa 0x3c960c9893099cb 0x4b2793c0eb0ded) (w 0xec0f34f2980b2 0x3cb61e380391e57 0x3cbe21c84310c59 0x7a2798c1650fcd)) (q (w 0x10d42654f33803a 0x3cde3648b409e6b 0x78c0948e930329 0x1bc42574e9383ce) (w 0x3cee1e184ca9e73 0x175c3174f3d8dfe 0x2fca7a0c48b1e7f 0x1e24200839b0a12))) (q (q (w 0x3d0e1e189fc97e7 0xa7417482e306e5 0xba62868640853b 0x14363b187b10a65) (w 0x14ca3b1c6671749 0x8c40f14ba587fe 0x132c02c8f2a9e8b 0x39245ee4f2b8dfe)) (q (w 0x3d2678085631e8f 0x3d1e3ec8f470e9d 0x159a7a5c52717cd 0x2dbc4414f4d8f76) (w 0x222433f8be10d52 0x7a411581c296df 0x152c2044be183ca 0x19c0f44f4f8a76)))) (q (q (q (w 0x1eb421a87509ea3 0x104c658853313fa 0x3d4e24784b10966 0x123c258856f0255) (w 0x3d5e01d81e49eab 0x14ca7acc0590996 0x1b6c6de4f5b8f5a 0x3d7645d88c91b7b)) (q (w 0x3d767ae89251069 0x349e4388d2710ed 0x368a7aec3351eb9 0x24ec3e68da38cee) (w 0x1a527afc5270ea2 0x7cc0e14f618cee 0x2f846f3819503ce 0x3d9636f88349ec7))) (q (q (w 0x3d6e3a88f5f1eb5 0x274a7afc5f51bf9 0x4b421a806d00c2 0x12cc65884130996) (w 0x368a7b3c48f0962 0x5fc41a4da38606 0x1bfc6f38f589ed3 0x1ad2795c73d1e56)) (q (w 0xdbc0f2867b0b46 0x3dae39d8de717d2 0x190410586b106e5 0x7a414e85a1032a) (w 0x39bc39d8f6b03ce 0x3d1a7b5c4350dfa 0x379c1b782690e6e 0x3d64796820504a6))))))))) (q (q (q (q (q (q (q (q (w 0x10d40978f6b0786 0x3d1e79587950996 0xdd42ce82e30c81 0x2fa4780867b17ba) (w 0x16843204f6b84be 0x3a4c14e86b11edb 0x39bc39d8f6b06ee 0x3d1c02c81290dfa)) (q (w 0x1f042b3882d053b 0x3cac200840f1da6 0x10d415480e701c2 0x12b4284848f0996) (w 0x132c21a8be31ece 0x3d9c07380e11e56 0x39ba749c48f0552 0xd0c74f82cd0366))) (q (q (w 0x12b42078ed3105a 0x10d428485671d26 0x38479587c10996 0x123c1548f6701ce) (w 0x3d1e1a186b49d27 0x132c21a8e930801 0x3d9c07380e11e56 0x2f8c284848f0552)) (q (w 0x3d9c07380e11e56 0x123c26584350552 0x3dae33e86409d27 0x1bf43a0873b1ec5) (w 0xee41dd8f6f8dea 0x159c1fe8bf300da 0x10041c9829c9ee3 0x3cac26584350ac2)))) (q (q (q (w 0x3dc424780e701c2 0x3cac3e084cb086a 0xa7624780e701c2 0x6cc20083931cdd) (w 0x15841a18e9f059a 0x3dc624784cb086a 0x2fa40f481890579 0x1bf432082910532)) (q (w 0x1b41dc83bb0f3e 0x159c1fe851317e6 0x374416829d1ee2 0x3cac3e084cb086a) (w 0xaa47b380e701c2 0xa762478e93095e 0x7a27b9cda70d85 0x19dc187820b040e))) (q (q (w 0x3d646f38f2c9eeb 0x1dac37987390786 0x1dae79587950eca 0x15d4036840d0735) (w 0xa744168169025e 0x39c0708f2b0f12 0x3a4c25782a91ece 0x2e7c415429d891e)) (q (w 0x28fc7ac4e93864e 0x1acc7174a3f9b1a 0x3d660da82cd0596 0x3a4c1938a3f1cde) (w 0x10d42848e938ace 0xaa479587c10996 0x103c2004f77891e 0x12b42848f771da6))))) (q (q (q (q (w 0x3cac265843501ba 0x123c15480e701c2 0xe6c1fe8e929eef 0x1f043c484cb086a) (w 0x123c25782a91e56 0x3de62b084009d27 0x9840f4820d016d 0x144c32082990ea6)) (q (w 0x6b40528f790ace 0x1d0439d81731ec6 0x1bf45c8870d0e56 0xeec097879f0dea) (w 0x1b41dc839307c6 0x3747bb84af1d26 0x3cac3e084cb086a 0x123c15480e701c2))) (q (q (w 0x379c0f340b786d2 0x369c35f420d83ca 0x21dc43a86cb1a4e 0x2e461938353173e) (w 0xa642d3823906a1 0x6d416682cb0c7a 0x28fc37a8e6f0ee6 0xda426583271722)) (q (w 0x1a6c0948f74947f 0x105451f85750d26 0x3741cd876b081a 0xaa479587890996) (w 0xe4c200476b86d2 0x155c5f184af0ed6 0x3cac14e80b70aba 0x39c07084cb086a)))) (q (q (q (w 0x2de154848f1ece 0xa7600b83e50de1 0x10d400b83e513a5 0x209a3b5c4cb025a) (w 0x32c43b540b7816e 0x123c25884b30826 0x2e46136862e947f 0x1db418781f306a1)) (q (w 0x369e37a86fd0ee6 0x20a25aecb5d0625 0x3c142004e9381d2 0x3cae2b085630ce6) (w 0x2de51f80b71d25 0x1a0428084690811 0x1a9c2c285830bd2 0x1b7c2a68f09065e))) (q (q (w 0x16945f04f6782fe 0x24ec3a584390e82 0x3dd60f281e90456 0x335a7bbc1690ae9) (w 0x206c41288230d92 0x4044b14cd7901e 0x1ccc3a48f6292c7 0x78a7bcc58d0f3e)) (q (w 0x3d6a7bdc231032a 0x3d6e293893b0606 0x1d2a7b0c3031ec1 0x2f843a087c71b46) (w 0x97c1348f5b077e 0x740f481e50456 0x1bc26d1c413002e 0xa741dc81b51382)))))) (q (q (q (q (q (w 0xe5c1d989b69383 0x98c2ef86269efb 0xca436f838e9eff 0xe3c6cf838c9f03) (w 0xefc0d8893a9b3f 0x35466a8874e9f07 0x2dbe443833516dd 0x3cca7c2c2e70c81)) (q (w 0xd7416b4f33802e 0x3e2614f88e09f0f 0xb5a668c67f19a1 0x3dfc3164f8b9516) (w 0x4c5ea4f7f886e 0x4c00c81e897ab 0x3e3e364897a9f1b 0x1fca7c8c29f12e5))) (q (q (w 0x1b1c4a941838306 0x1d3a7c9c67f103e 0x2dc4064f9584aa 0x3e660c28f809f2f) (w 0x3e6e0c58307056d 0x36ca7cec20903d1 0x123c1c98f7d1c8a 0x6c7b74db381c6)) (q (w 0xf941dc8be09edf 0x2e605c8e1c9f3f 0x846103821103d2 0x1d3c052818b0562) (w 0x39bc72d8349068e 0x36cc1cd83fb081a 0x1bdc3878d690f12 0x1c3e14980e301d6)))) (q (q (q (w 0x36ce149818b11d1 0x2f827d0c5eb0b31 0x7943a78f830e86 0x21dc48588709f07) (w 0x79c11a862a9f47 0x198c7c34fa584ae 0x1e141d9839a9f0f 0x14cc3d687b10ea2)) (q (w 0xee472b47858826 0xefc2c64fa78766 0x3e9c1cd89d30efe 0x104c3c2868f0c82) (w 0x3e9c3cb8f6a9f53 0x198c16e4fab8766 0x3ebe19788649f5b 0x3ec613182570e9d))) (q (q (w 0x1e6a7d9c4170bbd 0x3e527dac52f0a4e 0x1534447426184c2 0x3ede2a688b69f2b) (w 0x7927dcc54d10fd 0x1d3c130822b1c3a 0xc1475c4fbb8dee 0xee41f28f6e9d73)) (q (w 0x2e961fd8ba49edf 0x78a05cc0b903cd 0x78a7ddc9551f76 0x1f0c10386410b42) (w 0x1da47dd830d0626 0x1d240e14fbb8dee 0x3ef61d983b90802 0x3efe0f181ad0e9d))))) (q (q (q (q (w 0x12c425984130de1 0x3f0e0da82ca9f83 0x3ce61fd8ba51e71 0x78a7e2c2e70f85) (w 0x20f27e3cdcb1f62 0x6b40f14fc98a9a 0x3ac0c789309f97 0xc045f48fbe9f9b)) (q (w 0x3efe14982b1060e 0x3ce27e7c1dd138d 0x1d3a79cc6ff0f6a 0x19041b982ed0682) (w 0x3f0c0b787a904ce 0x3efc184818b1c4e 0x1a6a7e8c72d0526 0x376c2578fd3882a))) (q (q (w 0x20e27eac6f71f6a 0x1902485c83d1216 0x18e43494fd785da 0x3eac7c282b29fb3) (w 0x123c7d38f7d052e 0x1bc414e8e909fb7 0x3f7e0bb89de9fbb 0x3f8641288771192)) (q (w 0x17ac33189651681 0x19fc47786a310e2 0x1b2436388b69fc7 0x3f9e14a8be89fcb) (w 0x20e27edc3bb1fb5 0x3fae7f18fe98d8e 0xad27f6c521107a 0x40c78fdd1fce)))) (q (q (q (w 0x3f767ed89d30006 0x3f9e2478fed0961 0x29ee17f8a7b165d 0x2cbe2f08d3b0db6) (w 0x29ee2f08a7b126d 0x156c3cb8fdd0995 0x233c4648b2f1176 0x148420983911fce)) (q (w 0x123c25884b31962 0x3f762908fea965f 0x3f9e1c983bb1ef9 0x19043a082ad1f3d) (w 0x39141dd85130dea 0x170c7ca84cb1fce 0x3edc07180eb091e 0x132a7dbcfe51fc6))) (q (q (w 0x170c4178fed9fce 0x155c7f7c839091e 0x123c7ee84af1f6e 0x13ec6564fb781c6) (w 0x2cbc7db883c995b 0x2fee2378bfa965f 0x5e46fc858518c6 0x22ea631c54d0db6)) (q (w 0x23242f08c631bde 0x131c5978825119e 0xe47ab4b2f816e 0x20ac3b1883698c7) (w 0x318c26547638d8e 0x12cc209850c98c7 0x3c1c2334f578962 0x17463183f1055e))))))) (q (q (q (q (q (q (w 0x274c6b487a51fce 0x123c20087970ec2 0x5ba783c0e301d6 0x3c041b9837504ce) (w 0x16120b7c18b055e 0x3e545fdc8ef17f6 0x20d40bc86db195a 0x102c1c98cad901a)) (q (w 0x2fea783cf071f6f 0x32b25fdc6db0306 0x148405b8bfb15ce 0x203441a848f095e) (w 0x12bc286840b081e 0x15842b18f571e0e 0x123c05b8b2f0aba 0x2322597c83d1072))) (q (q (w 0x20f2656c8c71fc6 0x14841c88cad14f6 0x2f0c24784b10966 0x248c3318fae995b) (w 0xd4c7f085e11682 0x248e5e1883d105a 0x22dc4418ae510e1 0x2222783c81f1192)) (q (w 0x248c7834fdd9fc2 0x14847f784ae9247 0x155c41e848f1fd6 0x32b40718fdd1246) (w 0x1b7443f49239786 0x20e453d8cad8db6 0x12cc2908391107a 0x33344164f078962)))) (q (q (q (w 0x6246bf85989fbb 0x17842008d6918c6 0xe442478fdd1f72 0x3f7429084af1f6e) (w 0x20f441c848f195a 0x15742b085631e0e 0x2dc597848f1246 0x18bc2b6850c9247)) (q (w 0x32c47cd84131696 0x9a479784b10966 0x35fe20a862e965f 0x3bee28684171df5) (w 0x198c35e82ff1a71 0x20fc415867f124a 0x34e641a8fc904d2 0x20fa6a9c0291aa5))) (q (q (w 0x34e669c88350d92 0x3bee79785091df5 0x100269ccd391079 0x2d2a6bfcb451afe) (w 0x15c43178f07882a 0x318c0c582af06f2 0x9a47978d7f1ad2 0x3ede2ab848f165e)) (q (w 0x35a41bc82af18c5 0x3edc2578be30ade 0x123c59782691e5e 0x2d2c18383729f6f) (w 0x348c31786b3082a 0x318a7dcc2691e5e 0x1e5c3988d6902de 0x15847dc840d0802))))) (q (q (q (q (w 0x3edc77d8d39095e 0x123c1348f2f165e 0x2db2597c923016e 0x169a69cc66306ba) (w 0x1b7c45d4fb792aa 0x24427dcc82d0d96 0x2db43318faf0a9a 0x20940c28daa9f5f)) (q (w 0x20b441a83531f5e 0x3ebe2a685829b57 0x208c43a8ae51171 0x36aa7eec8cf110e) (w 0x20aa6d5cfdd1f72 0xd4c5b68fdd8cc6 0x36ac41e8def105a 0x36ae59780b7098e))) (q (q (w 0x1bfc7f3805d07e1 0x17d43ce8641052e 0x112c1cb8dfd0d5e 0x20d468085851242) (w 0x15843cd8401091e 0x20342ae890f0ac6 0x3d9441646af905a 0x12cc29084130d5e)) (q (w 0x2cbc05b848f0962 0x1abe4918dab0aba 0x15842478fed13a5 0x3f8607180eb0ac6) (w 0x206a7f6cf651305 0x9447f64f679ece 0x103420a862f1fdb 0x3bea7f0c55d1fc2)))) (q (q (q (w 0x3d9c7f084af1fda 0x129c33586af105a 0x2cbc05b848f098e 0x20f44918dab0aba) (w 0x1e163c284ca8d5f 0x15744e98fdb0995 0x32c420987850ab6 0x123c7e684b10966)) (q (w 0xcf47e783f08f0b 0x1f0c21a84311e72 0x5bc28987c10ace 0x3efc7e1879f0c82) (w 0x1ca437b86fd1ad2 0x36343c280e30de6 0x5be7e6848f0526 0x396c2d582390c0d))) (q (q (w 0x190472287a9036a 0xffc1fe851317e6 0x248e3f0848f0526 0x1e7c32082ed0f85) (w 0xbb614989c70b56 0x1e7c1588fc50c81 0xfc417681b503ba 0x10d421884391e72)) (q (w 0xbb63e082930ace 0xf843d4859b0ba5 0x248c5f986410c3e 0xbb41ff83fd0a26) (w 0xa4c07186fd1ad2 0x19ec17743ff891e 0x62c15788e9068e 0x1acc2d547c38526)))))) (q (q (q (q (q (w 0x842597c1b51cb6 0xb9c18981f3014a 0xac4597879f0c82 0x10041c9840d0f86) (w 0x1c3c2b08563028a 0x123c149817107fe 0x1bcc3b287291ad2 0x1bd438680070e46)) (q (w 0x123c17640a581c6 0x2a7a108c0e31ad2 0xb240da82e78d62 0x142410882ed8596) (w 0x19ac0b780a5095e 0x36347e687851ad2 0x2dc357848f0526 0x5be1e384ca814b))) (q (q (w 0x12bc1c987951f86 0x391c6b4855b17c6 0x3f343c280e30dee 0x29424782931b1a) (w 0x153445a40a58d5e 0x19fc35e865f0d4e 0xffe79785dc8423 0x94c3e686af8802)) (q (w 0x3e6c3e586f30dfe 0xacc14b82b7031e 0x1745f48c028e1b 0x3cd44e987971276) (w 0x18e414a86950e1a 0x3e6c15b82b3031e 0x3df4265470d8612 0x1c3e24782970de2)))) (q (q (q (w 0x6c42b38aa70b55 0x1d8449d879d0f6e 0x7741f847858f36 0x1e243cf839b0b56) (w 0x7840ee823a8f87 0x16340d885aa965f 0x2cbc1f8839b0efe 0x1f0c3bd8755069e)) (q (w 0x10c421d84390ac6 0x1a3c7d486410f0a 0xad4159818b060a 0x14bc386852b0e1e) (w 0x123c2598cb10962 0x95c12a84668e1b 0x1e940d783f103ce 0x1d8449d83bb00ba))) (q (q (w 0x62c14a8f3513a6 0x3ea426541af98c6 0x1c340d782b308cf 0x32c4258852f0a56) (w 0x3dd20d7c48f0966 0xa54186822b1f06 0xadc0f281e90c7a 0x40c78017056a)) (q (w 0x12cc658852f035e 0x132a0d7c48f0962 0x1a6420a86f11f3e 0x1d041558639095a) (w 0x123c1568c630dea 0x3ed2155c0e301d6 0x123c63186f71e6a 0x12bc34cc0e301d6))))) (q (q (q (q (w 0x6bc24782ad0556 0x1a6c20a86ae8557 0x2ed45f48f4b1b12 0x1902357c7d50612) (w 0x3f9c722870d8a26 0x1c3e24780e30996 0x39ba3c2c6631535 0x132c15783051f76)) (q (w 0xe6c1fd83fd1faa 0x1e2479586af0e1e 0x38c0758d690dfa 0x6bc256848f0556) (w 0x1f0e79a8dd68e1f 0x3d2c7e98a9b891e 0x1c3c63182af1336 0x2940d7848f095a))) (q (q (w 0x27b42ee4b2f816e 0x1e5c1dd805d0fa6 0x155c34d841513a6 0x62c1578b2f0ab6) (w 0x3ac256870f18c6 0x123c05b80a5035e 0x35a479a84008e1f 0x1741f74b2f891e)) (q (w 0xf0c58b4c038776 0x1a543ce85dd036e 0x1edc2b386730c82 0x3ed43cb87610fa6) (w 0x14bc284852b091e 0x62c1578b2f1e6a 0x12bc284852f0d32 0x2940d782ab0e1e)))) (q (q (q (w 0x14ac23341af891e 0x12c42598cb10566 0xaae24782931f9a 0x6b44e3822d0171) (w 0xa4c0c580931b06 0xac2049c6f30e16 0x190433b80930d1e 0x3f440b88aab0f3e)) (q (w 0x10c421d843907d6 0x12b42978fb5086a 0x1bdc37e8d690a56 0xaac07186f30e52) (w 0x3f3424782931b1a 0x6d41578fc68127 0x248c320879f1e96 0x38c37b86fd0a26))) (q (q (w 0xaac6b48f2b1f9a 0x2e624782931b1a 0xc141308fcb0ea5 0x362434d816d055e) (w 0x159c20684150aea 0x5c63e082930802 0x62c0f083ff0d35 0xffe1fd82930562)) (q (w 0x6b44e3822d03c5 0xffc157830d0ea6 0x2aac3cf86410cee 0x10c421c839b07e2) (w 0x2e40b883fb086a 0x1ca404984af0d5e 0x1bdc3c487d51e56 0x38c6b486f30dfa)))))))) (q (q (q (q (q (q (q (w 0x3f3405280b70556 0x6bc24782931b1a 0x2bbc1f28f628127 0x2e61cd80a58996) (w 0x7a20b8c6db1071 0x1e1c39d41af841e 0x3cd46e889d28557 0x260458643ff8002)) (q (w 0x29221dca771466 0x132a052c73b0e8e 0x20d2233c48f1ede 0x29234cc67f1f1e) (w 0x6c1c983ff0f2e 0x6c4e980a5891e 0x20ac4b1880c8d5f 0x24c05b883d1052))) (q (q (w 0x1c3e35886408e17 0x248e32f86151b85 0x23bc45e8b17937a 0x22da6d5c67f0d4e) (w 0x19fc7f28dab11de 0x36ae2db88c891df 0x3cba477c8ef1186 0x2aac4778e4584d2)) (q (w 0x375c79cc4350872 0x2fec23c85849ec7 0x3d245f44bfb8306 0x5c0f4825f04d2) (w 0x10043ef86ff003a 0x2d342b183ff0f2e 0x3d267b183431d3e 0x244c4928b171101)))) (q (q (q (w 0x21fa7b1c83f162f 0x2aac7b188bb1226 0x3d8e6eb84350872 0x1c3e14d870f1699) (w 0x5ba580c94b1601 0x1ea438786ff072e 0x7927b3c563091e 0x377437f801d002e)) (q (w 0x22dc7cc88829edf 0x2c065808cad103e 0x3dbc656c1b51ecd 0x1e5c3b084010f1a) (w 0x3d8c2b1848f07fe 0x148465888291e92 0x123c25884b30826 0x3e346f14f49907a))) (q (q (w 0x16dc42f4f6384d2 0x3f9c7374f6790ba 0x4c1f94f758036 0x22240c28ada9efb) (w 0x2b6e7dc88251176 0x3e0e0c28a990711 0xd6415d864916d9 0x2db643f8cd30652)) (q (w 0x231a669c3291f05 0xe41064f998b6e 0x132a7d4c1b31f3f 0x1cd437a81b31f3e) (w 0x3eee04988289f3f 0xf1a7dfc2690c5d 0x3dbc3c58fc3836a 0xe6c39e877f1f52))))) (q (q (q (q (w 0x3ad27e2c3fd17e6 0x18bc0f48eb58baa 0x230c2c78dab04d2 0xf8c57783e50d32) (w 0x6c1c8848f1f8a 0x18f45dd86be8d33 0x6d455585a90be6 0x24c34c89fc9b57)) (q (w 0x3f1e1c983c68d33 0x377426581b51bae 0x1eec7cf8791000a 0x123c34c85670f6e) (w 0x102234cc01b0126 0x20d47e5c5490a72 0x3d2434c842d1e72 0x1a667dd80930e16))) (q (q (w 0x14847ae82691df5 0x3eec34c848f095e 0xb340d986fe8d33 0x6c1a18b4d1ee2) (w 0x3e3412f874a9e73 0x3d8c3028de30fae 0x381c14c81b3035a 0x3a7c1a182c9059a)) (q (w 0x3d242b18343169a 0x3d7434c883c9ebb 0x1a6605b80930e16 0x197c6e186130811) (w 0x207466988809ebb 0x2b6c5b685491eba 0x23be7dc8f6711de 0x23bc7d881af0c55)))) (q (q (q (w 0xa640d68de10e9e 0x1e7c3998641041a 0xf9437f86f70de6 0x144c7e283bb07c6) (w 0x1edc3eb85670a0e 0x21720d7c48f1f3e 0x2d04108865f066a 0x18ae56d88628423)) (q (w 0x6bc5a6833b0421 0x3743158fb90036 0x1c7e28f4c835f 0x6d41e18aef1bba) (w 0x132c00d848f035e 0x3f2c58b41af891e 0x10d46d588351052 0x3ee431581af085a))) (q (q (w 0x8145cc41af81ba 0xa6439b8baf04c2 0x36346318fa91e5a 0x3e7c3c68f751fce) (w 0x1e5a108c01b091e 0x1c3c3d487931f8e 0x15842478211000a 0x1cdc7d842618ac6)) (q (w 0x36347d48f2d0532 0x3dd47f3885d8f1a 0x218e00d848f1f3e 0x3ec43cb85db0c51) (w 0xd1c3d4879d0e9e 0x2d3438781ad0d66 0x123c13088631bba 0x3d240d785630ac2)))))) (q (q (q (q (q (w 0x20b4489882884c3 0x12bc29080dd0c56 0x1c2c05b8f49035e 0x24c3458699091e) (w 0x103c7be41af83b2 0x23be14c86408c57 0x1e4c3a987a10cf6 0xf1c5d782630f1a)) (q (w 0x39ba56dc0011f1a 0x217656d8f9f10ba 0x300c286862b1bc5 0x19041628e068c57) (w 0x1e843ef86710c0a 0x2ebc3c687931602 0x3e341e381e504a2 0x2b6e00080130032))) (q (q (w 0x1cdc5d782050e9d 0x318c7d48f2d0532 0x3e7c737878d1b1a 0x1584315885d15b6) (w 0x12bc29081af0ac6 0x3d2434c89fd091e 0x2dc049868b0e16 0x77410a485d83b2)) (q (w 0xc441e383f303be 0x103c3b787550f26 0xd1c3d48419082e 0x1c3c28682ed035a) (w 0x140658ddd169a 0x24c7a4869910ba 0x12bc0d785630ac2 0x27f4247868b0e16)))) (q (q (q (w 0x3bec42f421583b2 0x2b9c6ee81df17f6 0x112c42b862b07e6 0x1b7c680858509f6) (w 0x216c407885512d2 0x123c2578521042a 0x2dc049870b1e92 0x158c2b0868b0d32)) (q (w 0x132a0d7c1d9035e 0x1c2c24781af04c2 0x1a2c34c80b70126 0x2f546f141af83b2) (w 0x6d46ee8aa903bf 0x2dc0498f49035e 0x6be0ec868b0e16 0x189c317822f0c11))) (q (q (w 0x98600d8de2842b 0x123c26588630421 0x156c345870b0126 0x8460ec81af0aae) (w 0x1dec176cbbd0c81 0xc463c687950f42 0xe4c7d38fd71f55 0x132c0d68311078e)) (q (w 0x140658ddd169a 0x1a2c385848f0422 0x6bc2ab855d0ab6 0x2aa46f1421183b2) (w 0x6d404980b71bba 0x764345870b0036 0x349446442118422 0x2dbc6fe89131786))))) (q (q (q (q (w 0x2f5407643118d16 0xc4441444199bba 0x1064188c1b51bc2 0x1e5c3a887df0e22) (w 0x12bc290856d0a52 0x2dc049848f0422 0x15742ad868b0e16 0x8460ec81af0aae)) (q (w 0x2f8c3ef83111edd 0x15b4294879707fe 0x84425884b30a42 0x1a2c3858093091e) (w 0x6bc2ab855d0ab6 0xdbc796421183b2 0xb3420683930aea 0x9840d983ff0996))) (q (q (w 0x24c2478f9f0f1a 0x156c345870b016e 0x6bc10881d90aae 0x1902188c01b095a) (w 0x3eaa315c7a10f8a 0x18ac3c683c70726 0x32c5a684cb067a 0x1c2c2478311000a)) (q (w 0x155c2ae855b0d16 0xc4610881d9035e 0x1902315c2991f09 0x19f41bb87c5858a) (w 0x106442ec62b17d2 0x1e5c38d87a91c4e 0x12bc2b7852917c6 0x2dc049848f0622)))) (q (q (q (w 0x157410885570ab6 0x764345870b035e 0x389c42e8f6e8623 0x2f8c3cb83ff0f52) (w 0x12c4259856f0a52 0x1a2c385848f0622 0x7642ab855d0ab6 0x1002108c1af0422)) (q (w 0x12c425985291ede 0x6d46ee8aa903be 0x6bc2ad85570422 0x24c247868b0e16) (w 0x2d320d7c1d9016e 0x1bfc0d680cb05da 0x8463bd801b1ede 0x1004723879d07fe))) (q (q (w 0xbb62ab855d0ab6 0x36341088e090995 0x20f478286390c6a 0x156c0d7848f0726) (w 0xbb624782ed0aba 0x7cc5d9820b16a5 0x1e543b38749061e 0xc4626583c70f1a)) (q (w 0x1c5e38b87390329 0x1463180ed0416 0x3c1434d86770622 0x1c2c05286af082a) (w 0x24c05b848f05da 0x12b40ec85570ab6 0x83c0ca42ed8036 0xbb4698883c8623))))))) (q (q (q (q (q (q (w 0x1d32176c1af091e 0x1ce42c6864105c6 0x3b747a583110e66 0x6c38586af0a26) (w 0x24c79a8c63000a 0x3de239cc48f03b2 0x32c265864107ca 0x764049848f08ce)) (q (w 0x163432044678036 0x376c1cd80cb0efe 0x123c357851308ce 0x6c0ec870b0126) (w 0x119e2478f350e72 0x318c6f38f2d0995 0x1cd43c8816f0e73 0x27642b387b70f76))) (q (q (w 0xfec1fe8393082a 0x1c2c049848f08ce 0x5be00d84ad03b2 0x3cd43a8446785da) (w 0x1400080ed0e22 0x3e9c68f8dd68e9b 0x132c06584351caa 0x3cd43b047679bc6)) (q (w 0x4c00c8be10e82 0x18ba3b3c74d0ece 0x1ea6313860904ae 0x12bc284852f0ecd) (w 0x24c247870b08ce 0x119e17681d9016e 0xffc26583bb1f89 0x21760ec8093091e)))) (q (q (q (w 0x1dec1a882e10d2d 0x375c28986410f3e 0x27641098d5e90bf 0x6b442f85611336) (w 0x378c0658ddd169a 0x123c265843510ba 0xbb40ec80b70126 0x20f400d84ad08ce)) (q (w 0x1ce4108485d835e 0x1f0439a87a10f22 0x6c2b387b70f76 0x8444ec883c8423) (w 0xfec1fe8393082a 0x764049848f10ba 0x12b423382ed035e 0xe341218a248423))) (q (q (w 0x1ce636a81851f06 0x14246eb852f1079 0x1ad41318e488f23 0xa641628f8d1c16) (w 0x1f7c38786411bc6 0x1e5c3ce81b3035a 0x14bc7da871b0832 0x24c2478f2b0ce6)) (q (w 0x1c3e0ec8509016e 0xbb40d78791107a 0x123c2338211095e 0x23ba108c48f1e6a) (w 0x2bbc4e942ed8cee 0x3d0c6f144678036 0x1e460ec80b70126 0x203242ec2ff1e95))))) (q (q (q (q (w 0x2b3c648485f921e 0x218e14f866306ba 0x1afa477c327173d 0x20aa39cca990e72) (w 0x23bc40849699f12 0x2dc414882d12d2 0x23be06e81d90126 0x76404980b703bd)) (q (w 0x8440da8ddd1552 0x1e3c65641df91de 0x9441c242119ede 0x14bc65887c291df) (w 0x123c54cc4b11b42 0x270472a4aa983be 0x270624783ff1fce 0x2aa60d78aa91079))) (q (q (w 0x25a641489691019 0x3ed43cb83ff0421 0x158c2b0848f1e56 0x12cc4b482118a5e) (w 0x24c05b848f11fa 0x764554882d03be 0x25a47a4870a92d3 0x24c0ef8aa90aba)) (q (w 0x6c479641df83b2 0x1c0c3a5878b12d3 0x7a403884cb0e0a 0x79a554cc6303c6) (w 0x1403884cb12d2 0x1bec383871901da 0x654399873b0f16 0x5ac18583711552)))) (q (q (q (w 0x103420a85750d36 0x24c05b86af014a 0x14ac5da85570ab6 0x34c400d81df03b2) (w 0x3c3c3c840a5891e 0xb340d982608e0f 0xc4434d4261969a 0x2fa41f2830b03d2)) (q (w 0x1e5c4e9893b0e6e 0x2ed42ab855b1c8e 0x15d41b6869a92d3 0xd044b4840d082a) (w 0x6c05284cb04c2 0x24c247852b1a62 0x2960ef81d9016e 0x1d2c0ca81b103c5))) (q (q (w 0x1cd45f4869b0616 0x375c3db87bd082a 0x294049816f0ace 0x77c257801b176a) (w 0x3b24b4c48f03b2 0x1c5e0028c630e2e 0x1d54188825303c5 0x19045f985a10e7a)) (q (w 0x32c6ff84cb15de 0x1e441fe85131dba 0x294049816f12d2 0x77c257801b176a) (w 0x123c79a848f03b2 0x14240528a9a82df 0x5be0b789698a5e 0x1eec3ce870d0acd)))))) (q (q (q (q (q (w 0x37740d681f90e9e 0x10d438b8de30196 0x10546eb470d8996 0x1c341858f4b0d36) (w 0x10d43838bb5014a 0x24c257801b0996 0x123c0ef816f016e 0x78a0b7c96903b2)) (q (w 0x99c18589f51b02 0x1c41a2833f1e02 0x16842ce820d164a 0x32c2658aef0c82) (w 0x158c3cb874d0f22 0x2943398f050ece 0x1cf424780930ac2 0x2dc0b78f2b0e12))) (q (q (w 0x3d6a038c1d903be 0x3e34129825f04d2 0x123c35784af00e2 0x158c2b080a50126) (w 0x77c0b786731e0a 0x1c3c257407183b2 0x158c0388f391d3e 0x1c60ef848f02de)) (q (w 0x132a052c48f1532 0x12cc1ff8da11b46 0x1c465884b10a5e 0x2e20b7c48f03be) (w 0x1e6c39e87490f06 0x5bc05285631e56 0x32c4259809307fe 0x123c03884b10a5e)))) (q (q (q (w 0xd043a940a583b2 0x12cc10887c28173 0x12c42978da11962 0x1c603880a5091e) (w 0x274c4e080cb1f55 0x98419e84cb0aba 0x123c25884af0036 0x24c34c85570ab6)) (q (w 0x764038870b016e 0x16ec44b40a583be 0x1c1c46080a50726 0x123c25884af0036) (w 0x1c40d781d90e16 0x23046fe8f98814b 0x1e5c3ef81b51bc2 0x12cc1ff8f6e82df))) (q (q (w 0x2f8c38d816f0832 0x155c052856d0a52 0x1c2c34c855b0aba 0x123c0d781df00e2) (w 0x1c60ec80b70126 0x24e11a82311649 0x375a052caf71c99 0x245c64d40b79abe)) (q (w 0x3eba0b7c29f0d92 0x3a425841af89f6 0xe2413a8aa083bf 0x8461ae86d5071a) (w 0x35a4130c2931b19 0x9f45128c7e87ff 0x38aa20ccd9f04ea 0x1a6a2cec5751b5a))))) (q (q (q (q (w 0x67417f82bd15b2 0x37468446999986 0x12bc1c886988d5f 0xc943248bf48e0f) (w 0x1c2e0ce8cc3057a 0x1c3647e86af1f2d 0xd62387ce931019 0x1c5e1c4838f04fa)) (q (w 0x1c3647e870d0e1d 0xfc23a6c071104d 0x3f9c0b6805780ae 0x35fc4e987311ad2) (w 0x1d9e071801b1e82 0x192432785d51ee5 0x2b8c15e859906fe 0x15c420c819d1986))) (q (q (w 0xe4400d859d02c6 0x123c2ad8557095e 0x61439c437f81ba 0x1c1c45c47398daa) (w 0x37439c848f06fe 0xdfc385883886ff 0x362451b437f81ba 0xd4c14982610e0f)) (q (w 0x5dc1c7838d05fe 0x123c414883d01c6 0x20e4369828900e2 0x1c2e386874d06fe) (w 0x28dc6fd83050e9d 0xa4c13089c70dee 0x2ecc1c2833b06a6 0x1c441e876704a2)))) (q (q (q (w 0x6c2ce8163024e 0x1ce6071848f095e 0x24ec398825d02d9 0x2ecc33b84150802) (w 0x16743b386970d36 0x97624784af0036 0x35a451b82051afd 0x123c14982610562)) (q (w 0x20f2398c0e300e2 0x49c39c82ff04ba 0x6c2ce85711052 0x123c2ad8557095e) (w 0x1c2c386874d06fe 0x1c5c36a883484bb 0x144c20a87c286ff 0xbfc25786970d36))) (q (q (w 0x5dc41e848f06fe 0x976386874d04ba 0x20fa1bfcd891275 0x97641688fd04ba) (w 0x1c2e3318965164d 0x1c361fd83fd0acd 0x20340748cfd1051 0x97447e8f9701ba)) (q (w 0xd64496838c8e73 0x1c5c196831d0ecf 0x37447e431d8d96 0x1d340bb831c865b) (w 0x24b23c8c25d0e72 0x260c1c4815b05ee 0x3ee406e832f0a9a 0x24b248bc8bb030a)))))))))) (q (q (q (q (w 0x27067c089699ab2 0x214453a89170961 0x1c424787390f22 0x167c315425d84ba) (w 0x97612e882c8b3f 0x18ae32482a10fc5 0xffa39cc0e91021 0x2ebc1bb43ff891e)) (q (w 0x1d4a3f1c3410f23 0xa4c38349179956 0x1c1e184826101c6 0x245a54cc70f11f9) (w 0x70248bc7e3176a 0x2d346ee834108ce 0x1c543a180ed000a 0x6c2ab855b1c8e))) (q (q (w 0x2aa604a803288cf 0x391c1588d8919a9 0x1a6c34b84150c72 0xc2434d4acf8612) (w 0x2b6e429887515b3 0x3c1434d836d11e5 0x1bfc01c84ca9603 0x123c0b480e1025e)) (q (w 0x3ddc34c8822962f 0x20325a9c391081a 0x156c5a98401162e 0x12bc00d80dd0aae) (w 0x1d3412e88fd091e 0x1c4233882a962f 0x97447e848f095e 0x119e58b81270552)))) (q (q (q (w 0x2c0234cc69910e9 0x2c0624784af082a 0x2c0458bc5cb112d 0x10341c985750d32) (w 0xe4447e80dd08ce 0x1d34247825d095e 0x23f406e874d1aaa 0x2d4e31c82b088cf)) (q (w 0x3dd41a0833d0f55 0x1eae26588f90596 0x119c4148acf1079 0x123c257801b00e2) (w 0x1eaa233c25d11fa 0x1eae14980e3091e 0xffc6bf83710e61 0x2b3e0b5880a8e63))) (q (w 0x2db624784670f85 0x37434b82ff1985 0x2db42898f9711fa 0x1a644214b6d907a) (w 0xe4447e80dd00e2 0x5b7c48f095e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,66498889919009148279898245),(22,810742502202318997),(24,108312969494662),(43,360328107061813255),(56,66526292647977),(62,7969898763983680381063),(64,92918531629193),(73,69827377356839),(82,77078245480455590257221804),(91,29017540436006924517302316),(92,14905261980171605827628),(120,3099287203109908037636),(164,137453719216275),(183,9408979012007419633845),(184,141304224555120),(193,123705863905296),(215,9445872500153563480217),(234,105014636109975),(239,414377900465627161),(252,220455974060076),(262,10773132748769539981316),(264,9408852893623184072864),(266,110621361583211282659147854),(267,8855301943827497287845),(269,9445872497403912134830),(281,30239925592079),(302,4649124492713092882496),(304,391858251249393671),(334,2804224892711754342406),(341,2662693),(360,1153060609606951100),(361,104465886920854),(365,12148121733),(371,15053115177380266631218),(372,441403896880578610),(373,155037179830299),(374,563003834994483255),(377,9298023808193998979227),(380,1108009767241474203),(381,1153061708849701019),(392,1315111018065862660),(398,1148557006153785504),(401,16980091054),(406,81919790997589),(412,77078097870476401913946246),(421,787368252881775604444546121774),(423,1432213955031851062),(425,106115690905654),(427,9445602263833748177041),(428,140200686117036),(445,1148557006153900192),(447,2535529008627396288674104045092910),(449,65289853454961072554352700),(466,990909029500002437),(511,15089828512194930057237),(512,224306412503116),(524,9445881489759290073248),(533,138554573168781),(535,56631426162767),(541,9408663735841429069972),(563,76166975760217100214001749),(570,132505782591689),(575,9445818456959310553289),(580,1080987069898621072),(581,68725181653069),(588,14351972260597132320786),(594,118207768879236),(605,7859263343236157448361),(616,118761685827734),(619,1013428127551529110),(646,4575224926977527496780),(647,3542193743102302847003),(710,26106183779),(714,972894631594598548),(718,2292152473388874769597962473701380),(719,33551491892913852274630695),(789,77380661434330130108817587),(830,14905536733288342437946),(844,623981023880422862660215472182),(855,106115020169237),(863,140754603065534),(864,963869838073323654),(888,2804229396311381688324),(889,213856219611140),(890,216055242866692),(891,218254266122244),(892,414377898519330836),(893,213858904293420),(894,222652312633348),(895,224851335888900),(896,7748447747163028619411),(899,20771053631250106002682759470681227285),(900,3350793),(901,1153061708514123948),(902,192422991364173),(903,98966247743509),(905,3219733),(906,3252501),(907,9445881489759759835296),(908,3318037),(909,3350805),(910,3186971),(911,2875675),(914,3318043),(915,3350811),(919,3318049),(920,11053866256463184244179676343832077943327741452309),(922,3219749),(923,3252517),(924,6715299436706505596949),(926,3350821),(927,3186983),(929,3252519),(930,3285287),(932,3350823),(933,216057927548972),(934,92367097618517),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(943,3350833),(944,216060075294796),(945,1148557009374462006),(947,77380661164110853260517536),(949,27204041044134937409822740),(951,3350845),(952,3187007),(955,4648863265240792809516),(957,3350847),(958,1040435979809554582),(960,3219781),(961,3252549),(962,1153061709118185655),(963,3318085),(965,3187015),(967,3252551),(968,292768064330915872),(969,3318087),(971,222657145061452),(972,1801487135586017298),(973,217709342736460),(974,26643054691),(975,27381252195),(976,26374619235),(977,33853465129440271045066768),(979,3318097),(980,906210194089666827543739220009),(981,171517268507885674790084237436839776133126),(985,3318109),(990,3318111),(991,18135842856281024290144260),(993,4649011901622896967756),(994,4501446951832817950759),(995,3219821),(996,3285359),(997,18135842856281025699545094),(999,9445872513899875238061),(1000,3285357),(1005,99517144924307),(1006,1148518522240204950),(1009,35737819275296),(1010,14647106647829904506884),(1011,508942496181780497),(1012,824242854582960260),(1013,824258248953725061),(1014,9445881489758954578080),(1015,1139543209829392544),(1018,756683907134595081),(1068,84122639433780),(1070,103912238178389),(1071,106113677393944),(1073,633902377621486702610177392800),(1128,689131017068421254),(1129,1107989974220185750),(1130,103366241099909),(1131,563009333223923780),(1132,110511187443849),(1133,108313439240333),(1134,382838957635182617),(1135,382838957366747161),(1136,106115020243097),(1137,1148536666665402566),(1138,56629546901542),(1139,46732801212441),(1140,2576009637332894140240437096529924),(1141,572024230469492798),(1142,140754603065555),(1143,869299194304921649),(1144,8117549265121833009292),(1145,8254898231),(1146,117107988676740),(1147,77380587570808037050065044),(1148,4161200181),(1149,1153061709319864540),(1150,50583374045204),(1151,1148536666665402518),(1152,7969952822025367224453),(1153,968391031363379333),(1154,1148557007965921468),(1155,8302025742199402438809),(1156,1157562001888608320),(1157,1153061707104354416),(1158,192970331111500),(1159,106113677860960),(1160,1153061709319733436),(1161,1148557007965921461),(1162,9408852908468805836960),(1163,14905532212092636422176),(1164,977365238222061640),(1165,977365238222078024),(1166,105557948629032),(1167,1040449724912705683),(1168,119307280056392),(1169,1148557008704381103),(1170,1148557008301686972),(1171,10805780544),(1172,10268876852),(1173,135802303979668),(1174,106115355779241),(1175,8117540287063462060180),(1176,30240126828564),(1177,1139548159443697773),(1178,626473224678613065226743316512),(1179,1153060609002799292),(1180,9371635122109512581172),(1181,3320765255823988736044),(1182,136904298913985),(1183,140754200232119),(1184,12617949331),(1185,117110606307475),(1186,117110136283270),(1187,968384434159108228),(1188,846776247359185044),(1189,9445872513898734166197),(1190,990910679707459732),(1191,1148522370866495638),(1192,855784545856962695),(1193,1153060609606779061),(1194,31131979875570177766735876),(1195,105007722922016),(1196,1139529467276443796),(1197,14832804046),(1198,105015844151461),(1199,972894631259349139),(1200,9076622334266440728708),(1201,139100503318681),(1202,140200551833772),(1203,66498779297106896220397716),(1204,106115020234921),(1205,10805780576),(1206,8302007694811517321352),(1207,9076770979994393690262),(1208,1139534415481462938),(1209,1148518522240155798),(1210,16980353230),(1211,46733808001044),(1212,140204444418241),(1213,1153060609606820021),(1214,972883634532065416),(1215,968374537145335958),(1216,100615582834820),(1217,1153060605781213337),(1218,119861063303365),(1219,130306960736462),(1220,972894631259349140),(1221,972894631594893460),(1222,959350843269759108),(1223,117108257235078),(1224,64987179116064012466552977),(1225,508942496181854240),(1226,6493974569610265034885),(1227,88515048603696),(1228,972894631594459269),(1229,69827377725500),(1230,571992890495336480),(1231,571992890495352870),(1232,869298093920936096),(1233,84122639843460),(1234,10268876934),(1235,572025878327337013),(1236,972865490711019653),(1237,45633759518740),(1238,83023128215684),(1239,201766424133708),(1240,33854018585810625662386222),(1241,1153061709319946478),(1242,900803498021822473),(1243,3320765255821304053764),(1244,2140029502323630850052),(1245,3320792278522472734724),(1246,139100905971886),(1247,959382182504931349),(1248,9335065917328211648672),(1249,32989040255012),(1250,100617461989524),(1251,34088551882790),(1252,7674768860557446594696),(1253,13825794191),(1254,12147925126),(1255,9224412492627606724791),(1256,14462535618802949210158),(1257,3320765255824928448516),(1258,990909025942659141),(1259,139100503318661),(1260,69827377856604),(1261,54431530385428),(1262,9335160511064878760114),(1263,1153054008711504032),(1264,4612100396326712680473),(1265,508960090381426720),(1266,140204578291884),(1267,562985691106377760),(1268,4612122903328927907865),(1269,508942494772543496),(1270,508960089106333704),(1271,4169401049959085973529),(1272,4990007617582793154327145496256537),(1273,3691421734),(1274,563017031214440493),(1275,38388007008284184792236081),(1276,130300517498972),(1277,1153027620096827559),(1278,5839167558),(1279,201764276387884),(1280,563017029805252677),(1281,4132561606655657492524),(1282,4132561614353581309996),(1283,103366375415972),(1284,103366240927878),(1285,382836208453320729),(1286,7121298999746523037841),(1287,103366375415981),(1288,436899746289025041),(1289,414377898519330841),(1290,67623992074260),(1291,32989040254996),(1292,562985691240636436),(1293,508960089106333764),(1294,495452588020785190),(1295,563009333223923732),(1296,328801260268757017),(1297,88512363921416),(1298,106115557138606),(1299,12685058222),(1300,68725651431484),(1301,563000536661000252),(1302,851279296895164548),(1303,382843355278901268),(1304,103366375415941),(1305,99517749108884),(1306,1747420847360221188),(1307,18135842874295424141901830),(1308,105559626096665),(1309,900799097895395409),(1310,8117414157133011886213),(1311,47834460266516),(1312,1139548159443697837),(1313,108307600261140),(1314,436895898602676292),(1315,9445881522749001547966),(1316,238708374114467845),(1317,972894631594459229),(1318,972894631594008597),(1319,139103053717710),(1320,117112149426308),(1321,5570486310),(1322,47833453879334),(1323,563000534983155732),(1324,1107989974219931699),(1325,990910679572709509),(1326,1013430876733325513),(1327,66498779337643682792120370),(1328,9224480046622218576019),(1329,936832844864536709),(1330,1135039063399170237),(1331,33854018585804027250196524),(1332,972895731307700377),(1333,563017031214342189),(1334,567503036843933772),(1335,8301940149613870915732),(1336,79171347292193),(1337,292766963879641105),(1338,17046446167),(1339,99517748904069),(1340,1153045213624377377),(1341,77380587593326033843429396),(1342,972895731307806868),(1343,328789163828887577),(1344,60480052453446),(1345,572019281995890736),(1346,9445881489759289999505),(1347,508946894765105169),(1348,1153058410315129045),(1349,106115691372716),(1350,117657945956485),(1351,77077544414117043620905126),(1352,633897844481704544924962390160),(1353,1108005919353659590),(1354,972895730301067411),(1355,118209782145156),(1356,810731501985128533),(1357,4649011901622896992332),(1358,9408965501208202059959),(1359,1837535725022232626),(1360,12953559214),(1361,1153045212618424494),(1362,1107994922022486151),(1363,38387490413869084560539692),(1364,7231862348606625349765),(1365,495452588557656105),(1366,972869339471618183),(1367,7969808689242353901701),(1368,1148550409084117152),(1369,1153027619761291424),(1370,67627347927110),(1371,77380587521266241387438240),(1372,9445818456959042052256),(1373,1153045214363582624),(1374,609136019573621941037767655577),(1375,972888031169290373),(1376,9076870067985173766183),(1377,9076838540034976899143),(1378,972865490711134341),(1379,972894630654935133),(1380,103366241058969),(1381,508946894630887441),(1382,508946894631018513),(1383,9371594577066536214561),(1384,1040432131183132807),(1385,1148524020133937318),(1386,1108009217821417622),(1387,103366240837765),(1388,563009333223759925),(1389,76169042061271781012414518),(1390,968391031027835033),(1391,124807187701924),(1392,108307264643080),(1393,124806717800596),(1394,1148541612991111321),(1395,360328106927792145),(1396,7969961814378463568020),(1397,869299744128032949),(1398,9372026932528314458153),(1399,56630687973449),(1400,68009493737162027396350088),(1401,495452589698654246),(1402,76775866208404963610247316),(1403,1108016912255041711),(1404,9445881522745175892149),(1405,1107986125795221654),(1406,4685981958109867147281),(1407,1040435979809628310),(1408,309512818325312522325147967521),(1409,117659959222405),(1410,100616455241791),(1411,572019282331623472),(1412,1148555360443285615),(1413,1080943079768596521),(1414,1148518522441531542),(1415,9445872497403912102053),(1416,1121520016770474167),(1417,6494006103054195196039),(1418,1121500773102297223),(1419,138549807513672),(1420,8855337958878606925848),(1421,9335065929974743187604),(1422,139101174472878),(1423,131400163344446),(1424,7969952822021810364549),(1425,8855301925678172479529),(1426,69827377872958),(1427,9445881518900374913196),(1428,309519165997544756919897989124),(1429,959382182840967316),(1430,138004548583588),(1431,27204041057645735218159622),(1432,1121500773102297238),(1433,6936791013411460145173),(1434,4169401060404647960601),(1435,7047444454062500708488),(1436,103366241173637),(1437,3136320334185749331972),(1438,508960089106317320),(1439,382843355748802580),(1440,1153061709319946430),(1441,106115355779217),(1442,1837530776884428881),(1443,1153061709118619759),(1444,508942496047636512),(1445,4575283472122610548780),(1446,4161200147),(1447,10804731924),(1448,53332421550148),(1449,67623992074276),(1450,77380661434356521609388238),(1451,5570543671),(1452,846776247694557221),(1453,1153060607593251003),(1454,4575080794195117850668),(1455,4575067281746565644332),(1456,382828510462550021),(1457,463924642386993193),(1458,1139529467276443829),(1459,9408812373322977894601),(1460,30239925542919),(1461,7674750854956036792453),(1462,5111615400358272524342842538762316),(1463,623976792602890464997751300150),(1464,572019281996038214),(1465,508960090381459488),(1466,83418980840614721986035716),(1467,40134926139417),(1468,572019282331623504),(1469,12953329680),(1470,563003285440167968),(1471,2361457992901419450412),(1472,37782916774043436552929324),(1473,5111781310923520682971924109066400),(1474,175375997321260),(1475,4648867771589467684908),(1476,4648867771589669011500),(1477,990910679573217301),(1478,9445602263833278414911),(1479,68725651243067),(1480,508966136890007569),(1481,1148555359906619582),(1482,69827176046639),(1483,167679415926828),(1484,33852284393686771224117264),(1485,2576143337577404545406726624821264),(1486,127008023158985),(1487,103366375415956),(1488,1108003720128962710),(1489,1148557009711145198),(1490,1567320846489067599),(1491,1148557009375387838),(1492,1139542110049312935),(1493,1148550409084133557),(1494,463909248687333417),(1495,3691388975),(1496,247725470584791078),(1497,68725651152941),(1498,68725651284027),(1499,56631426146377),(1500,6913015887),(1501,105007051849766),(1503,77380587498746592842129556),(1504,77380587498735597255950484),(1505,1157494381789184064),(1506,1153061708514517182),(1507,990910129817288852),(1508,103908211408928),(1509,360328107062009881),(1510,572025876515348512),(1511,436892599463755784),(1512,328785314934104084),(1513,22542136057863),(1514,22542538678277),(1515,968378385771700374),(1516,77077913200375332196450464),(1517,990910129817288885),(1518,69826370846779),(1519,1148557009375125685),(1520,88859811120683203371794438),(1521,1837521980522930254),(1522,4132561614353581310013),(1523,68725651497020),(1524,1819489987478298665),(1525,1148557009375109293),(1526,1148553160883462334),(1527,972895731106373764),(1528,7969961829224622252167),(1530,1148553161084510380),(1531,117110941868213),(1532,463901000940683272),(1534,116004651442244),(1535,7969961796233165856806),(1536,1153060609002537147),(1538,222659628245068),(1539,217711825920076),(1540,1576329145054052430),(1541,1121517267924459668),(1542,1148557009912430780),(1543,906210194089666827543604756526),(1544,132504104681649),(1545,138000857333908),(1546,9297978721614351212598),(1547,106115020128404),(1548,981902929958609095),(1549,562985690770808864),(1550,1040450275608436886),(1551,463901001410486308),(1552,77380661420849021933371598),(1553,7969916788280344584325),(1554,972895730301067399),(1555,972895730502393991),(1556,1040450275608019076),(1557,8117490733720645304465),(1558,117110136520878),(1559,15053002578593220976646),(1560,13221093449),(1561,53331616145476),(1562,364831706756415513),(1563,12027664488512367419431),(1564,1643855650264489988),(1565,33853944681730844303654916),(1566,463906499438460975),(1567,56628540227591),(1568,255033179546539802133392408580),(1569,7674638256168252850309),(1570,9076653868811560542377),(1571,631423775983775994486872047654),(1572,563017030878896181),(1573,1076486768202145926),(1574,131405062922374),(1575,123709890928846),(1576,119859250946199),(1577,140754200223897),(1578,571992890830938144),(1579,9445746394416597770400),(1580,1139547611433017560),(1581,140204444491929),(1582,905307647540011140),(1583,9335065917328211574932),(1584,9445881522748464226476),(1586,1139547610023387289),(1587,9335065929974743072916),(1588,74356907723996135383269511),(1589,9076770979996205768857),(1590,9408979019154983493822),(1591,7969808679346279424133),(1592,972865490711093381),(1593,1139547611432943809),(1594,7969961822626344386713),(1595,124255820685381),(1596,1108004270018576531),(1597,1121515068900688019),(1598,508963389319012425),(1599,9445881489759759859872),(1600,6235720156976914792583),(1601,972865490711117959),(1602,140754468642997),(1603,76472675617387814373859476),(1604,720660063086321797),(1605,117110136520837),(1606,7969961830873688367239),(1607,990909029500231833),(1609,140204712829121),(1610,91819355553924),(1611,161084493905996),(1612,120960709206217),(1613,1153061704621768876),(1614,12148162693),(1615,1013430876733251732),(1616,1013430876867567764),(1617,1035925232349929606),(1618,9445872506202488479932),(1619,6678523090530460147794),(1620,12282405037),(1621,563000535318634528),(1623,9445818456958974894240),(1624,6107602964),(1625,77378373745324965554774164),(1626,9187491979584291217568),(1627,990910679573217413),(1628,887312492832915590),(1629,53330676228116),(1630,9335178538107838931125),(1631,990910679573143685),(1632,9408924968811890999441),(1633,103366241099924),(1634,66498963782546636447826053),(1635,1153061708514320574),(1636,8523368657784919343254),(1637,1153060608667254977),(1638,1153060609002799297),(1639,1153060609606779073),(1640,140204712886465),(1643,5608377720136916172824),(1644,1139548159443837116),(1645,9445746394416597434513),(1646,136903627808918),(1647,1153060607593390268),(1648,972894631594926228),(1649,9408879927867479834831),(1650,436884902143926289),(1651,131398552535110),(1652,549493036112338997),(1653,1153045214430625985),(1654,4686022496006085025847),(1655,8302007727800557535380),(1656,1108004270019068039),(1657,136903627808903),(1658,40134322102289),(1659,77380661420850671200813262),(1660,1139529467276443801),(1661,139102651064473),(1663,138003206561927),(1665,123709353959572),(1666,8302025743848334500000),(1667,572025879736934462),(1668,106115020169364),(1669,990910679572709523),(1670,1148557009375518910),(1671,117111478493331),(1672,9335178524913699397813),(1673,571992890830938160),(1674,1148538865957093530),(1675,9076770979996205465732),(1676,65289669010057028514816133),(1677,69823350890546),(1678,69823350890549),(1680,1108005919353659527),(1681,508967236401635369),(1683,9334872255943473496118),(1684,6936696432327499325573),(1685,972894631594500229),(1686,609136020532996765652872659078),(1687,990898033041555609),(1689,990910129817165977),(1690,1108005919353659542),(1691,76473782453557429774450736),(1692,140204712665271),(1693,1139543211977179324),(1694,7932955736241568268438),(1695,140204713058524),(1696,91816133935174),(1697,140204713124056),(1698,1148524020133838998),(1699,9335065929974743187652),(1700,959366238378950809),(1701,65289927183388373549236359),(1702,1139548160517439581),(1703,8301940149613870915734),(1704,30829748465705265861550086),(1705,98967322140813),(1706,100617462030484),(1707,1013422626436186257),(1708,106115422920873),(1709,1040435979809603750),(1710,224307687694414),(1711,38386715538020300621275180),(1712,88859848212345678522023942),(1713,4612235519709502054470),(1714,117110270763172),(1715,83569393803297),(1716,1842018980395655174),(1717,563003285440069692),(1718,959366236768223379),(1719,123709689569481),(1720,9445872513898734149806),(1721,309521884936805635531355602950),(1722,1148538315999994054),(1723,563017029805056045),(1724,5030592243528567605032049909596305),(1725,1013428126947401881),(1726,1017926228882333860),(1727,123314603001751481291939888),(1729,143617669132005410185003810820),(1730,131957436235919),(1731,563000534983090213),(1732,563000534513369133),(1733,77380513828852892863684768),(1735,121504558719036),(1736,184665178586120209),(1737,118211795820692),(1738,563012080190726176),(1739,9335178463332792803345),(1740,490936345016475718),(1741,140754602672239),(1742,77078097870491797090189462),(1746,6752269527285920596103),(1747,2555742085427971425037309714677764),(1748,1139548160853287132),(1749,9445881440273816805417),(1750,508960089911697440),(1751,1148557009979580604),(1752,1153060609606721724),(1753,2576009637333004807194080471728132),(1754,4612122914324513988628),(1755,9445818456958974501009),(1756,1139534415213011092),(1757,1013428677710069908),(1758,139104395993269),(1759,459421591710056492),(1760,463893304023654407),(1761,1148557009711120609),(1762,40134926082068),(1763,5839044627),(1764,56630687899667),(1765,33539064520742),(1766,463901001477644326),(1767,495452590436966473),(1768,47834259333127),(1769,54432000286740),(1770,255042852133805447216663412740),(1771,567506335647252556),(1772,1148538315932745878),(1773,2535511675048994654128691340165124),(1774,3691298835),(1775,563017029335531597),(1776,13503584176538181550119),(1777,1918569481602930360324),(1778,47834058006536),(1780,1747425245675167748),(1781,7969961813278951940243),(1782,8301994206003068993669),(1783,17047404641),(1784,1080973868241920017),(1785,2535581007851702181247616450461702),(1786,1139548160517742780),(1787,1148536116573946006),(1788,1153054010859167904),(1789,62127776063527),(1790,37480869867659605177909324),(1791,563017029805154349),(1792,118761685573767),(1793,118761685328007),(1794,1040451924943102153),(1795,69826370846775),(1797,4685864849675141890092),(1798,123709689569425),(1799,1022438075987951764),(1800,1121515609998917656),(1801,7896107245602079424593),(1802,30829305680793252013326340),(1803,191870819483724),(1804,463924642588205063),(1805,8117549280517546090629),(1806,21761550277852453192908804),(1807,21762140573662811898560516),(1808,17531416839961858464342022),(1809,1139547611433017559),(1810,508967237542551600),(1812,436896997912944708),(1814,9445602264933595480209),(1815,60480052158502),(1816,60480052191273),(1817,140204712665279),(1818,572013781216305199),(1819,118761685704851),(1820,77379554481079565961142425),(1821,7969961801733610045575),(1822,968389931113570457),(1823,3542193746401240399948),(1824,477901076598062975933941399685),(1825,69826572550223),(1826,62127709102121),(1827,217709812572236),(1828,13503521126143398363185),(1829,99517748945029),(1830,9408965512754617573548),(1831,222854899623056136557652131844),(1832,8117526769666905809044),(1833,9076870067985174806567),(1835,459421593857802316),(1836,9076766458802244731033),(1837,463904850171043881),(1838,46732801155080),(1839,29017540449518823783596048),(1840,309519165997544756920166334510),(1841,463901001410486280),(1842,14905532195049400811564),(1843,7969952794534355206277),(1844,463918595744276548),(1845,216195324652494865),(1846,887253111956381721),(1847,30830486416546749686530052),(1848,954875284611965077),(1849,549493036447842323),(1850,1787996129121157170),(1851,720660063086248069),(1852,7969961814378463568008),(1853,7969682573058617966726),(1854,1153045213960863904),(1855,47833453936695),(1856,9335065929974877429893),(1857,222852783929048802568889098284),(1858,1842007985816510510),(1859,4612122914324849532953),(1860,4685909885668730912772),(1861,436884902143983641),(1862,4685936903971114770473),(1863,179771359150084),(1864,238717171281231877),(1866,161082346160172),(1867,68726725238869),(1868,135802303979684),(1869,56629010030633),(1870,328789163828871193),(1871,572013781887410217),(1872,1035941177416278183),(1873,279808000370424894123485380652),(1874,2398315446753254703125),(1875,69827377856572),(1876,4686036006804967137335),(1877,382843355748802585),(1878,972894630453649558),(1879,7969714099905612619911),(1880,116004651442196),(1881,17114986961677228093904426061900455940),(1882,124257968168997),(1883,222852783928994738480156295172),(1884,68723436593188),(1885,14647174208971610841094),(1886,34088820334630),(1887,38386604857555855343665156),(1888,68725584339012),(1889,46730922057736),(1890,436891499951816712),(1891,69826370871355),(1892,1107989974220161063),(1893,1824010629938421776),(1894,2324505951910792208401),(1895,29017540436006924584230928),(1896,6815127335798129937043953392230409),(1897,360328106927792153),(1898,8302025743848065728657),(1899,283753167957860360),(1900,143617668984422448746939432964),(1901,508942496182009897),(1902,8389492827),(1903,68726724976693),(1904,309517654139239919536151314476),(1905,1639378441399312428),(1906,14610393325660497461292),(1907,27203708975711765798461486),(1908,2576175538829759688598221079699511),(1909,508942496182009901),(1910,563012080190865453),(1911,508967236401504301),(1912,62129789599789),(1913,436895898468458528),(1914,2292135137996567806707508437196844),(1915,47832446869511),(1916,30829748429675369062522886),(1917,558508482644123696),(1918,563017031214809165),(1919,123315045795677840750624845),(1920,1819524072808636460),(1921,4685981961960171290686),(1922,563017029469773901),(1923,4575283472122610491436),(1924,139104060448961),(1925,120960776315013),(1926,67627347927078),(1928,508950742586228783),(1929,14610114074992051601452),(1930,2140029502325107499012),(1931,56630687752199),(1932,56631426015279),(1933,7969952790685863182469),(1934,19647332235249081842548777),(1935,414377899861377029),(1936,508950742452011053),(1937,1108003719122149526),(1938,88253614212431009995194372),(1939,14647097629632178044934),(1940,22541666254855),(1941,1837538475344846933),(1942,98531217785703672605704233),(1943,7583948848),(1944,508942496181723153),(1945,37936372719621),(1946,5839142991),(1947,1148557009711014078),(1949,56630687973383),(1950,15089900570890291265540),(1951,563012081197621296),(1954,283753167957860388),(1955,572024230267854903),(1957,68725584339004),(1959,15101305038),(1960,216195324518277137),(1961,558499136191242260),(1962,436896998315204628),(1963,37480242588286357860892692),(1964,69825901027369),(1967,314474250848322724232163868748),(1968,68726725025851),(1970,141304224292960),(1972,12953329760),(1973,1000293637481139055464473378866),(1974,4501469469831491633191),(1981,722976025442998593239973699588),(1983,901257829469489385695336783913),(1987,1148524020133937302),(1989,9076667379610442629270),(1990,26391030702085),(1991,1148557009979449525),(1992,1148518522441482390),(1993,77078356043825340945924120),(1994,1139532215182164040),(1995,92369177993301),(1997,292763115857453076),(1998,490917101146767368),(2000,1139534963693428900),(2001,77380587498729546250584118),(2002,4169450593401734242312),(2003,3652860698394811244615),(2006,9408695262138332397718),(2008,1783487578738401321),(2009,1639378441399410732),(2010,1783494178157273166),(2011,272377942098461808596523040772),(2014,1825632288867770111421064421892102),(2015,508966136890007593),(2016,25692699257109127823933444),(2017,807160482324201356930176049158),(2020,15101304956),(2021,139103322218702),(2022,382836208453361669),(2025,563000536124137532),(2028,68726725247027),(2030,17114783798),(2031,1153054008711504025),(2033,9445881522747255685174),(2034,1157565308946219104),(2036,141304359002224),(2037,1148557007965257782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb325dec48f1e69 0x1c4401d86fb0682 0x36fa5f9c0ed1bc6 0x377432083410b42) (w 0x132c5f980cb169a 0x2ef46eb85131bfe 0x119c12e8bb516de 0x123c257801b0552)) (q (w 0x2db441e812711fa 0x2c043de891696db 0x245e1fe83fb0ace 0xe4406e8699162e) (w 0x1a6624784af0726 0x1a6442789171085 0x119c12e807116da 0x16f4437469991fa))) (q (q (w 0x375c21a84390b4a 0xc2434b8f4b0c6a 0x119c038884310a6 0x12c2429c25d0d32) (w 0x214c414848f0e0e 0x1c1e12e869900e2 0x1c1c20a891715b5 0x97434c84af08ce)) (q (w 0x1c3454d4707891e 0x16840e048538f82 0xb241658341122f 0xc04183875295b7) (w 0x190456d84ca9603 0x1d1c42985138a26 0xffc13082930dfa 0x1c1c43a886101c6)))) (q (q (q (w 0x12bc00d846700e2 0x123c12e86990962 0x3746aa8f968d33 0x2142383c69911fa) (w 0x23f406e80710876 0x3746aa8699053e 0x10ee383869911fa 0x1a6640d80e910b5)) (q (w 0x20a2383cb530d2d 0x3d2c3e1443b8876 0x10ec56c8309082a 0x119c12e848f095e) (w 0x119e1968d548877 0x3daa21dc43b1079 0x2d342658adb067a 0x32e07680050196))) (q (q (w 0xaf2076c3351985 0x1662315c19d0c56 0x330c3158ae30d3e 0x1d3441f8369033a) (w 0x12c4257839101ba 0x18ae21d825d091e 0x37bc33f86630149 0x37415d8a33137a)) (q (w 0x29614f84c711fa 0x21343648ca71935 0xa7c038848f10a2 0x10ec31580a508ce) (w 0x29438784b0814b 0xffc0654467891e 0x1e5c20087150e86 0x155c2ad848f1c8e))))) (q (q (q (q (w 0x210413087aa8c57 0x172c42b469f891e 0x1eae2e188388e2b 0x1c5439887c3905e) (w 0x10341c985750d3e 0x6c34580710c56 0x49c24784b1095e 0x119c41585570ab6)) (q (w 0x18ae12e843b014a 0x211c3648179035d 0x29441441af909a 0x3794136806e8d3f) (w 0x375a38ac0711e5e 0x1c3403887150a26 0x1c0c14983ff0f82 0x98437e87470de6))) (q (q (w 0x242a289c0e3091e 0x3f9441a868b0a9a 0x1f0438686f10a26 0x1a7c1ff826101c6) (w 0x6c21d862b1056 0x123c12e84b1095e 0x119e41f8467024e 0x1f0a289c7631071)) (q (w 0x3cec289462b8726 0xb0c414862b165e 0x123c25788fd0aae 0x18ae0ba87f28a27) (w 0x1a7e0b1857508c2 0x29c427f80890285 0x1e0c1cd859d07c2 0x19ac26384a71c8e)))) (q (q (q (w 0x3742ab855b0ad6 0x1a7c24784af0036 0x13fe038882711fa 0xe4c2cec5cb105d) (w 0x2a64289882709fe 0x13fe038848f095e 0x3f24289c3231221 0x1b245a083630d16)) (q (w 0x13fc41a869f8cc6 0x119c052843b04ba 0x330c42240a5907e 0x209a12ec913066a) (w 0x37419a843b9986 0x2942958071107a 0x13fe7aa882288cf 0xb1a381cf551025))) (q (q (w 0xcf430483750b3e 0x17543aa86270532 0x24d4354825b04ca 0x3d544088f93066a) (w 0x13fc33f89130e06 0x15b42958521091e 0x1e5c3ef8be30ade 0x29429485090ab6)) (q (w 0x976080825c89ff 0x20f419a81010875 0x14ac038846709fe 0x674503443b814a) (w 0x3e5c41e833508cf 0x20f227fc0a50a56 0x14ac21d84ff12c6 0x142454d443b814a)))))) (q (q (q (q (q (w 0x167e052852f09ff 0x3cf43044703907a 0x1f2411780e701c2 0x1f043138efb0966) (w 0x159c20784130f76 0x27f42ea84350a1a 0x254c66b86a91fca 0x1424290848f066a)) (q (w 0x19fc345843b014a 0x20f2381c43b0e06 0x29bc44b425d84ba 0x6ba386c84f1172) (w 0x4c1f9870d01da 0x97425980dd0196 0x1eec3de87130e8a 0x14bc20784130f6e))) (q (q (w 0x1c42478dd70ace 0x49c05285090a42 0x1c0c21d896b1056 0xc0c1ba40cb977a) (w 0x6be21d883481db 0x252212ec9651889 0x1c0e1b18965144e 0x25ca21dc43b0b3d)) (q (w 0x5bc41e459f8392 0x148406581af0876 0x1d9a065c829014a 0x1b5438b831b0656) (w 0x6be364851282df 0xc6e052852b1069 0x254221dc01113a5 0xbac0674513822e)))) (q (q (q (w 0x12cc00e86f7169a 0x98414983ff056a 0x1c3a175c727091e 0x1c3606583ff8552) (w 0x20d43868f551019 0x20f41bd882c8e1b 0x8e41aa437b924e 0x1f9c1bc862d05c2)) (q (w 0x1fcc7f5871384da 0x189c19189328e2b 0x198c36185f30c2a 0x80c77a47178cfe) (w 0xcec4b2837706ea 0x20da38bc7170e63 0x20f47f587171e76 0x15bc2b6848f06f6))) (q (q (w 0x1e6c1758d691056 0x14242ad8be30a52 0x1484065831b0e1a 0xbac4154745814a) (w 0x156c5f185290f36 0x1d8e06580a50a12 0x15b429081750e29 0x20f41bd877b0ade)) (q (w 0x14a43cd82eb0ec6 0x1424065855b17c6 0x1c5618d870d014a 0x44c577843b001d) (w 0x1c5c3f988371af2 0x12cc3358feb0e26 0x1c546d2848f0e8a 0xc6c1bd883d104e))))) (q (q (q (q (w 0x32c294879b05d6 0x156c5f1877b0a12 0x294290856d0ade 0x1d8c25384c700e2) (w 0x1cc47f5443b8e1a 0x3fc413800f0a26 0x148441e843b01e6 0x1c43b1837b0ade)) (q (w 0x2f8c294879b05d6 0x1c3405285090ab6 0xc6e41a80cb0636 0x104c3e08d690965) (w 0xdee2848dd70ace 0x2e943da82eb0f5d 0x123c130850906f6 0xdee0bf882c85d7))) (q (q (w 0x13fa108c2111059 0x294297831b0ad6 0x32c0748f528877 0x10ec406831b0ad6) (w 0x144e69c882c89ff 0x1c36421816f10c9 0x1c341088ae51089 0x13fc038856b12d6)) (q (w 0x3ecc31342118636 0x1ec421c82650fa2 0x3e8c299850d1df6 0x21d428485210826) (w 0x6bc491886e8a67 0x219c29983eb0772 0x160c2c284fb0896 0x148421d88750d92)))) (q (q (q (w 0x13fc10881790ad6 0x20f2108c0a50636 0xc6c108843b0d3e 0x13fe48b86408423) (w 0x15ac052843b05d5 0x20fc06582110636 0x32e00e8fc0814b 0xe6a108c52b1079)) (q (w 0xa7c2cf42eb87f6 0x10ee2de88368637 0x11ec20445338772 0x32e06582b68b3f) (w 0xdda34fc5f90c59 0x702386c34104b6 0xe5c1f747138462 0x1c5e06a800e8e2b))) (q (q (w 0x1abe41686af0e99 0x1abc398ca3f1019 0xd2427f46af9052 0x13fe16482cb0d62) (w 0x1abc3a681011a11 0x7c2357c829105a 0x1f23a2c1c700f6 0x26f4503407d89f6)) (q (w 0x12bc1328efa89f7 0x1f8479583990c0a 0x1d243b086f50e96 0xa6401d81c10e82) (w 0xb2416685a3046a 0x70624784cb1c0e 0x1bfa1ccc3971c9d 0x1daa3b1c0e101ce))))))) (q (q (q (q (q (q (w 0x19cc782848f0ac2 0x35544154767814a 0x1c40e0474d8e9a 0x2d342b185610aba) (w 0xafa0e0c0a50686 0x704357476b944e 0x1d9c25947b58e9a 0x143406e880d091e)) (q (w 0x158447e84130aba 0x123c06e84b30ac6 0x1ad23b3c7b5014a 0x4043a647b58bfa) (w 0x29bc417474d8ece 0x1abc0e0874c8ecf 0x1abe20783f28383 0x10ea0e0c1c11051))) (q (q (w 0x12ca3a6c48f15de 0x704154848f0e1e 0x3744b587668e1f 0x1d342ae848f0966) (w 0x2942ae8835014a 0x1f0610782b08f77 0x3c0435a862306e5 0x19cc184869514d6)) (q (w 0x1ad472483728f93 0x1c3e3dd870e9083 0x209a3ddc46f0b09 0x277a387c0710e1e) (w 0x1b6c44348438dca 0x2afc4d648538dca 0x24843b38d4f00fa 0x15744b5874d105e)))) (q (q (q (w 0x2e541b9407d814a 0x157403e88348e9b 0x18a203ec82b014a 0x1f439847678bfa) (w 0x2032387c70f095a 0x70403e870f03be 0x1f60388827091e 0x27420efc20f0c5d)) (q (w 0x1d24173470f8e96 0x123c1dc84ff0592 0x103c1f542e78526 0x1c417384ca8e63) (w 0x70403e848f04c2 0x16841e342e7814a 0x1d1c35887930c82 0x158c27f82cb0592))) (q (q (w 0xa4c03882e70996 0x704052848f04c2 0x13f409e407180fa 0x3e2c57a407d82f2) (w 0x2dfa052c29f1466 0x1c441d41c18426 0x13fe362891085cf 0x2b223a3c16b1421)) (q (w 0x17ac1004749866a 0x216e0bd838490af 0xb02430c52b0961 0x100247ec101144e) (w 0x17d46e7490b8ec6 0x17e40dd85a69223 0x245e2eb8e609227 0xcbc42a49218cea))))) (q (q (q (q (w 0x248e11a86b490ab 0x10ce31784330c51 0x1d32499c24d0645 0x2854624474d868a) (w 0x96c3b349498612 0x254e02d812c92a3 0x25ce2b386f70f71 0x2cfa4e8cd1d1055)) (q (w 0x2a9400749fd803a 0x285619e8e829423 0x24ea51fc3b91501 0x2e22537c52f0a4e) (w 0x2a6e1658a998462 0x11842ba4ac991f2 0x178c3194adb82ce 0x11e42c44ae58c1a))) (q (q (w 0x2cbe08982d8962f 0x5ba5b6c36d0255 0x2a841c7416f82fe 0xf0c6ea4b6f82ee) (w 0x2fce0de89b8977b 0x1cca5fdc4610c59 0x64a38ec1470e3a 0x300e15982b5060e)) (q (w 0x2e2631c43f0811 0x15340d740b9867a 0x324623c8408835f 0x2d72065c0cb167d) (w 0x32b61708ca78416 0x18ba286c4550a19 0xc8c3534cd386e2 0x335e0c78db299ab)))) (q (q (q (w 0x86a67ec1b513e5 0x86e1c78389047e 0x55a680c25103d1 0x117457340298052) (w 0x347e2e3882e9a13 0x3642692c3291051 0x7740964d3182ce 0x353e14982cb1416)) (q (w 0x9241694d5581d2 0x30466008c109b03 0x38cc58e861518d9 0x36362a086a698db) (w 0x31826c8c5e50401 0x367e19183370c1e 0x1aa26d0c5c11075 0x24922a0c6810a82))) (q (q (w 0x18541914da38a9a 0x18546304db398c2 0x19c0b281309b7f 0x215e34188569bab) (w 0x2d2a6f2c3431cb5 0x5a45e84de78822 0x389e02e83989c13 0x312715c2951275)) (q (w 0x215c3554e4982fa 0x6ba42bc3230d4e 0x17bc3554e4f849a 0x310a2f7c3230402) (w 0x8742cc4e559c1a 0x3a0e0ba81389cc3 0x3892749c05d13d9 0x16e441b4ef584d2)))))) (q (q (q (q (q (w 0x3c3e12d8b009e0b 0xac2751c5f71d45 0x3fc51e4f2b8316 0x3ce602e81e6947b) (w 0x1d4a79dc075001d 0x138c7024f3d8316 0x388e32d8e229c0b 0x392a534c4e114d1)) (q (w 0x136c7404e4b853e 0x36de3688db69d03 0x25ba726c6631c99 0x5fc421496f8cd2) (w 0x367e3638d9e9087 0x3ef26e6c1bb1b99 0xb846d34f418776 0x376e59d8dda9b4f))) (q (q (w 0x321a7a1c3351281 0xcd408782c10aa6 0x191c2c884bc990f 0x190c2a286a309e2) (w 0xa727a4c6d71512 0x604720429d8072 0xcd4080892a9c83 0x16e457788369e9b)) (q (w 0x1944db4f53891e 0x379c31649b788aa 0x3d5613488389bcf 0x36427a9cf531a3d) (w 0xc8c35386ab0d06 0x3d6e7e58d3e9b23 0x5947aec0690261 0x190c32782dc9ec7)))) (q (q (q (w 0x3dae7a9883a9ecf 0x39be2fd85f51cdd 0x382a7b7c2130c51 0xfba7b8cd2308aa) (w 0x51a4dbc3eb136e 0x27fc3044f7385ca 0x27fe0c782b48c13 0x22627bac9810281)) (q (w 0x1fc09d4f7796ee 0x3df60da88369ef3 0x1d527c0cc651055 0x3daa7c1c26504b6) (w 0x2d6c1004f6b80e2 0xc0451b4b5b937a 0xa5c15a4f8583ea 0x3e4e7b588309f13))) (q (q (w 0x332a7cbc5b91075 0x31b44824ccb8aa6 0x19fc3e788fa920b 0x296619d8a588f9f) (w 0xdda636c1cf0401 0x3c04787c3751e1e 0x2f860c78be09f33 0x1b47cfc5bb105d)) (q (w 0x25408681609f47 0x209c7d1812c9f53 0x83c102862e9f47 0x3e8e7d1880c9f57) (w 0x36c27d7c23f0401 0x9947804db18cfe 0x1a8c1118db29f73 0x1514492867f0d92))))) (q (q (q (q (w 0xdd47dc83788447 0x3e8e2de8fa29b67 0x3e646d981f31601 0x34da7ccc6fd1b67) (w 0xaca69bc2ff06e2 0x19346674fb9852a 0x1b7c7ddc54514ba 0xadc10283789f7b)) (q (w 0x154c66a4fc5860e 0x3f1e21e840899ab 0x3f3e2a28c9f105d 0x20e44178acd0fe5) (w 0x20ba566c17d104e 0x161422588271da6 0x19342618391159a 0x1acc3144acd8a8a))) (q (q (w 0x20e4416826906e6 0x1a8c17f85d5104e 0x151406e8acd0d4e 0x99c0f44acd8b76) (w 0x3e8c2db8acc9fa3 0x4a402c8f98959b 0x20d27ccc0df01ca 0x3dac41885bd159a)) (q (w 0x3f560b48374959b 0xfba566c55d1599 0x1acc7b849d593aa 0x62c1b98345067e) (w 0x9a47cc81e9055e 0x20b44138839105e 0x3dc62de8fa30b76 0x2b347b886db1069)))) (q (q (q (w 0x16442614acd8aba 0x154c66586a70c9a 0x5fc10d4f71865e 0x3e8c06e8f709f33) (w 0x3d947b58831159a 0xfba566c55d159a 0x2b344144f65881a 0x360e0c58d82959b)) (q (w 0x3dc619786df1f31 0x2fa2752cea503d1 0x3e661bc8375067e 0x2b3441a8223107d) (w 0xa4c6c142239056 0x9841dd89d49b07 0xdb41588d831c2a 0x37c07280dd0252))) (q (q (w 0xd0419e82930596 0x16c70a426191f2 0xd04130812f00da 0x39444488f90596) (w 0x6ba4eac29301be 0x23e419d8a470c2a 0x154c4ea865f0d92 0x1b470a41af8b36)) (q (w 0x23e4165812f0682 0x2564130848d1ba2 0x154c0d7850310fe 0x2b3406e859b098e) (w 0xf847d180df01ca 0x3dc445d41af8526 0x88c0d78c930aa6 0x6be7b58831159a)))))))) (q (q (q (q (q (q (q (w 0x154c3e78dbf19a9 0x52420442238cfe 0x6bc7e7883484c3 0x3dac4188fa301ba) (w 0x2756566883e835f 0x278c3eb8d5d0429 0x374409486f50dfe 0x12341c88b3d1c52)) (q (w 0x116c2818959098a 0x39406e84c707c2 0x20e42a9856b01be 0x3e8c56681af0b36) (w 0xabc7a28b00842b 0x16474583790dfa 0x16fc417495984d2 0x4bc4ac882699ab))) (q (q (w 0x20b406f80e502d2 0x324c10a8cd51072 0x20c44ea8fa3035e 0x1b1c11141af9ed6) (w 0x8560d78acd107e 0x343419d88f91055 0x6bc5668215107e 0x20a42dc8f6b1062)) (q (w 0xac01280c0835f 0x15e22f8056842b 0x88e379871101dd 0x18bc31685db1dc9) (w 0x1c463cd8fb108aa 0x256611180190561 0x271a0d7c1af1019 0x3efa4eac349035a)))) (q (q (q (w 0x1a8c2c485d50896 0x335608181ae959b 0x14c1f9844b0b01 0x13141c881170276) (w 0xac4784d0d89e6 0x36fc686800e9b7f 0x12fc24f849d02f2 0x20d42a284f3098a)) (q (w 0xc8a686ccd5035e 0x37d40e985b50c2e 0x199c0218591130a 0x319c0bc813b001e) (w 0x127424f86510c9a 0x944b64df59636 0x20ba6facc671bea 0x37d408b800f074a))) (q (q (w 0x246458d849f0a8a 0x33540d78f6b1a1a 0x24662238050874b 0x16d21d2c3a51069) (w 0x4f248cc3d71232 0x6bc279810302f2 0x127c263812499ab 0x6bc27981031636)) (q (w 0x106e20d8c62824b 0x16d420d896b0b01 0x1274092804d0096 0x2c6c63386470ca2) (w 0x13cc2a283a50206 0xb22092ccd5035e 0xa4c5b48cd7068e 0x4960928834874b))))) (q (q (q (q (w 0x1b6c27985450b05 0x2a2c3be441b82f2 0xa4c4ac8a168efb 0x14f424e84bc92b3) (w 0x318e7198b408a7b 0x20ba66ac6631681 0xae266bc7f308ba 0x13e46394d0d832e)) (q (w 0x38ce24e86569beb 0x12f2772c553199d 0xb42614f718c9a 0xd7c35f4fa38b32) (w 0x3f3e0da8a549f63 0x29560da83b914a9 0x160a7d8c6191f61 0x16d27ebc4f302f2))) (q (q (w 0x74630b81d107ae 0x252c0ce864f0571 0xcec6cd43d78652 0x3f6e73f8a811b37) (w 0x11a627784690afd 0x351a7f0c4f9127d 0x329435385910c9a 0x4b2652c4f10a8a)) (q (w 0xd1c3a94d4781ba 0x3f9e0c087ee9fcb 0x3f427f5c25306ed 0xd147f54fd180d6) (w 0x3fb6649882c9fd7 0x20d42a98d3f14e9 0x24ec11c86289fdf 0x3fbc41c4ff19696)))) (q (q (q (w 0x3fce194882c9fdf 0x21527fac32f1059 0x3fd46d84855866a 0x356a6d8c55d107e) (w 0x3dc43534ff583a6 0x2e361288b8c9ee3 0x3fde00781d10811 0xbfc6d88b49104d)) (q (w 0x3f745234ff99fde 0x23ec2ea86290be6 0x17cc35f883e91f7 0xdcc19d85711a46) (w 0x18b2523c2ff04d2 0x3b8e2fa8b071dc6 0x291a7eecf9f106d 0x3fbc7fc88270aba))) (q (q (w 0x8e43bb4a479b62 0x1a9c33f883e9b63 0x20d42ae8a470aa6 0x3fbe2fa8e30948f) (w 0xde41ba82650171 0x385e70b85349ff3 0x20b27fdc0611491 0x40c2624ffd8dba)) (q (w 0x20a2800c4f71fff 0x163c2e950038212 0x17540c490058b32 0x2b9c31781e90722) (w 0x2b9e1f0826b00d6 0x2202803c6f70e59 0x154c7ff50098b6e 0x22647ffc3a309ee)))))) (q (q (q (q (q (w 0x40367ff882ea017 0x37ba807c6510b31 0x15ac52384c70d96 0x31741fc5011905a) (w 0x15ac7f48a4698bb 0x209a7f4c4c71bde 0x15d470b84171f7e 0x20bc7b5868b08b6)) (q (w 0x40447f4855b0aae 0x170c44c4fe99ffe 0x15747bb88249fff 0x3dde41c86c70b86) (w 0x78c31481b51bc1 0x84c3bd87df06aa 0x2d143cb81f30416 0x24d422c82e11fe2))) (q (q (w 0x1bb41bb82ff0cfe 0x3ddc30f82691692 0x15742ad8557104e 0x291c335868b1fd2) (w 0xd5680883690ad6 0x39423bdc5b7106d 0x1b1c6f747df8746 0x197c2e94de1898e)) (q (w 0xdcc2f9833b0d86 0x20e41348d231a6e 0x19fc1f08553104e 0xd542b88de10dda) (w 0x291c335901106d2 0xd546b3900d0ad6 0x33544154355a022 0x154c6c84a47907e)))) (q (q (q (w 0x1b1c4158a4706c6 0x33564c0813e948f 0x15d2661ccc31051 0x321c4144d918a42) (w 0xfac00b839c9bc3 0x144c4154e5187e2 0x39443c18e468a27 0x3fa61f584131eef)) (q (w 0x20e422d85750a66 0x14ce1aa8f6b0b8a 0x20b27f4cfe90ae9 0x371c111431d863a) (w 0x6421d83b91e2e 0x20e469b8a170562 0x3dac18e85531a7e 0x15c40b1812706aa))) (q (q (w 0xc76149867f0a66 0x1bc3828dc70de9 0x3c5c1f583f1002e 0xc746f0406f8772) (w 0x10ee32585b4863b 0x144c18ec31d14e9 0xeb40cf8aa89a6f 0x22409c8113001e)) (q (w 0x58c4158a711b4a 0x14cc1aa8d370206 0x67e2638def063a 0xc763cb8b011ff1) (w 0x64a0cfc19f2019 0xee47ed45338032 0x39406f86fe9a6f 0x2d9425d84c49b4b))))) (q (q (q (q (w 0x140a25dc10f0aa6 0x3fa24b3c4bb12ce 0x67c4064b658772 0x2d9622d8b649fb7) (w 0x156c1dc8a810c0e 0x2a042648f6c9fd3 0x3fa470f8d970c0e 0x1f5c2ad85570cfa)) (q (w 0x3bdc70a86f50dfa 0x39406f8341067a 0x32ec47c812f0596 0x7647b5868b1fb6) (w 0xa4c33f86ad06aa 0x67c7f68d671fda 0x43c19a89668cfb 0x1b1c64249678aa6))) (q (q (w 0x3db633e88291072 0x1d2c5a282651269 0xf8403987050e12 0x20a419a84bb0a06) (w 0xcf40ec856b098e 0x3c46ee8b4d0462 0x4c2ab8f6d1b2e 0x3f6c65d812f1dee)) (q (w 0x19fc1aa866b1ed6 0x1ce33e819f1fda 0x1cc0b48967101d 0x19ac2638fed0cfa) (w 0x29d40cf83550ad6 0xccc12e89bc80e7 0x169212ec663053e 0x20e225dc63b0992)))) (q (q (q (w 0x37bc2ae8073148e 0x2d942ce467d898e 0x20dc7b583550cfa 0x67e643819f035e) (w 0xcbc40583531419 0x58c2ae8fed1112 0x59c0b4807306aa 0x20da039cfdb033e)) (q (w 0xd56417819f94aa 0x20d22cec3b91441 0x1674417467d80e6 0x39847d147058722) (w 0x1c2438288368e13 0x192c3268827101a 0x106c2f08d3b1b52 0x1b6c642867d0a8a))) (q (q (w 0x174c20dc5c30cfa 0x1b7c416464b8cd6 0x86e0b1821a8e0b 0x118c1bc80b303d1) (w 0x2d2c3d28213041e 0x348c20884310ec2 0x17d41348561160e 0x1c2631e8f188167)) (q (w 0x83c3d28ed103d1 0x10442188b4b0ec2 0x17d42b08b070c5a 0x14f423484088f4b) (w 0x1a8c2f484ef0746 0x1514234ca5d0c9a 0x265c566453d8e0a 0x3dc417f883904d2))))))) (q (q (q (q (q (q (w 0x297432684ef0746 0x209c33e853d0a8a 0x207a351c41b0c96 0x2092407c3a32002) (w 0xb249ac3e12016 0x17542cc86a9043a 0xe8c1548935160e 0x24e4412402d84d2)) (q (w 0x1a2c407802d0166 0x327c1f080731ed6 0x151452e86510c9a 0x1e9441f402d8a7a) (w 0x1b24016883904d2 0x209c33e853d0d46 0xf8420d80730d16 0x10416e402d8c96))) (q (q (w 0xb601688368167 0x191c58e837d1889 0x1f1210ecf710caa 0x2bba1bece070d62) (w 0x814583441b96ae 0x192e0be8ed48a7b 0x3f5a1e1c3c31501 0x20fc40685450d92)) (q (w 0x18d46e746a38cfa 0x1f162fa86b50f4b 0xee441c85f51501 0x17142e5882f101f) (w 0x2c1a351c6a3005a 0x1d0413287610bb6 0xf5a2edc1bf1c42 0x2db450b49358dbe)))) (q (q (q (w 0x3fb441f493991f2 0x265e3598a8092cf 0xfc2506c3b911f2 0x1d8437a845500c6) (w 0x1ad411881bf0e82 0x15846e785ab0c6a 0x20e42fa85630786 0xee46e48967141a)) (q (w 0x22620dfc5c503b2 0x259e7f688891f7a 0xdf2506c5c51071 0x17d454085a10976) (w 0x259c14982cb141a 0x160a1bec67d037e 0x13bc1d18a5d043a 0x151436f882b105e))) (q (q (w 0x19f40df837d105a 0x8764cb8e7e837f 0x151441689351051 0xb435181bf0cfa) (w 0x125421c8972837f 0x3c5c2658a8101ca 0xdf66e483b91272 0x151446486c91fc5)) (q (w 0x99431e8a368977 0x17cc47d8dcf0786 0xbfc4158c6112ca 0x151436489250f9e) (w 0xa547c247cf9b92 0x26419b822691f7 0x12ec3e7883e924b 0x19f42e2807306fa))))) (q (q (q (q (w 0x11a4417437d83b2 0x6fc1be85450d92 0x20fc01686a30cfa 0xe5403183ee86fb) (w 0x1f341b58ee2872b 0x11a647d86fb146e 0x99418387c1160d 0x18d447584690977)) (q (w 0x23ec2ed85a70c7a 0xb9438e44698bea 0x37c06782b31806 0x2542001c003052e) (w 0xb960f9825b1bce 0xefc264800308d2 0xf0c68e81d91502 0xdf441c85f50ac2))) (q (q (w 0x6fc01685c50d16 0xe5437a40038d46 0x10e42b38dd70f6e 0x3c5c2658a81092a) (w 0x20a2016cdc90772 0xc6f0419d833a 0x9ac7a84003906e 0xdf61a28372837f)) (q (w 0xe564de8b0f16b5 0xefe3548597057d 0x1ce00180730249 0x1cc2a28ff3177d) (w 0x49633e87050cfa 0x802234c3ad0b31 0x1a042f485eb1fee 0x344435586430d06)))) (q (q (q (w 0x1c14416858f0652 0x151409280fd0222 0x496001867d00e6 0xefc00781d11379) (w 0x127c24e83ad130a 0x319c323864d0caa 0x163c2798109120e 0x69c23441098a8a)) (q (w 0xca619a807283a3 0x20340368f5503d1 0x34ec1608189104e 0x1cc08485450652) (w 0x43c001867d024a 0xc2de882f00e6 0x9c2001c0030b76 0x110c30d4073972e))) (q (q (w 0x136412485b30213 0x1af435f864d1ece 0x138c26741258cc6 0xca60be858484e3) (w 0xefe24d84df1331 0x2be450385931819 0x126c26d84ce88d3 0x176e2768d428b2f)) (q (w 0x12c233ec17f1969 0x39437b46a39356 0x1c760d68ed88e0b 0x1ede37b8fb50445) (w 0x225a3e7c99b107d 0x10542ee48fb8b86 0x39438e82ca926b 0x2d5249cc29301be)))))) (q (q (q (q (q (w 0x54435349518d92 0x3dac419415192e2 0x160c340815112cf 0xc43e41518a72) (w 0x53c28f497190f6 0x14e4340849d1636 0x54429c85831062 0x5460018830829f)) (q (w 0xa5c065451f9066 0x5943f940cb8c7e 0xb724cbc82d12e7 0x3dac0a84999809e) (w 0x1a0429c8cce9357 0x13c441d45398dbe 0xc7a4883a941b 0xf2c2674a479062))) (q (q (w 0x136c7408bee959b 0x20c44198b0f8936 0x3c3435a4a47948e 0x291a5adc5f516ab) (w 0x138c5664a4792ce 0x27ee4fd82d4959b 0x3c242f485390811 0x56c01380a296cb)) (q (w 0x10f426c8c5102ba 0x1a0c5b2858508e2 0x1a9c2f485eb0c9a 0x1b7c1978f0902fe) (w 0x9e52386690a72 0x14e62c78c6d0b69 0x1fd63fa89b5108d 0x211e096806d105d)))) (q (q (q (w 0x315a013c54d004d 0x19442da4a4789c6 0x370a5b6c665099e 0x6240f44bbf8cc2) (w 0x614273858297df 0x1022606c54d0dbe 0x2adc5238c45829e 0x9c63308270956f)) (q (w 0xf725a7cb4f148d 0x176451b44cd899a 0x4bc009812a98a3 0x306e12f8c1a98af) (w 0x31866558bb50e9d 0x1bb2633c6611e6d 0x31b635586a90cfe 0x1002642c30d1e55))) (q (q (w 0x43c6504cb58a4a 0xa9c08e80da9943 0xdc4dc40db8946 0xb3462b812f0532) (w 0x1e465a687910592 0x26e63248655099d 0x25c4667c07110f9 0x344622f8ae692e3)) (q (w 0x350e3aa87d50bbd 0xdca490c6771241 0x3a8c3134dcf8612 0x2d1e5a38a809bcf) (w 0x29ca703c0d10245 0xc44e4e6182ca 0xc241584ed19ed6 0x25a64b481f09dab))))) (q (q (q (q (w 0x3b661e2878f0e9d 0x161a771c8ed04e1 0x151c2c04f0989ce 0x1cc620987309e57) (w 0x38fa79bc6251ca1 0x24342b24f51882e 0x3d562f48598921b 0x34126d7c67f1b5d)) (q (w 0x155466c4d058a96 0x11142238d9c99b3 0x38c7934d9d8cc2 0x6f41de85aa9e4f) (w 0x3dc624984b09edb 0xf6c26c4f8581c6 0x3ed651484b09f47 0x3c02784c6d51e11))) (q (q (w 0x2b845e34fbd980a 0x9ba570c0dd0252 0xd1c5ee4b97972e 0xe4c2eb88d69faf) (w 0x3f8e09084d89fb7 0x30de2d38c370b49 0x1a3e31c868f0565 0x134a7f4c5470989)) (q (w 0x5941bc4fed8242 0x151c6504ff184da 0xd0c4fb8d129943 0x158429849f78ce6) (w 0x1afa7f9c7b301d2 0xf6c7f6844306ba 0x4b27f6c6d50cc2 0x13942674037806e)))) (q (q (q (w 0x175c3494ff78cb6 0x3f6e2978fdaa017 0x403607080e70df9 0x30da808c4db0981) (w 0x3972809c79b0f1e 0x25741c7501580da 0x37456350178712 0x406657b8538958f)) (q (w 0x24527f4c4f31fd1 0x18dc2654915830a 0x195c28e8408a037 0x29da80ec58f07a6) (w 0x1a14719501f853e 0x408e364814ea043 0x33c408a8d2b001d 0xc6a695c4e109a6))) (q (q (w 0x37c37a431b822e 0x29ce0b58a72a04b 0x23da813c52b119d 0x1e5a47bc4c50b22) (w 0x14b42ba50298766 0x2fa816c4532057 0x5ec817c0c70882 0x40ce13c8aa0a063)) (q (w 0x373a81ac26903c5 0x244c48b503784d2 0x14dc2a18fc69227 0x230a81cc5830b0e) (w 0x110c268503b8b6e 0x40fe0368bf8a07b 0x1022382c0df0e09 0x41062a8853f2062))))))))) (q (q (q (q (q (q (q (q (w 0x410e33283d3099d 0xde258bc543162d 0x4ba822c2130412 0xcec47c504780b6) (w 0x34406a8156a093 0x146628c814ca097 0x3b52826c3050e39 0x8c43bb504f8526)) (q (w 0x15d42188464a0a3 0x414e277858088cb 0xbce0ac82f302c1 0xe7282aca9b0591) (w 0x40c6dd5057881a 0x1436227850ca0b3 0x416e23786e10afd 0x3fa282ec53f097d))) (q (q (w 0x151c8294fe98206 0x127c07e84bea0a7 0x81c10282b6a0bf 0x418e7a4883ca0c3) (w 0x50c25f802514a1 0x5e42a38fe91906 0x14ac245857494a3 0x419e0688d92a0cb)) (q (w 0x129c2908859097d 0x33be1d48ceea0d3 0x3316202854b1989 0x1aea127c24f0159) (w 0x111453146bb9522 0x298e3c78c06888b 0x2a466d68bb92025 0x332a5dcce151b95)))) (q (q (q (w 0x31347fb45918b22 0x1612626c64d19fe 0xa6438e4ccb9b1e 0x5dc3f68b6e9b1f) (w 0x39ae1358e6a8fdb 0x3fde1a3834916fd 0xd5a809c2630c5d 0x30421abcab32066)) (q (w 0xf6a13dc27b163a 0x30466ba8b1d9a42 0x1bda127c447049d 0x133a223c06300b6) (w 0x31aa819c49b09c2 0x23b44714c6b8cd2 0x3fde1a18ff691c7 0x10f621f843d11c5))) (q (q (w 0x3c0a471c7831ca1 0x1b7413d4f038bea 0x1b2c3308c6284f7 0x195416784d8a0d7) (w 0x32645b38a4e859f 0x23cc7a3506d8936 0x2a462ac8a9091e7 0x38b25d1c6611745)) (q (w 0x18345d14e2d8516 0xe5c00c84b29747 0xe4c522506f832a 0xfcc01c83c8948b) (w 0x2cec257507187d6 0x19845fa4b3b81ce 0x33261ec8cc8a0e7 0xb6262ac16918a9))))) (q (q (q (q (w 0x41d633482a7023a 0x3c2a590c1071641 0xa2c0634f0b8a8e 0x40c4b6428b8302) (w 0x41de33284d292db 0x337247ac10d11e9 0xe724d6ccf3135a 0x81c1bb4cdd8f06)) (q (w 0xd0c3c88c5520f3 0x59c67a507b82d2 0xfc482b83ee99eb 0x30863428c20a0fb) (w 0x2f1283fc3ad178d 0x81c3c84bc58da6 0x35c412689b28f23 0x302a6b8c67f0d7a))) (q (q (w 0x126c26f8cb7135a 0x42060be8580935b 0x1e6a841c6c71ae1 0xd0c5ad5085888e) (w 0x4226126861ca10f 0x5e400580ff1989 0x3d40d189c4a117 0x109c1d7508d961a)) (q (w 0x394812402b8056 0x1b0c32782d4875f 0x8647d744278cc6 0x26da178c1f105e2) (w 0x32124dbc495092e 0x24c27d7c9f50c72 0x292652480e5002a 0x231a3fac7f50259)))) (q (q (q (w 0x93416e48fb91f6 0x423e57b8200a04b 0x2772848c5b71071 0xeac7aa49dd8942) (w 0x39227aac1a70812 0x32745084e4988f6 0x16c4333829f20ea 0x2a9409182d8a127)) (q (w 0x132a091c29f0cce 0x113c3bf8751092a 0x2f2c00e905708aa 0x42561348a211d3a) (w 0xb6454580d11465 0x425443d81231ab6 0xec414f8667102e 0x260416c50979136))) (q (q (w 0x212444590971c96 0x16f42dd829f0cce 0x284284bd0930b62 0x2cbe14f8e4b165e) (w 0x212c40c8e9d1119 0x1c4419509980e2 0x424c84b8f972137 0x2064510888ca12f)) (q (w 0x1c4462509d9096 0x424c84b88a1115a 0x356a849c5b90b6e 0xa7c091894315d6) (w 0x209c84a882e8247 0xec42de85bb101a 0x42445979093094e 0x2dd2575c6670b62)))))) (q (q (q (q (q (w 0x18a411a81c3000a 0x1e242ea873f0e36 0x7482b85990efe 0x29fc74e8bcb0312) (w 0x4274134806d0722 0x2bac4258819111a 0xaa42c7859b0586 0x129c1d885bd0b76)) (q (w 0x16c43338b2f2126 0x2cbc091882d2122 0x48e84986670b62 0x41fc0e88517130d) (w 0xea42a884c28a2f 0x3c08e8d6d203a 0x126c4a286570a2e 0x424c09183d907a6))) (q (q (w 0x48e14f858f0cce 0x48c261c11d09b1 0x299228bc6670936 0x74415f869d0852) (w 0x1362214d07f034e 0x10a234ec667023e 0x145c00744298222 0x126c32b869d0852)) (q (w 0x16dc14f858f0cce 0x73c81244298246 0xa7c33382010a72 0x406451245178246) (w 0x199c5cf8a330632 0x80229cc123053e 0x28cc17a869da032 0x3f4091829f1286)))) (q (q (q (w 0x1c6e2c7866714c2 0x1a722a7c54f0d51 0x1a76091829f0cce 0x9a40f481890ed5) (w 0x20e4406882f00da 0x16ec14f8827105a 0x1a740ff85bd0b6e 0x212c4f588ac8e7f)) (q (w 0x250e0d18d7c8ed7 0x25947d681170e7d 0x199c0e985b50c3a 0x100c09185b7053e) (w 0xea44a1869d03fe 0x18a234ec5390b1e 0x392c39f498784d2 0x1c6c29c869d001e))) (q (q (w 0x1a762c783a91286 0x7fc30e896505a9 0x18760e9829f0cce 0x423a39fc9970255) (w 0x3c0e985b50c3a 0xa7c333869d0222 0x100c38d81230b6e 0xea62c783a91286)) (q (w 0x283a30ec9652111 0x102234eca8b144a 0x222430986b71c66 0x22144b88887164a) (w 0x4222507c33b0be6 0x22ea530c4092042 0x1ba422d81631cfa 0x22640018d2316ee))))) (q (q (q (q (w 0x299645988511192 0x202445c817d1cf9 0x1ba44588f310aba 0x2bae5328b25118e) (w 0xb943a181c30ed5 0x2234456871100da 0x19e457580031096 0x29945928ec70d6a)) (q (w 0x321c59288ca8387 0x184c21f81c3119a 0x1a745078a61085a 0x166c161833b049a) (w 0xea42db85bd053e 0x74c2da85f3006a 0x10a4091858f0cce 0xa7c16a85bb0b72))) (q (q (w 0x70e406866703a6 0x70c172c11715a1 0x44480f41c3853e 0x70e38d81c3001e) (w 0xa7c7fa8af70d39 0x163c33381d30b6a 0x2bec34e43a98246 0x4062214c66715fe)) (q (w 0x2ce418c8a25064a 0xea421480d1001e 0x48c14f86670a72 0xea608f8ad08633) (w 0xbe428e8df70d11 0x36e25180db0cae 0x16d416e824d144d 0x29fc0c481ab057e)))) (q (q (q (w 0x199c06d88192132 0x36e1348071053e 0x1c406d811d1065 0x44c8468af481b7) (w 0x16ec2c7866701b6 0x424418c81230b7a 0x392c172800e81b7 0x47c84c42e5853e)) (q (w 0xaf453b8189001e 0x424413485bb053e 0xbe606d82e50b7a 0x24642da861d05b9) (w 0x78c00780530356 0x6240d381a303d2 0x16dc14f858f0cce 0x36c17c89c50246))) (q (q (w 0x36e7cf909104d2 0xa7c51987dd15e9 0x16bc0e9833885f3 0x199c28b89651a7a) (w 0x209a19cc5bd053e 0x20c206dc5bd01b6 0x37ca06dc0db0386 0x348c3148373089e)) (q (w 0x16d416e85f30676 0x208c4e6803503a6 0x37414f86671b8a 0x10a6418882f04d2) (w 0x290a28bc0f505c9 0x102432b8943091a 0x376419c86130d6e 0x17cc19d8b2510a2))))))) (q (q (q (q (q (q (w 0x27340e985b505ba 0x212442780711096 0xa7c2c786670852 0x42440e181230b76) (w 0x36c28b80dd0b7a 0x206408f89cc8673 0x10a606e8071108e 0x10a44458dc5102d)) (q (w 0x37428b8339104e 0x70c2de85bb01b6 0x36c18c882c81b7 0x423428b8af481b7) (w 0x199c725898105ca 0x36c7cb43398632 0x10a60e784fa81b7 0x16d430b89bd0571))) (q (q (w 0x3c0d38f550852 0x163c33389dd023e 0x10a606d8123053e 0x13ee40b8f6b1031) (w 0x9a474e833516b1 0x3747b588ad111a 0x13ec14f88471062 0x21247b5884a8a2f)) (q (w 0x10a428bc9710a2e 0x16f42db85bb05ca 0x3e5c06d83190386 0x474089851685cb) (w 0x16f42db85bb05ca 0x3e5c06d83190386 0x10a64b3883085cb 0xb9421484a309b1)))) (q (q (q (w 0x145e33381230386 0x74c2da908905b9 0x10a44ee8f55001e 0x16dc09181c305ca) (w 0x199c2c7829f01b6 0x68c7d045398a2e 0x22244c388c88c3b 0x22844c3887a8caf)) (q (w 0x195c35a86791eae 0x1a942bb86a88caf 0x37432b88268aef 0x15dc2ea8593057e) (w 0x185c16e89bd0676 0x1a2c14f85f30b5e 0x1234326856b085a 0x14e4268866709b2))) (q (q (w 0xc6406d82e50852 0x16f409185b70386 0x15de5858b228633 0x74c4de8b39001d) (w 0xc640e9c5b5039e 0x163c14f80db0246 0x74a18cc5170cce 0x14e418c8505207a)) (q (w 0x70c17283390852 0x36c2dd85b90246 0x145c333858f053e 0x13447c7850483a7) (w 0xce421481d30cfe 0x48c0e180db05ca 0xe1206dc5bb0b72 0x1f5449a412386ba))))) (q (q (q (q (w 0x74e03888308387 0x26c2172c0e91061 0x8bc31184390a12 0x312420b83730d6a) (w 0xc66184899b0ce6 0x1a6c11684111275 0x32ac5da837906ea 0x70617081c08673)) (q (w 0x18e44cf45178d2e 0x210420b89ae8a73 0x1424339899b0d2a 0x2c9421c86730d2e) (w 0x185e31f8dd08b5f 0x3302194c4830651 0x3284414465782fa 0x20a465088348ccf))) (q (q (w 0x1ade3308ad48d13 0x1c4e16487130595 0x12d238dc6c91ae1 0x339c361476b9676) (w 0x1a52420c6710c6a 0x211e18583730412 0x1cc44ec84111b31 0x250e36a8fb09233)) (q (w 0x314a4b8c65d18e5 0x13426649878db2 0x26be0fe8e40899b 0x34324d8c1751479) (w 0x1b5c65249dd864a 0x283e0c28f088daf 0x25b251ec49b2021 0xd6c34e496d89e6)))) (q (q (q (w 0x17be2aa85ee8d3b 0x3312234c6c508d1 0x45c6a54a438016 0x299633f8cd894c3) (w 0x1fd2568c0df1f11 0xbc6df47f5824e 0xf767f683dc805f 0x2b256ac1d91a21)) (q (w 0x90606380c10482 0x33aa179c8db05e5 0x395c32048db8daa 0x242e485812c95d7) (w 0xc34753820f1385 0x245c29889d895ff 0x1a5a591c7510f5a 0x142434b4b2f8a56))) (q (q (w 0x114c7794b3b8cea 0x2dd63b1812a96b3 0x39325cfc12f00b6 0x31ce0fe81ff0c36) (w 0x19a4006811d1f45 0x153419a8160990f 0x329654582d49943 0x2214660cccf10f5)) (q (w 0x2ec65d881e2998b 0xb22667c119001d 0xb4266cc2e305c2 0x339e36e85e1165a) (w 0x342a675c66119e1 0x167c2c440fb81f6 0x227a2c4cabb19b6 0x21ba2cfcf6b0006)))))) (q (q (q (q (q (w 0x32c44864cdb8cd2 0x343623885809a17 0x33fc267847307b5 0x193432184030afe) (w 0x34463b7840088e7 0x212642780031091 0x213e11882390b55 0x279269ec43d0b0d)) (q (w 0x6d48434d4b8c2a 0x35b61d68a3c9ab7 0x30626bec1b511c9 0x14dc52e4d999a0a) (w 0x13ac60e4dbf893a 0x1aec6c5828e983b 0xd741c683890432 0xa3e7cd8b4a8433))) (q (q (w 0x3a06dc0db1051 0x14dc48346bb9906 0x3d45084907893a 0xe626c5c29f020a) (w 0x12d425884910926 0x25fe14f897e9ba3 0x139c08a84a311fd 0x30be3b18c2e9c67)) (q (w 0x155c2008b452055 0x2c243164e418ab6 0x111c7b283f09613 0x181c3eb87d90ec2) (w 0x395e1ed8a928fb3 0x169a5bec16916f9 0x2f3a779c5f90362 0x40343a94bcf8766)))) (q (q (q (w 0xf440458e7a9e13 0x14ac4f14e7b89a2 0x70a7aac1691e63 0x279436141c38eaa) (w 0x177474b4f578c36 0x27627b2c7d50802 0x35ea28bc6730a2e 0x27944e74f8987a6)) (q (w 0x113c3a849cf8402 0x1b0a7c7ce970c4e 0x1bba2d9c4d90b66 0x13ac73d4fa18cfe) (w 0x3de607f8f789cf7 0x15d27d1c4310801 0x2e8c52743398672 0x8bc2d54fb1a106))) (q (q (w 0x213c1bb8fed8456 0x40462b68f769feb 0x3b4a80cc7551ec9 0xd5c10c501d8726) (w 0x40720b7c6d502de 0xd0437d421988a6 0x32c400d839aa03b 0x40862ec9012a03f)) (q (w 0x245a812c6371489 0x18c1f9502b8ab2 0x415e2a39080a07b 0x11542eb8cd30d29) (w 0x30862038c2099a7 0x2e5a389c29b0e25 0x2e5e313862d0412 0x420615180f50575))))) (q (q (q (q (w 0x20a25d8c1ad1761 0x14dc48a4ab19562 0x28965128828a107 0x20a2843c4350b49) (w 0x104c5004d599ab2 0x6d429c86b49403 0xc41e45398686 0x423637b8710a113)) (q (w 0xe2a847cbd501e1 0x1af2848c3250502 0xbba849c65f0d0a 0x425633d8299068e) (w 0xbe230bc61716d1 0xd0478950978c8e 0x1cdc38c80ef169a 0x3c4e00c81930e76))) (q (q (w 0xde217ac2f50401 0x280449d509982d2 0xfac561862ca13b 0x2c6c740898c9587) (w 0x464664498d8936 0x363e14d8d8e9993 0x24026a4c29f1a91 0x3a46da4901821a)) (q (w 0x427e49a84b49b6b 0x20e2850c6850811 0x373411d50a38b82 0xd2411986030376) (w 0x1a140a489468467 0x8ee1828b8e8293 0x42960bf85470b05 0x1b0a853c4151875)))) (q (q (q (w 0xf3c62e443b8876 0x2fca48fc4eb123e 0xa4c47c82cb0462 0x31763308d3497e7) (w 0x22b2497c543125d 0x280461d50a99b26 0x1a4c37c84b5031e 0x14ac31f86371b12)) (q (w 0xa5c7394c3b90c2 0x209472e88a69ce7 0x42b603888a6a157 0x74c41950af9166) (w 0x210e4218838a163 0x24ba859cd350811 0x1c444f492f89de 0x5fc6fc50b59156))) (q (q (w 0x2eae5d58828a16f 0x42e60ab851902c1 0x2fdc41450bb8656 0x42f610782b697ef) (w 0x30ea85fc30d1d4e 0x23844144c3b81d2 0x430660c84d891c3 0x22aa861c021001d)) (q (w 0x3b44454459f8b3e 0x431e2e1882ea18b 0x237275bc0e51d6d 0x2c047cc50c98602) (w 0x15744194f999fd6 0xacc06f8a36a197 0x231c74388a0946f 0x433e21f8484a19b)))))))) (q (q (q (q (q (q (q (w 0x27a2866d0cd103d 0x359c4ab49e984d2 0x434e2728834a1a3 0x36ca86ac3091691) (w 0x108486750d7980a 0x433e18587548843 0x2c420b7c17f02dd 0x1bfc7204b1189e2)) (q (w 0x436e2a98c0aa1b3 0x50c641811311a1 0x14640ab48d1827a 0x437e5138160a1bb) (w 0x24ea870c95b196d 0x3f415f448b8916 0x3de479d50e38546 0x137c25e4f3b8276))) (q (q (w 0x43c60b4f798936 0xcf40764c179052 0x3b865358ee081db 0x43961a183410c11) (w 0x439e1648d8f0599 0x3c72874c6130d7d 0xf241f64f1d8526 0x43ae1848f1c87db)) (q (w 0x160a667cccf1851 0x4132876c1791e9e 0x454614504d861a 0x2b5c35d4c29999e) (w 0x25f408083271bd6 0x127482e4ccf82ee 0xaee15d8828a0bb 0x37ac0808c6f0d75)))) (q (q (q (w 0x142470b410189da 0x31be3628d708d77 0x4060ba81011051 0x3a2a2c4c17d0b11) (w 0x19e448650ef84d2 0x115e22b8400a1e3 0x20124d9c6131365 0x372c5af48059be2)) (q (w 0x43ce20584089be3 0x3f6287ac447025d 0x43de16490e70bb2 0x223287cc5fb122d) (w 0x2dd227ac4f509be 0x293c4824b7597a6 0x4c40348b7aa1f7 0x18940f350fd82c6))) (q (q (w 0x44061dd907ca1ff 0x1a52881c47b0b09 0x285a3e0c30d0f82 0x44161498c851272) (w 0x196435e8c4d0d7d 0x20da626c4e50d9a 0x103c75151079d52 0x161a884c6290c5e)) (q (w 0x269c41e510b82f2 0x3ee2a380faa21b 0x407281ac1b52069 0x196c549501d867a) (w 0x443e3308c209527 0x3082193c3271051 0x3942888c5b90cb2 0x90c62151138bae))))) (q (q (q (q (w 0x445e1d68a7ca22b 0x1ae4319867113f1 0x2cae0818b2a93f3 0x20a25d7cbaf1e21) (w 0x19342604b399672 0x18c072812c9e23 0x6ec0de8f08a233 0x446e2b18e3e9e13)) (q (w 0x3bf42b183491645 0x19cc2b08b251fae 0x3146218090a23b 0x2cbc5f289d88123) (w 0x1564339852b1232 0x1c44244be58abe 0x159e59d85669093 0x23ca88fc6771ce5))) (q (q (w 0x43c41448f38686 0x42166e49084a243 0x20a2891c30914ad 0x101c6084b319662) (w 0xa8e15188289823 0x8b47e28e2b0565 0x20a2715c37506f2 0x43c86f4a319462)) (q (w 0x437e77e8400821f 0x3afe48c8dc71d7d 0x44962fe8b950c59 0xc14893c295146d) (w 0x33a894c67314d6 0x132414b80df028e 0x1d4c37b87250ac2 0xf9c89291290e9e)))) (q (q (q (w 0x16c3398a6b1d7e 0x337c20447258ac6 0x8761dc821c99bf 0x2d4a75fc20f160d) (w 0x41141bc8c49040a 0x116c8104b53860e 0xfca895c93b1646 0x132a896ca0108aa)) (q (w 0x44941f383e9136e 0x26de02e85630ce6 0x2dfc3aa879f1ce5 0x11542fa90131f7e) (w 0x1c4489586f71dfa 0x19cc4db89171d4e 0x1584032805d0ac6 0x283c36a843c8e23))) (q (q (w 0x34c06888fe936f 0xcc6198882881a7 0x20a20d0c1a11051 0xae44144197832e) (w 0xaf615e88288573 0x20a216dc2db1051 0xc9441448d391a6 0xafe15f8828864b)) (q (w 0x20a2160c2c11051 0x42c41448d591aa 0x3e607c88288217 0x20a207ac0f51051) (w 0x41441440fd81fa 0x4460888828820b 0x20a20cdc19b1051 0xa84414429f853e)))))) (q (q (q (q (q (w 0xc7e18f88288543 0x20a2190c3211051 0x69c41441a38346 0x6a615481a8834f) (w 0x20a219ac3351051 0x25f441443338666 0x281e503882892fb 0x20a24ebc9d71051)) (q (w 0x27144144a27944e 0x2b5e56b8828938b 0x20a256ecadd1051 0x26f44144a339466) (w 0x2bd657a8828937b 0x20a257ccaf91051 0x2bec4144b0d961a 0x2abe557882895f7))) (q (q (w 0x20a253bca771051 0x2b8c4144adf95be 0x1fae3f5882895c7 0x20a2599cb331051) (w 0x1f6c41446c18d82 0x2f5e5eb88288fb7 0x20a25efcbdf1051 0x2f6c4144beb97d6)) (q (w 0x2f065e0882897b7 0x20a25d4cba91051 0x30b44144945928a 0x25ee4bd8828985b) (w 0x20a258acb151051 0x27344144c8f991e 0x32a66548828939b 0x20a265cccb91051)))) (q (q (q (w 0x252c4144cb39966 0x32f665e88289297 0x20a264ecc9d1051 0x1c044144d2f9a5e) (w 0x240e48188288e03 0x20a2699cd331051 0x36f44144d659aca 0x37ae6f588289b7b)) (q (w 0x20a274cce991051 0x349c4144e4b9c96 0x258e4b188289a4f 0x20a27c8cf911051) (w 0xaa434c40a5814a 0x218e43188288d33 0x20a2233c4671051 0x270441444198832))) (q (q (w 0x317e62f88289383 0x20a2381c7031051 0x23f4414492b9256 0x1d263a4882891fb) (w 0x20a24a0c9411051 0x3d0c4144f4d9e9a 0xf5e1eb88289e87 0x20a24eec9dd1051)) (q (w 0xe54414425d84ba 0x7460e88828872b 0x20a24b4c9691051 0xaa40d7446988d2) (w 0x404e82f8828835f 0x20a2516c2a91459 0xaa46a9431b8636 0x1a7634e88289aa7))))) (q (q (q (q (w 0xbca17cc2f91051 0x282441442a98552 0x2826645882885e7 0x20a230ec61d1051) (w 0x32844144907920e 0x25fe4bf88289917 0x20a2609cc131051 0x35244144ca19b16)) (q (w 0x362e84888289a93 0x20a282fd0971051 0x42044145091a1c6 0x333e6678828a103) (w 0x20a2542ca851051 0x16e444f410f821e 0x139c60848299146 0x1ad421c890c9147))) (q (q (w 0x356449650978ce6 0x10c421a83f0a1c7 0x44be7998b28a257 0x27f607589fd056d) (w 0x44c630f866b15a9 0x2b060f38ac107e1 0x2812554c0ff1551 0x5326bbc9d91aee)) (q (w 0x3944ff51339842 0x44d67428d5c93ff 0x3b741708b951dcd 0x2c947538e430c52) (w 0x1afa721c6731dfa 0x3b9e32f86c31f42 0x20a64148f6b1155 0x393e6338e4f177d)))) (q (q (q (w 0xb5446a80d51929 0x198c381829f11a6 0xa8418f82be992b 0x3a8c0c78fb69f43) (w 0x35bc702910e9f6f 0x2942657c587195e 0x392c4c04a5189e6 0x2c6c0688d16a26f)) (q (w 0x1adc330849b1d02 0xc0c86740d189b6 0xf3c68c891e9637 0x2db40ea86c2923f) (w 0x193426886130b7e 0x7561e78665099e 0x2db638e8f390df9 0xc462ec8e950621))) (q (q (w 0x2d9a68cc53b0cad 0x16625b3c49b09ba 0x13143288107145a 0x41c52d4a2d897a) (w 0x102483384d694b7 0x3a5664c85430a6e 0x262c1fc8e032185 0x35bc60c849b0746)) (q (w 0x32642a1853709c6 0x157488e45439d2a 0x1ae41c086c29317 0x198434286b89d2b) (w 0x193c73882bea0cf 0xb442e18ce70846 0xb4669286dd126e 0x20d441580271059))))))) (q (q (q (q (q (q (w 0x339e1a28349107a 0x417a629c6e118a5 0xaf2738cc6b0236 0x7f485d505f8c92) (w 0x430e2418090a177 0x24527cec18b1f39 0x1f5248aca0f083a 0x154c45850cf8ede)) (q (w 0x105c2ee511d8612 0xc2434b8c492273 0x44f62af893aa277 0x40aa89fc05903d1) (w 0x407451a5141a24a 0x450e07588f91386 0x9028a2c19d0e91 0x23c42038405090a))) (q (q (w 0x2c00480ff012a 0x17d4691424182ea 0xcd449482ba890b 0x8d411c89c6a28f) (w 0x362433b8f148473 0x8e43164f158d2e 0x384c2ba514984ae 0x1a8635085f09c27)) (q (w 0x452e1a18e9b14cd 0x44e60fa91391dbd 0xca581cb03027d 0x45360d28599044a) (w 0x2122581ce4d1605 0x212c4228851134e 0x230431e8b70908b 0x62438382b111f6)))) (q (q (q (w 0x212600185f10b32 0xd1420884bb1a85 0x348c763863d160e 0x16941348edb1336) (w 0x22ac456887d0bea 0x447443e44bb9092 0xc242a388b89093 0x21447f4887e90a3)) (q (w 0x12ec42480030aba 0x1484422883f0a42 0xec42e183e11076 0x453458187df0806) (w 0xf344c7800f0ca2 0xfe42e385bb0886 0x343c46c85cb0746 0x12ee27b864d0936))) (q (q (w 0x12ec422c1770285 0x13dc1fc83cd131e 0x12ee1d18d0f11b2 0x69c0e886a1057d) (w 0x3c3ef914d0976 0x195420183cd131e 0x13dc2e183f90ca2 0x7461d18d0f11b2)) (q (w 0x13427b84b9027d 0xfe42dd849b07be 0x74446c84f70746 0x18e434a41d19a1e) (w 0xe8c0e89000879b 0xc24422888483a3 0xe0485d43df8e0e 0xe0635c86c30dde))))) (q (q (q (q (w 0x17c41128b79119a 0xf7c0c485990baa 0x10fc46285bb117e 0x148420484751196) (w 0x40c80089890b8e 0x193432384f70746 0x35bc22588d90ca2 0x896687849d03a2)) (q (w 0x20fa1efc4f71089 0x15dc31685f50d72 0x19ac48e88810dde 0x1c1c18483df1072) (w 0x166441e818907c2 0x1934323914d0be2 0x12e4290844b11b2 0x1944236843f1ade))) (q (q (w 0x102423585bb0746 0x744687849d083a 0x58c64143df844a 0xe040d444758aea) (w 0x17d42cc883f1aa6 0x9ac317862d0baa 0x213445a88b71002 0x16ec1ef800f08ea)) (q (w 0x1024235843f08da 0xe8c29084b9083a 0x1944326864709ee 0x12740e88d6f0896) (w 0x6a6112866b1a1e 0x4002112c2570d3d 0x153a0d4c3a30352 0x1024527841f145a)))) (q (q (q (w 0x1aa21c0c49d0c9a 0xf7e3268553145a 0x22b43ff826b0c5d 0x175441d80031096) (w 0x170c1c0846d07be 0x13dc1d181a90b8e 0x172c0e8844b0936 0x22ec2bb8a828353)) (q (w 0xe0642688b5116e 0x15d42ae8acf1111 0x148422588e10702 0x238437743819066) (w 0xe0435c88330006 0x10fc23685bb1076 0x10742e3840908d6 0x35bc2e581a9191e))) (q (q (w 0x195424e849b03a2 0x6a659586470c9a 0x1ffa0e8c5452189 0x1344cc438182ce) (w 0xf7e3228bec809b 0x3a20ec0031065 0x2a5c5eb446b81fa 0x364c481846a88eb)) (q (w 0x1a5c3108ab488d7 0x2f4c6d2449d8d36 0x12ee72084b98256 0x64a27bcc5721b1) (w 0x126c82c454f992e 0x1a7e3688cc68c8b 0xafa350c0390dfd 0x44f20d0c3310342)))))) (q (q (q (q (q (w 0x14b42928209179a 0x31240b4874d06f2 0x82633983091336 0x154c197817b1f51) (w 0x211632c8c6e8fbf 0x994158820f0c51 0xec7104849860e 0x21361808fb89097)) (q (w 0x994314821306e5 0x24ec5378be690a3 0x232e0748f62910b 0x23ee75385d91109) (w 0x240e04a810b02c1 0x3d9248ec2051385 0x116c31349898862 0x269e22786269333))) (q (q (w 0x4e2516c4e718d5 0x12d203ac0750232 0x2c745494a8398ee 0x3c32549c65b09ca) (w 0x2ad62fa91251bf6 0x2b3e1c9845307d5 0x3f1a581d07906e9 0x1934267857f08e6)) (q (w 0x1bf47328de288e7 0xfcc24980130252 0xe4c2298ddf16b2 0xef41098dd1140a) (w 0x14ac5978be513b2 0x2c7633985590abe 0x1d2c31a878d186d 0x3c32595cbdd0d6a)))) (q (q (q (w 0x3cba5b8cb950456 0x2a4a5f2c4311dde 0x492549c5b9080e 0x68c3858965152e) (w 0xd46e84be7834e 0x31be3018b2497db 0x130e33484a30985 0x325a647cc9d001d)) (q (w 0x740c984910726 0x3a450984b1096a 0xb340dc8b7e992f 0x36248a141b999b2) (w 0x2dfe18491230526 0x1f542ee825b1e5d 0x1ccc39e86fb0ea2 0x1c1c5228ad90326))) (q (q (w 0x2cbc31b86750cee 0x331e89180eb0612 0x2cbc66386391b11 0x3ac7474cc78612) (w 0x2cf483884930072 0xe4c5228acf096a 0x3c9c6e84a4588b6 0x354e06e82be9a1f)) (q (w 0x1432548c5f51521 0x24cc355450d88b6 0x15343648bbf18ce 0x2ade2718ab69267) (w 0x378e419896702a1 0x388640681a90851 0x190c732c64d099d 0x217c55b4e8f8d4a))))) (q (q (q (q (w 0x2ade36f856b1c42 0x311636f84e31889 0x17a4622817f148d 0x237c4184e218dbe) (w 0x3a3c777c2ff1a4a 0x150c55b86df0796 0x1aaa747ce2109c6 0x3a3c62285491dde)) (q (w 0x2adc36f85431c42 0x152636f8fbb0852 0x1b7c2a2817f0b05 0x136c20e8a0d156f) (w 0x30346f14a0d956e 0x388c4104ab7901a 0x13ee55b8a0d09f6 0x283427d8c0d0851))) (q (q (w 0x2086782883a89f7 0x3972506ca0d1061 0x161423887f300d2 0x1b7c27d868b1f92) (w 0x3d743f94ab7941a 0x3a455b8163030e 0x152441784fb141a 0x216462f44fb96ca)) (q (w 0x13ec606818512ce 0xc36b883a90b3 0x20c427d8d251066 0x136c8098d168daf) (w 0x190c32686d71d02 0x1b7c41885451296 0x410c239454589f6 0x337a36bc64d0c86)))) (q (q (q (w 0x1b5c27d8d250dbe 0x1b7c0a784fb1296 0xa8c69282ba829f 0x28360cd82c08daf) (w 0x205440f8ad50fe1 0x53e2a6814e956f 0x1b7c4e0857907ad 0x11220a7c14f09f6)) (q (w 0x2db43a943d78be6 0x1a046928cde8af3 0x1b7c27d854d1296 0x11c405181609297) (w 0x8840d3817f0b0a 0x349435580dd1782 0x100c36f84fb0a9a 0x1fd455b40a39296))) (q (q (w 0x24f40bf858508e2 0x1b7c2a6854910b2 0x28c4a5814f104e 0x13ec692854d1a76) (w 0x28c4b385448147 0x53e1dc8daa8147 0x8861a48923138d 0x208a040c081104d)) (q (w 0x13ee409881f21aa 0x15160ec866b15cd 0x2ce40cb8a970fb9 0x97614f825d140e) (w 0xa7c331870305a9 0xbc617882d48a93 0x1e5c4fa8f011a0d 0x19cc77e85610ac6)))))))))) (q (q (q (q (w 0x1e8c47147f58bea 0x366426848598f36 0x16f62de882691c7 0x192a491ca4d0d2d) (w 0x119c413494b89c6 0x2ed42568fb888cf 0x139461249c18606 0x293614f865d154a)) (q (w 0xfcc1f580130d41 0x2ade4f28b088d43 0x28d2573c52b143d 0xc2476a901d13fa) (w 0x2bfc7f24a358526 0x30544344b658692 0x229c7b588b296db 0x305686688829783))) (q (q (w 0x3096434807110d5 0x2122622c4e721d9 0x28d436188390be6 0x28d614982c90676) (w 0x21aa0cec19d104d 0x2cc262fc0a3004e 0x2e4266fcb151c0e 0x2c7c3194b9188be)) (q (w 0x2b741938cb8963f 0x4647564cb9a006 0xb0265cccb909c2 0x2b5a68bc105034e) (w 0x139c0a18d3b864e 0x20cc0828835030a 0x1f6e3ed88269b33 0x3a6f1c3270581)))) (q (w 0x36661938d992102 0x198483990931841 0x3a0634e84749c43 0xfe2747cddf2031) (w 0x20fc425083e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(3,220453289377796),(15,66498889919009148279898245),(19,139103321989303),(20,6936718953624573739141),(21,116561655931021),(22,38084963779533401053650969),(23,8117549285463603429509),(24,108312969494662),(27,21442154627079),(38,9076694405056833142919),(43,508946894765039623),(55,255041945181172799619350069264),(56,8120885333),(57,33852062992223840661471248),(58,7932820611758059298951),(62,1121520012542263444),(64,80274080735272),(72,4219236426774196490002951008534662),(73,69827377356839),(81,139103321989175),(82,9372053975568166846516),(89,74355948493304302285168775),(91,29017540436006924517302316),(92,1819489987813892140),(101,25692330268202602261020678),(104,1148557008301646037),(105,1148536666664902803),(109,15503646772),(118,562985691509088288),(120,3099287203109908037636),(122,84122639949876),(124,10000425012),(125,123709555384467),(126,117107988783156),(128,1121514514984083508),(130,84122639835188),(132,1080995317645107374),(133,10000310324),(135,8117526754821082808372),(136,117107988668468),(145,9408708775686329204896),(146,77380661375795979873607830),(164,77077138554231571474866308),(167,77380660758732454326886441),(168,139096341798996),(183,9408947495056700874935),(184,141304224555120),(193,123705863905296),(203,95119098552372),(205,92919806599220),(206,11073388584),(207,1035875747950420009),(208,801735851360952372),(209,11611185204),(211,11074052148),(212,14295834777),(215,1139537709519003701),(220,19345100784849024109084679),(223,508929300297359377),(224,4021678473083544305710),(225,4132561602807366795308),(232,9335047914476721348704),(233,14228070487),(234,9408879927867479810249),(239,508950741579571237),(252,220455974060076),(260,4686035998006323879961),(262,10773132748769539981316),(264,138544975421525),(266,7674732831760427630725),(267,8855301943827497287845),(268,3579051198604076458009),(269,9445872497404247769121),(270,572013783363952695),(272,572024226576769071),(273,3099161102320341663748),(274,508963388110790697),(281,572013781216280623),(284,61026586763311),(285,68725651234869),(288,594278926820349147665411408005),(295,16040190086),(302,9408979006507378352180),(304,1126020866947776659),(312,9408852905719624179910),(317,139104395731121),(325,72845455346594921403482248),(327,2515288688985080321183351654653972),(334,342312608973602825),(335,12282388532),(336,12550823988),(337,12013690932),(340,5111711973284187454607561032073269),(341,2662693),(348,103366039732276),(349,103366039601204),(350,97867541938228),(351,846774597487591476),(352,103365100077108),(359,9076766467048917590183),(360,9335137985368415305780),(361,104465886920854),(365,11610923060),(370,116551789518869),(371,16643711061),(372,441403896880578610),(373,1459209714809741316),(374,563003834994483255),(376,609123627825693951110115786888),(377,103364026220596),(378,138001394286764),(380,9076662876008936013876),(381,1153061708849701019),(392,309519165997400627436425879556),(396,4686036000755103023157),(397,9408663729242681434164),(398,2292135137996567806704209902288928),(399,12685107252),(400,139100906020916),(401,16980091054),(402,106115557072948),(403,12953559092),(404,1153054010859290769),(406,81919790997589),(408,12684992564),(409,139100905906228),(410,16980090932),(412,309514329667076999896604573728),(421,787368252881775604444546121774),(423,1432213955031851062),(425,106115690905654),(426,1035937871296913449),(427,1153027619761160337),(428,140200686117036),(445,15100813376),(446,571992890830880815),(447,2535529008627396288674104045092910),(448,7895855035226115022873),(449,65289853454961072554352700),(458,9445872497402972512308),(460,27203967239142594794635270),(466,4685720721841541390354),(468,1040449723704950919),(471,1769943792292634630),(479,1121514519010640005),(481,60480052453383),(486,68726724984883),(491,936862535235256431),(494,347126234128313063458570337420229009883270),(495,140203706310846),(502,6612318096553315727870111797805062),(511,83568588398613),(512,224306412503116),(524,9445881489758484693044),(525,463918595274424375),(526,139102583955577),(527,8744729581171271843976),(528,8855513638850856026253),(531,1148548759615365286),(532,1753300),(533,138554573168781),(535,56631426162767),(537,62129655373872),(541,77078097870500593183211686),(542,9445881502405955821775),(546,7674777889197714972805),(547,1787969185918369801),(555,15052948532648913477649),(562,831929559901807477600748306448),(563,103366374359080),(564,1148557009911996468),(565,968391031362994228),(569,5192918378791973311432973396672727),(570,968378385771298868),(575,9445818456959310553289),(578,4685981958110337048617),(580,1080987069898621072),(581,309512213788597724866498904108),(588,14351972260597132320786),(590,37783101291039164658663484),(594,118207768879236),(604,1842001387404394521),(605,309519165554809374606010613785),(609,118210789040275),(614,1035947224730230935),(616,118761685827734),(619,1013428127551529110),(634,1121515618521759816),(635,309519165554809363060064665606),(637,623994322433242836887278977048),(639,1148557009912299708),(646,4575301488171192819785),(647,3542193743102302847003),(649,140204711608374),(651,38388006873149258003284014),(652,121508518387858),(655,139102583201876),(665,1315075283132653589),(668,4685968447310448222249),(670,4685981960860659458085),(672,139104060399804),(673,123709488275657),(674,72540013797894331451121681),(676,9408663729243553955892),(679,27203708975702418741567492),(691,12913288373875654639676),(699,1080969473349263401),(700,1480759518735630159382039777918980),(708,1153045214430691473),(710,26106183779),(712,1153060607123562689),(714,972894631594598548),(715,1108009217821417670),(718,3800421132488487018521),(719,1139537163924217958),(727,38388006963242141405921340),(729,5172633493308279918695128054947990),(734,1892392),(749,1148557009912258713),(759,1153060606586601646),(772,38085258954455229361668140),(779,391853303446970375),(782,1139534963693428788),(789,10805780496),(802,1013428677844312217),(805,1013430876934578321),(811,1148550411231920273),(819,123709488275508),(830,1121520017039098049),(836,118211794960436),(839,563017579627978772),(844,8264825944947502260245),(846,106115691372596),(847,1148550411231813822),(848,15089796980401340850194),(849,414377898989232148),(855,418877101442629640),(859,1148541614467752086),(861,558497486722416716),(863,140754603065534),(864,963868736682508340),(875,1139516818530132020),(888,2804229396311381688324),(889,213856219611140),(890,216055242866692),(891,218254266122244),(892,414377898519330836),(893,213858904293420),(894,222652312633348),(895,224851335888900),(896,7748326147773932134452),(897,9408699765737355640884),(898,1787958190802116614),(899,563000534983155748),(900,56629077106735),(901,1153061708514123948),(902,508942495712141344),(903,2361467000100808409132),(904,2576175538828948004834630107996169),(905,10847144912742462414854),(906,382846105198592005),(907,85222285688964),(908,3318037),(909,1148557009711014108),(910,17531453724441157293981700),(911,2875675),(914,21104030014086741649686838333868679172),(915,3350811),(919,3318049),(920,51132458672198),(922,3219749),(923,3252517),(924,6715299436706505596949),(926,3350821),(927,105562780147732),(929,3252519),(930,6494042136800291659911),(931,436899746289295377),(932,139099228020788),(933,216057927548972),(934,572024227247915055),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(943,3350833),(944,216060075294796),(945,1842018978516606982),(947,572019282331172911),(949,27808430148951558582378502),(951,3350845),(952,3187007),(955,4648863265240792809516),(957,1974374),(958,1040437629076996246),(960,3219781),(961,3252549),(962,1153061709118185655),(963,3318085),(965,3187015),(967,3252551),(968,19647332239752681201336345),(969,3318087),(971,222657145061452),(972,1801487135586017298),(973,217709342736460),(974,26643054691),(975,27381252195),(976,26374619235),(977,33853465129440271045066768),(978,554003234219024457),(979,3318097),(980,906210194089666827543739220009),(981,1646704),(985,3318109),(986,572024230469156911),(987,309513120224451282288920018948),(989,9445818456959310487712),(990,3318111),(991,18135842856281024290144260),(992,563017027187785773),(993,917576),(994,4685981958110806876222),(995,3219821),(996,14905541237437054328885),(997,18135842856281025699545094),(999,139646366089276),(1000,3285357),(1004,20937612838337926415639070233078210578),(1005,81373725884456),(1006,1148518522240204950),(1007,1139527816666292357),(1009,35737819275296),(1010,14647106647829904506884),(1011,508942496181780497),(1012,824242854582960260),(1013,824251650474549300),(1014,1153061705292841113),(1015,1139543209829392544),(1018,4686036006804967317569),(1026,8855337954478413062225),(1031,1080933736470208585),(1040,983142),(1044,1035945576267448422),(1056,9408947467562064339014),(1057,123708011634800),(1058,140204713124060),(1059,563017027993190445),(1060,4169459592355054501933),(1061,21460573363691889757585447),(1062,35738087759892),(1063,56629546967087),(1064,508967235394977837),(1065,1157557610485874752),(1066,139100905013300),(1067,140754468700334),(1068,2271867587300460226150969687719952),(1069,869299194305052817),(1070,103912238178389),(1071,106113677393944),(1072,563003285440184340),(1073,633902377621486702609304911924),(1090,309510702373046261654355296300),(1105,631423777459965944126303174809),(1125,3136275291041106698257),(1128,7969817686545534189713),(1129,1107989974219931700),(1130,103365435498548),(1131,563009333223923780),(1132,110511187443849),(1133,1148541614803255489),(1134,382838957635182617),(1135,382838957366747161),(1136,106114818711604),(1137,68010121106634758943932566),(1138,56629546901542),(1139,46732801212441),(1140,2576009637332894140240437096529924),(1141,572024230469492798),(1142,140754603065555),(1143,869299194304921649),(1144,8117549265121833009292),(1145,69826370871351),(1146,14295408774),(1147,9445872497405791477908),(1148,4161200181),(1149,2576175538828874190838386907365422),(1150,95668518723636),(1151,1148536666665402518),(1152,972894631594893445),(1153,8117414157132810461236),(1154,1148557008704340161),(1155,1013430326977044532),(1156,1157562001888608320),(1157,27203967239144241109204998),(1158,432395048022818892),(1159,106113677860960),(1160,4685981958111545188425),(1161,2535581007852366354115609531727927),(1162,77077323008161509956657305),(1163,37783101318059662709833774),(1164,572025877320769606),(1165,977365238222078024),(1166,270246217769164845),(1167,69823436044572959950012569),(1168,4612240023311276949550),(1169,65289853517990025115435029),(1170,9335115447577726976145),(1171,10805780544),(1172,10268876852),(1173,135802303709236),(1174,106115355779241),(1175,1013427027905683604),(1176,30240126828564),(1177,1148557009039925463),(1178,1639371844329447468),(1179,1153060609002799292),(1180,17531453764975203342032917),(1181,3320765255823988736044),(1182,136904298913985),(1183,140754200232119),(1184,12617670708),(1185,1148541613930717359),(1186,117107988676660),(1187,968384434159108228),(1188,563009331411722260),(1189,1013430876867469457),(1190,990910679707459732),(1191,1148522370866495638),(1192,77078356133924276428005582),(1193,40133852299271),(1194,31131979875570177766735876),(1195,105007722922016),(1196,25389656068923175989297158),(1197,14832804046),(1198,105015844151461),(1199,972894631259349139),(1200,9076622334266440728708),(1201,139100503089204),(1202,140200551833772),(1203,1753173),(1204,7121204412059384610868),(1205,10805780576),(1206,1013427024415604872),(1207,972895729294295190),(1208,1139547609419489463),(1209,79169199546393),(1210,16980353230),(1211,46733808001044),(1212,140204444418241),(1213,1153060609606819892),(1214,972883632652877876),(1215,968374536339898420),(1216,100615582834820),(1217,1153060605781213337),(1218,119861063303365),(1219,1139547609352380569),(1220,123315045791160496154050604),(1221,38388006967750140556378167),(1222,76472860098354195905847430),(1223,117108257235078),(1224,64987179116064012466552977),(1225,508942496181854240),(1226,6493974569610265034885),(1227,105562780213273),(1228,508967238280945737),(1229,69827377725500),(1230,571992890495336480),(1231,571992890495352870),(1232,869298093920936096),(1233,84122639843460),(1234,10268876934),(1235,508967238280798281),(1236,972865490711019653),(1237,16979533911),(1238,136903963369685),(1239,7121222419309793493125),(1240,990895282383364229),(1241,9445881522749001490639),(1242,900803498021822473),(1243,77077323008161510090875033),(1244,118761685827763),(1245,3320792278522472734724),(1246,139100905914420),(1247,959382182504931349),(1248,4612068862333228113973),(1249,32989040255012),(1250,100616321007668),(1251,34088551882790),(1252,7674768860557446594696),(1253,13825794191),(1254,10000318516),(1255,77077544414123640489361580),(1256,100064081485877),(1257,3320765255824928448516),(1258,571987392802971689),(1259,139100502925364),(1260,69827377856604),(1261,54431530385428),(1262,869292596228595764),(1263,1153054008711504032),(1264,4612100396326712680473),(1265,508960090381426720),(1266,140204578291884),(1267,562985691106377760),(1268,37783101264002721608179737),(1269,508942494772543496),(1270,508960089106333704),(1271,4169401049959085973529),(1272,4990007617582793154327145496256537),(1273,3691421734),(1274,563017031214440493),(1275,4686036006802416959543),(1276,5192928282312693481384989466533980),(1277,633899656173320000190058741935),(1278,46733271146501),(1279,238718270792998917),(1280,68727664648261),(1281,4132561606655657492524),(1282,4132561614353581309996),(1283,103366375276596),(1284,117109934825524),(1285,382836208453320729),(1286,846769648611401780),(1287,9408852905719489896601),(1288,9076694401208206639236),(1289,414377898519330841),(1290,27203708975713965157310508),(1291,32989040254996),(1292,562985691240636436),(1293,508960089106333764),(1294,495452588020785190),(1295,563009333223923732),(1296,328801260268757017),(1297,88512363921416),(1298,106115557081140),(1299,12685000756),(1300,68725651431484),(1301,563000536661000252),(1302,1013428127752708249),(1303,382843355278901268),(1304,103366375022644),(1305,97868145918004),(1306,42374213577184145856067669993642696744),(1307,18135842874295424141959174),(1308,105559626096665),(1309,900799097895395409),(1310,1013428127954141332),(1311,60480052453449),(1312,1139548159443697837),(1313,1013422626838839429),(1314,18777414486429685263587256680030216245),(1315,9445746393866841956512),(1316,247727118711201797),(1317,972894631594459229),(1318,9187491976833297080372),(1319,139103053717710),(1320,123709353566356),(1321,5570486310),(1322,463918595274367017),(1323,563000534983155732),(1324,1107986123713929267),(1325,990910679572750469),(1326,1013430876733325513),(1327,66498779337643682792120370),(1328,7969961814378463568007),(1329,179778674761804),(1330,140204712763580),(1331,33854018585804027250196524),(1332,118211795673241),(1333,563017031214342189),(1334,567503036843933772),(1335,37782363340203724858834988),(1336,79171347292193),(1337,436884902009708561),(1338,17046446167),(1339,97866468073524),(1340,1153045213624377377),(1341,77380587593326033843429396),(1342,972895731307806868),(1343,328789163828887577),(1344,60480052453446),(1345,8338666971585164517396),(1346,9445881489757880590388),(1347,508946894765105169),(1348,1153058410315129045),(1349,106115691372716),(1350,117657945956485),(1351,77077544414117043620905126),(1352,2576145825246096493595024995975200),(1353,1121520016971981000),(1354,972895730301067411),(1355,118209782145156),(1356,4648867771589668995111),(1357,38083524784862569146236972),(1358,9408965501208202059959),(1359,1837535725022232626),(1360,12953559214),(1361,1153045212618424494),(1362,1107994922022486151),(1363,38387490413869084560539692),(1364,7231862351355404419205),(1365,495452588557656105),(1366,972869339471618183),(1367,7969795168547397214260),(1368,1148550409083945012),(1369,1153027619761291424),(1370,572019281995890735),(1371,631423775983996708803173810224),(1372,9445818456959042052256),(1373,1153045214363582624),(1374,609136019573621941037767655577),(1375,972888031169290373),(1376,4990062091780815136696132941717512),(1377,4990044759106894406187790411268144),(1378,972865490711134341),(1379,972894630654484501),(1380,38083524775852071222394924),(1381,508946894630887441),(1382,9076811512392852299977),(1383,436895898267099206),(1384,29139474259987),(1385,1148524020133937318),(1386,9150665986597812772881),(1387,103363288014900),(1388,563009333223759925),(1389,508960090381033489),(1390,968391031027605556),(1391,124807187562548),(1392,544758604907044910778602954773),(1393,124805576818740),(1394,77380661380295732351074477),(1395,563009333559468052),(1396,7969961814378463568020),(1397,36876001039406278252265522),(1398,9372026932528314458153),(1399,56630687973449),(1400,68009493737162027396350088),(1401,495452589698654246),(1402,76775866208404961529856052),(1403,1108016912255041711),(1404,9445881522745175892020),(1405,1107986125392363572),(1406,4685981958109867147281),(1407,572025875844210733),(1408,1819489987679658030),(1409,35738289020960),(1410,100616455241791),(1411,572019282331623472),(1412,77078245480459434185064496),(1413,1080943079768596521),(1414,1148518521837371444),(1415,1139534415213011127),(1416,1121520016569147575),(1417,6494006103054195196039),(1418,1121500773101920308),(1419,77380144799408472895103136),(1420,8855337958878606925848),(1421,1842040971433844782),(1422,314474553042884143590664642606),(1423,633898146602546530435076145214),(1424,7969952822022145908869),(1425,21104030014089462360109902238228889646),(1426,69827377872958),(1427,9445881518900374913196),(1428,309519165997544756919897989124),(1429,2576138397605417973879515526840364),(1430,138004548583588),(1431,563017030140862524),(1432,1121500773102043188),(1433,6936714396142232043541),(1434,4169401060404647960601),(1435,7047444454062500708488),(1436,103366039478324),(1437,8389353532),(1438,508960089106317320),(1439,382843355748802580),(1440,1153061709319946430),(1441,106115355779217),(1442,1837530776884428881),(1443,77380661420849012738285638),(1444,508942496047636512),(1445,4575283472122610548780),(1446,4161200147),(1447,77379554458557169306640404),(1448,53332421550148),(1449,562985691106353184),(1450,572017632728301606),(1451,5570543671),(1452,436895898267099168),(1453,572019281995743270),(1454,4575080794195117850668),(1455,4575067281746565644332),(1456,382828510462550021),(1457,463924642386993193),(1458,14905541237433698803765),(1459,1148536116775346377),(1460,30239925542919),(1461,7674750854956036792453),(1462,9298113876332685008950),(1463,1153027619291512985),(1464,572017632728195119),(1465,508960090381459488),(1466,1842018979590438937),(1467,40134926139417),(1468,572019282331623504),(1469,12953329680),(1470,4612122914325856264217),(1471,37782326446708430412881960),(1472,37782916774043436552929324),(1473,5111781310923520682971924109066400),(1474,175375997321260),(1475,4648867771589467684908),(1476,4648867771589669011500),(1477,990910679573217301),(1478,9445602263832203878449),(1479,68725651243067),(1480,508966136420245521),(1481,1148555359906619582),(1482,69827176046639),(1483,279807697290302658488111005712),(1484,33852284393686771224117264),(1485,2576143337577404545406726624821264),(1486,127008023158985),(1487,1842018981737922585),(1488,1108003720128962710),(1489,1148557009375387855),(1490,1567320846489067599),(1491,1148557009375387838),(1492,1139542110049198132),(1493,1148550409084133428),(1494,463909248687333417),(1495,508950742586286127),(1496,247725470450524196),(1497,68725651152941),(1498,68725651284027),(1499,56631426146377),(1500,2068956826090948387987620001529860),(1501,105007051849766),(1502,31133160660864922755940356),(1503,1148557009174143191),(1504,139652339761278),(1505,1157494381789184064),(1506,1148550411634352318),(1507,990910129817288852),(1508,103908211408928),(1509,360328107062009881),(1510,572025876515348512),(1511,436896997912944648),(1512,328785314934104084),(1513,22542136057863),(1514,22542538678277),(1515,968378385771446324),(1516,77077913200375332196450464),(1517,990910129817288756),(1518,69826370846779),(1519,1148557009375125556),(1520,727939572700690847966047551493),(1521,1837521980522930254),(1522,62129789591597),(1523,9445881501854052163636),(1524,1819489987478298665),(1525,1148557009375043636),(1526,4981035277801776291860),(1527,90712930852872),(1528,7969961829224622252167),(1529,31131979925116371073122308),(1530,1148553161084510380),(1531,117110941868084),(1532,463901000940683272),(1533,508967237542346769),(1534,116004651442244),(1535,7969961796233165856806),(1536,1153060609002537147),(1537,88253983147315782721110020),(1538,222659628245068),(1539,217711825920076),(1540,1576329145054052430),(1541,1121517267924459668),(1542,1139534415212847257),(1543,906210194089666827543604756526),(1544,77078097834465200302645448),(1545,137999716352052),(1546,623994323171292798251346698293),(1547,117110941712436),(1548,981902929958609095),(1549,562985690569449504),(1550,1040449724912705686),(1551,463901001410486308),(1552,9445881518900308132059),(1553,7969916788280344584325),(1554,963886880704634934),(1555,972895730502393991),(1556,1040450275608043652),(1557,8117490733720645304465),(1558,117109935161396),(1559,252565763055637102942576877574),(1560,13221093449),(1561,53331616145476),(1562,364831706756415513),(1563,98531513046213137300832328),(1564,1643855650264489988),(1565,309518863323345474195628040217),(1566,463906499438460975),(1567,56628540227591),(1568,255033179546539802133392408580),(1569,7674638256168252850309),(1570,1153045214095065241),(1571,631423775983775994486872047654),(1572,563017030878896181),(1573,1076486768202145926),(1574,9408960997608574746814),(1575,123709890928846),(1576,2535581007850779731441294495596550),(1577,1121528813467656345),(1578,4685909879624235933721),(1579,2147688453),(1580,1139547611433017560),(1581,140204444491929),(1582,1148538315999994006),(1583,1139534415145738326),(1584,14610384306913283522592),(1585,1153061709319946433),(1586,1139547610023387289),(1587,1148557008301646014),(1588,74356907723996135383269511),(1589,972895731106373785),(1590,626472622134718654160500687036),(1591,572025879065509935),(1592,972865490711093381),(1593,77078245453459832895398071),(1594,7969961822626344386713),(1595,124255820685381),(1596,1108004270018576531),(1597,1121515068900688019),(1598,508963389319012425),(1599,9445881489759759859872),(1600,6235720156976914792583),(1601,972865490711117959),(1602,562979093835259945),(1603,69521167673662057521537171),(1604,720660063086321797),(1605,9335065899184054960180),(1606,7969961830873688367239),(1607,97866333863988),(1608,1085491219885859022),(1609,140204712829121),(1610,77075957800455975623360564),(1611,227806659780197648862900715545),(1612,120960709206217),(1613,1153061704621768876),(1614,11946467380),(1615,1013430876733251732),(1616,9076694401206528942132),(1617,1035925232349929606),(1618,9076667379610442629286),(1619,4575080794195117850661),(1620,12282339380),(1621,563000535318634528),(1622,4575080795294830805029),(1623,77380661308242536896733344),(1624,6107602964),(1625,77378373745313420347080756),(1626,15053106167432971141196),(1627,990910679573217413),(1628,968391030826278964),(1629,53330676228116),(1630,9335178538107838930996),(1631,990910679573143685),(1632,963886881375723584),(1633,103365435621428),(1634,1117010369560707136),(1635,309514329667054479149688594472),(1636,8523368657784918974599),(1637,77379554427006128426557500),(1638,1153060609002799297),(1639,972895729965277236),(1640,140204712886465),(1641,37783433377460240830177313),(1642,7969817682696907849860),(1643,109960827248721),(1644,4094124087),(1645,1112515566226948150),(1646,1787975236655292420),(1647,75263528333258758529654836),(1648,972894631594926228),(1649,9408879927867479834831),(1650,436884902143926289),(1651,572025328839942191),(1652,549493036112338997),(1653,1148536666665402503),(1654,4686022496006085025847),(1655,1013428677710028948),(1656,1108004270019068039),(1657,136903627808903),(1658,53331213099025),(1659,77380661420850671200813262),(1660,1139529467276443801),(1661,139102651064473),(1662,56628540252201),(1663,138003206561927),(1664,97309530816520),(1665,123709353959572),(1666,1013428677173125280),(1667,572025879736934462),(1668,436889300593090577),(1669,3542162218454667067412),(1670,8302025743848468381841),(1671,119989282180510362326441990),(1672,174278633439308),(1673,571992890830938160),(1674,1148538865957093530),(1675,103364361756724),(1676,1148550411231912081),(1677,69823350890546),(1678,69823350890549),(1679,2039880),(1680,1108005919353659527),(1681,508967236401635369),(1682,139101174472756),(1683,9334872225705963733044),(1684,6936696432327499325573),(1685,1108003720129036441),(1686,609136020532996765652872659078),(1687,990898031229607988),(1688,436871705521192977),(1689,990910129816936500),(1690,1108005919353659542),(1691,9445881440274957803575),(1692,140204712665271),(1693,106112067084340),(1694,77380661308242536896782496),(1695,140204713058524),(1696,91816133935174),(1697,4575283464424686731308),(1698,1148524020133838998),(1699,9999425544),(1700,959367336950964276),(1701,1148555909729673388),(1702,1139548160517439581),(1703,3136194219649938956308),(1704,30829748465705265861550086),(1705,846774597486805013),(1706,382836208453361689),(1707,1013422626436186257),(1708,106115422822452),(1709,4685981958109330333737),(1710,224307687694414),(1711,38386715538020300621275180),(1712,88859848212345678522023942),(1713,4612235519709502054470),(1714,117110270623796),(1715,83569393803297),(1716,1842018980395655174),(1717,563003285440069692),(1718,1013428127953748101),(1719,123709689569481),(1720,1153061709319946460),(1721,309521884936805635531355602950),(1722,1148538315999994054),(1723,2576175541549953472209375438929973),(1724,5030592243528567605032049909596305),(1725,1013428126947401881),(1726,56629546901545),(1727,123314603001751481291939888),(1728,1076464776828543126),(1729,143617669242685872977993678852),(1730,131957436235919),(1731,563000534983090213),(1732,563000534513369133),(1733,77378373754327766762922036),(1734,1153060609606770876),(1735,2029371555881054167044),(1736,121502545084448),(1737,118211795820692),(1738,563012080190726176),(1739,9335178463332792803345),(1740,7121132336868596826164),(1741,140754602025023),(1742,9408807865323961368719),(1743,1148557009375174839),(1744,1974392),(1745,140204712927420),(1746,1842001386330562566),(1747,311980235037594164794558038020),(1748,1139548160853287132),(1749,9445881440273816805417),(1750,508960089911697440),(1751,140204713058492),(1752,4649079440771954163756),(1753,14905541230836763238432),(1754,4612122914324513988633),(1755,9408924968811555397777),(1756,1139534415213011092),(1757,1013428677710069908),(1758,139104395993140),(1759,123709756711113),(1760,463893304023654407),(1761,1148557009711120609),(1762,40134926082068),(1763,5839044627),(1764,56630687899667),(1765,33539064520742),(1766,56628540219439),(1767,562985691710398512),(1768,3394583758416736583686),(1769,54432000286740),(1770,292756517445337105),(1771,567506335647252556),(1772,1148538315932745878),(1773,309510702373046268248740380676),(1774,3691298835),(1775,563017029335531597),(1776,16980287540),(1777,106113879146548),(1778,4685936901221664596009),(1779,279807093676060184251115978796),(1780,1747425245675167748),(1781,7969961801733610037300),(1782,8301994206003068993669),(1783,17047404641),(1784,37478951158557066876256294),(1785,2535581007851702181247616450461702),(1786,9335174032858474356889),(1787,1148536116573946006),(1788,1153054010859167904),(1789,62127776063527),(1790,37480869867659605177909324),(1791,563017029805154349),(1792,118761685573767),(1793,118761685328007),(1794,1040455223679312073),(1795,963853893275656326),(1796,3578997148809330630676),(1797,4685864849675141890092),(1798,123709689569425),(1799,1022438075987951764),(1800,1121515609998917656),(1801,64684910555972235048960032),(1802,30829305680793252013326340),(1803,4575211414528975290444),(1804,463924642588205063),(1805,8117549280517546090629),(1806,21761550277852453192908804),(1807,21762140573662811898560516),(1808,77380661281220387900211372),(1809,139104932864215),(1810,508967237542551600),(1811,222854899623056136559195734025),(1812,436896997912944708),(1813,222852783929048800919285923860),(1814,9445818439365111021713),(1815,60480052158502),(1816,60480052191273),(1817,1148541614467260563),(1818,572013781216305199),(1819,118761685704851),(1820,77379554481079565961142425),(1821,7969961801733610045575),(1822,968389931113570457),(1823,3542193746401240399948),(1824,15053106176229332672544),(1825,572025879736991852),(1826,62127709102121),(1827,217709812572236),(1828,8301958167859664371848),(1829,100615582687284),(1830,1148555359906357420),(1831,140204712927447),(1832,11953868506118054551622),(1833,9076870067985174806567),(1834,68010120926460533521105029),(1835,609136020643681736443536408710),(1836,9076766458802244731033),(1837,463904850171043881),(1838,46732801155080),(1839,29017540449518823783596048),(1840,292766963879583761),(1841,463901001410486280),(1842,1130538760897487046),(1843,7969952794534355206277),(1844,463918595744276548),(1845,508929300431577105),(1846,887253111956381721),(1847,314470926228392185669124931588),(1848,65289927223933414579273780),(1849,549493036447866899),(1850,1787996129121157170),(1851,720660063086248069),(1852,7969961814378463568008),(1853,968384431072133265),(1854,1153045213960863904),(1855,47833453936695),(1856,968380035038740532),(1857,689133216293068936),(1858,1842007985816510510),(1859,4612122914324849532953),(1860,4685909885668730912772),(1861,436884902143983641),(1862,4685936903971114770473),(1863,2535603291679103700820683603165228),(1864,238717171281231877),(1865,4169401049959085973511),(1866,9408965512754617655457),(1867,68726725238869),(1868,135802303840308),(1869,56629010030633),(1870,328789163828871193),(1871,572013781887410217),(1872,1035941177416278183),(1873,34156250045217882449068076),(1874,19647000139804861551255560),(1875,69827377856572),(1876,4686036006804967137335),(1877,382843355748802585),(1878,972894630453649558),(1879,7969714099905612619911),(1880,116004651442196),(1881,17114986961677228093904426061900455940),(1882,124257968168997),(1883,27203708975707365537128454),(1884,68723436593188),(1885,14647174208971610841094),(1886,34088820334630),(1887,4685981958108189401125),(1888,68725584339012),(1889,46730922057736),(1890,436891499951816712),(1891,69826370871355),(1892,1107989974220161063),(1893,1824010629938421776),(1894,2324505951910792208401),(1895,29017540436006924584230928),(1896,1139533859148005463),(1897,360328106927792153),(1898,562985691106394148),(1899,283753167957860360),(1900,212949263467218826628199448582),(1901,508942496182009897),(1902,8389492827),(1903,68726724976693),(1904,2535603291982183741980529763196974),(1905,77380661366794279854874822),(1906,1153060609606721729),(1907,631424382291869186307911057598),(1908,2576175538829759688598221079699511),(1909,508942496182009901),(1910,563012080190865453),(1912,62129789599789),(1913,508963389318750249),(1914,4169459609948582846505),(1915,47832446869511),(1916,30829748429675369062522886),(1917,558508482644123696),(1918,563017031214809165),(1919,123315045795677840750624845),(1920,1819524072808636460),(1921,572019281995808830),(1922,2039910),(1923,4575283472122610491436),(1924,255041339906525182220868722709),(1925,123709555384453),(1926,67627347927078),(1927,14905478154053499658272),(1928,1130522268021588116),(1929,207993573673852652391512604693),(1930,2535528999559530187260511503294468),(1931,56630687752199),(1932,56631426015279),(1933,7969952790685863182469),(1934,2398355985748178935849),(1935,414377899861377029),(1936,508950742452011053),(1937,1108003719122149526),(1938,88253614212431009995194372),(1939,1787975784867209222),(1940,22541666254855),(1941,1013428677710053536),(1942,98531217785703672605704233),(1943,7583948848),(1944,4612194978517299568672),(1945,37936372719621),(1946,5839142991),(1947,802219301633099083632540696625),(1948,328789163828887559),(1949,65287897906426778783727761),(1950,14905230449475850674213),(1951,563012081197621296),(1952,222855504012178968679329153063),(1953,16979746868),(1954,283753167957860388),(1955,572024230267854903),(1956,139104932864213),(1957,68725584339004),(1958,139104798056500),(1959,15101305038),(1960,4021822604766240997454),(1961,16710819925),(1962,37783101264013718066831385),(1963,631423777828923336450127544492),(1964,69825901027369),(1965,1148557009375469774),(1966,328780366661976081),(1967,314474250848322724232163868748),(1968,68726725025851),(1970,123315045791160495952724012),(1971,1130507972356915350),(1972,12953329760),(1973,712789),(1974,495452588758982663),(1975,508967235126427693),(1976,50583239294995),(1977,155037179813915),(1978,7969817686545534091396),(1979,29319661237469937213710406),(1980,1121517267924459716),(1981,722976025442998593239973699588),(1982,126447528517671),(1983,901257829469489385695336783913),(1984,1139547610023141430),(1985,1842034374364053553),(1986,50583239565331),(1987,1148524020133937302),(1988,8523409190181364228249),(1989,9076667379610442629270),(1990,26391030702085),(1991,963155133665348427029930410057),(1992,1148518521434718260),(1993,1736791),(1994,1139532215182164040),(1995,1892472),(1996,14905541204447678767136),(1997,292763115857453076),(1998,490921499461754888),(1999,1892424),(2000,102815344263220),(2001,224306412527692),(2002,4169450593401734242312),(2003,3652860698394811244615),(2005,62127776047141),(2006,9408695262138332397718),(2007,4612194960922965811241),(2008,9408979023553701273813),(2009,1639378441399410732),(2010,563000536660934676),(2011,153824745646608909613974662776849695023122),(2012,32989308690452),(2014,4685909885671885496364),(2015,508966136890007593),(2016,25692699257109127823933444),(2017,807160482324201356930176049158),(2018,292763115857379348),(2019,119860794851527),(2020,15101304956),(2021,139103322218702),(2022,382836208453361669),(2023,463918595073040425),(2024,328798509677707281),(2025,563000536124137532),(2026,436884902144081945),(2027,69826370822199),(2028,68726725247027),(2029,563012081533165641),(2030,835656),(2031,1153054008711504025),(2032,1153058408100192409),(2033,609131486839735705318500483206),(2035,9335137974922383663249),(2036,123709353918617),(2037,571992889958408224),(2038,56629546852399),(2039,572019281995685929),(2040,508942496047505425),(2041,8214690355266556165292223898001429),(2042,463909248888594464),(2043,4685756755037546512428),(2044,14905478154053365456928),(2045,238713322386694149),(2046,141304224686144),(2047,139654150996040),(2049,117108257234996),(2050,74962256316221865793487012),(2051,158880638222340),(2052,132504036884544),(2053,563017031214661709),(2054,1824004580007124998),(2055,129756533653668),(2056,29319882611911819633696838),(2058,382846104058011673),(2059,9445602263833949544608),(2061,8255103046),(2062,1751935993403334700),(2063,11953900034064225206341),(2064,563012081197359145),(2065,1148557008301678808),(2066,553996086185402441),(2067,9372080965826292457557),(2068,14942268071505056833607),(2069,314474553079804653335378083886),(2070,563003284903239712),(2071,7637744768020833730696),(2072,7637821338010592051336),(2073,1108003720128938137),(2074,4169428067157797052452),(2075,4612194960923569856553),(2076,9445746394417000407200),(2077,139654150996070),(2078,360328106927661061),(2079,3800358072196287201305),(2080,66801010715975157009186952),(2081,1040450275608510671),(2082,59927746158624),(2083,40134322102279),(2084,12818243637),(2085,846764701010518156),(2086,309503447969474753250602401796),(2087,562985691240636452),(2088,4648863265240792793127),(2089,1013427028107010208),(2090,4648867770489754763308),(2091,1013428677710053521),(2093,9187564039927376838863),(2094,120411020501140),(2095,135800693096500),(2096,29140346839060),(2097,136904298897532),(2098,563003285440143392),(2099,1153061708313092311),(2100,7969952822022145548340),(2101,140204712845505),(2102,9408979007059282010313),(2103,88254721147695765486141477),(2104,98531217821736868141146180),(2105,1148550410560610476),(2106,118209782268051),(2107,1040450275608510614),(2109,572010483352526873),(2110,11953868502269360668676),(2111,990910129816895621),(2112,103364361871412),(2113,77077323021672859131453593),(2114,255042852133814457168388366345),(2115,60480052543567),(2116,117106310848599),(2117,123708816695429),(2118,21103786568223535939442643953273323524),(2119,25389360857959355314749446),(2120,959370085729984564),(2121,1153061707843330238),(2122,571990141984759834),(2123,38388006891177951707627582),(2124,436884902009765913),(2125,14362288213),(2126,309521885379608566890307633196),(2127,110016382146546708460699668),(2128,140204578554060),(2129,2039920),(2130,1153045214162231489),(2131,4132561604457372418052),(2132,8855396532612066312278),(2133,9371900836136794628104),(2134,1144030862041358423),(2135,1144031967324389497),(2136,14363033721),(2137,9076770979995937505430),(2138,1035945576267456614),(2139,1153054010859167937),(2140,6936813529216345849996),(2141,7121222423158285549708),(2142,490925348289355796),(2143,572025875709927444),(2144,74356981655105213906362518),(2145,40047557410410626946114397745225777286),(2146,1139533865389334624),(2147,1974344),(2148,382841706414252057),(2149,14362337377),(2151,2990397),(2152,860271098221568048),(2153,136903762042976),(2155,38387564173816084314890272),(2157,1139547609352544404),(2158,66800088347237478248366220),(2159,123315045836211887536816206),(2160,972894631594934405),(2161,106114751733812),(2162,274853519207739438184538759212),(2163,279253416419860484),(2164,1153061707843231934),(2165,4611978786491718869033),(2166,1153045214162174105),(2167,4169401045560502591513),(2168,4686026990258722816076),(2169,14631419981),(2170,1787969186388189202),(2171,37783101241483074338103300),(2172,314474553079813667132507897902),(2173,9408979015305484943553),(2174,869283243667693588),(2175,4169455097550714748936),(2176,97926201500596290023645188),(2177,9445746396615486472337),(2178,37781145733485025370120217),(2179,8486074299786130366519),(2180,279807093676073700546348187692),(2181,1153045214162190489),(2182,1134976931260276789),(2183,9445881515601102069975),(2184,1153061709051461851),(2185,802222928558244474498941788230),(2186,72240992355726661814173829),(2187,972895731307413637),(2188,40135731388421),(2189,38386936966510877738696780),(2191,4612127419023585878035),(2192,14295408692),(2193,563000535318700052),(2194,572024230469304367),(2195,18136064248735107538690054),(2196,314474553079579449162203340806),(2197,5302198280),(2198,4612235519709502054408),(2199,2535581007851886648687804327264297),(2200,544997682218082321),(2201,633902378211994207990228148370),(2202,32946660030212864144220206),(2203,100615582834740),(2204,13429792697192867651637),(2205,110016861820450413839032364),(2207,216195324518277127),(2208,2576175541549990442262564948262970),(2210,139099563565108),(2211,139100167544884),(2212,4169324478868675223593),(2213,21103766337807413642610294070893183017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea212c69d10d9 0x6246804eef8ca6 0x209c19382c1070a 0x340609c805300f6) (w 0x34027b1c1890571 0x1362680c1191252 0x3a644b48655009e 0x3564100819713ba)) (q (w 0x23824b4c11900f6 0x209c0da82c70522 0x22da4b4c33b12d2 0x9441358b6f0c62) (w 0x14c02081e90b6a 0x4e477781891002 0x46449488fd00ea 0x25a445a83d90cca))) (q (q (w 0x25a445a85bd1a02 0x4d426a46319a02 0x16d402886511dde 0x4d608c866507b2) (w 0x14c03d8bf9104d 0xec45d6819c89ab 0x1460c484d500a2 0x6d416382910571)) (q (w 0x22d40288745104e 0x934125823f026a 0xcec08c86311342 0x243c68084251a02) (w 0x14619388331b32 0x320a09ace63106d 0x1440c284e71252 0x20c2028c8331b32)))) (q (q (q (w 0x34ec007424d8a56 0x2382212cdeb1c06 0x135669d800f0546 0x10c47086491e45) (w 0x5dc212813309aa 0xa8c15e44259066 0x221441842bd81ea 0x18c64948de289ab)) (q (w 0x1d1608d869d17ad 0x109441984eb12f9 0x1c5e08c871692d3 0x40124beccb91061) (w 0x28ac34d83910baa 0x2ac40d382c105fe 0xa24d0c52b0cd6 0x1b9c19386311966))) (q (q (w 0xa6345866b0ad6 0xb2c4cd81b52075 0x29dc160829105fe 0x3c4d08029034e) (w 0x45408c852b104e 0x2012014c97d0272 0x335c2ba48059476 0x14ac01481630302)) (q (w 0x1d14415402992fa 0x10944b489290052 0x1362014c0511066 0x3c08c81390086) (w 0x1d247a68655034e 0x24a40bb8f43228e 0xa6014883d1066 0x4e2212c0f50dad))))) (q (q (q (q (w 0xa8434382fd0e2e 0xd641c2892d03de 0x5dc3188a0d032e 0x15d20f7c929064e) (w 0x7bc41946d7900a 0x171401441ef8052 0x5dc6598d2e8e2f 0x15ac3738929064e)) (q (w 0x46464047458a42 0x10946928a0d001e 0x19ac8a28744884b 0x58c0c086d68e8b) (w 0x24b62e587450daf 0x109649689290849 0x1f3a36bc6d7071d 0x1d1487186d705fe))) (q (q (w 0x20f4335856b0dce 0x7bc38b85cb084a 0x20ec02888330052 0xe24150895c8053) (w 0x5dc31888e1071e 0x7be15082fc80a3 0x20cc01484ed199d 0xbf60c08eae8053)) (q (w 0x20ba212c64f0575 0x87c85d46318352 0x24ac0bb86c306b2 0xaec15182c1084a) (w 0x20ac7be82ca843f 0x80430a8cc3104e 0xaec14f82a10522 0x87e16081a3043e)))) (q (q (q (w 0x320a36bc5c9104d 0x420468b800f0cda 0x1440bb821f0dce 0x3dac6f0883080a3) (w 0x20ea028c02900a2 0x1c5e014866d83a6 0x320c09e86c10575 0x1440c28029098e)) (q (w 0x13cc27e87168d83 0x20d2028c0510d82 0xa410f86c194ea 0x405c15082ba8053) (w 0x14401481850dca 0x170c44740298582 0xa6193802880a3 0x87e36a841910c5))) (q (q (w 0x209a014c9290051 0x1b3c337407b80f6 0x31ec562800e8833 0x21da337c11b14c2) (w 0x19ba38bc06b1cc6 0x2bb438b466f89da 0x230c30f85c9104e 0x5dc33784191016)) (q (w 0x20cc32d84ed0b72 0x232220ccd1f1ed6 0x20cc27689790b82 0x3a20cc4191ed6) (w 0x13b463d8ac505fa 0x31c425242fd8302 0x20cc27682fd85fa 0x106620c81811ed6)))))) (q (q (q (q (q (w 0x26bc06384410159 0x1fc0c081fb0502 0x152c23c8e38815b 0x13b408a8c7a8883) (w 0x1fcc1358afc8e2f 0x1d1641385b9106e 0x17243a2818105f9 0x428c7b5883309da)) (q (w 0x20f217ecd1f0832 0xee45554419930e 0x20e42fa855d111e 0x418c41388330b82) (w 0x37d432c883f0832 0x1d162dc8837107a 0x1d1443b855d10d9 0x418c20c88330b92))) (q (q (w 0x37d432c86d91fc2 0xbf441881a9107a 0xbf617e88308833 0x20d43a2cb111055) (w 0x24f441a47cf85fa 0x6a4579888e90c7 0x285a470c1b50bea 0xbfc32389239246)) (q (w 0x23843718a890712 0xcec42f88631066 0xa409387cf1cb6 0x106433982fd09f2) (w 0x129220cc5c9104e 0x20cc7568103077e 0x106417e84f90aba 0x29421dfd0a31e0a)))) (q (q (q (w 0xefc41f44198206 0xbf617e84f912f2 0x63c1dfd04d13e5 0x40a41f747cf892e) (w 0x1d4c032801b225a 0x1f3c4988bb10446 0x125c24a8959060a 0xa4c6428b690c6e)) (q (w 0x1e5c22a87a88f9f 0x2a7c33986750d1a 0x1f842658aef086a 0x270c75c87530eaa) (w 0x1a361498c851762 0x19043398921181d 0x37743ce87e103b6 0xa4c6c1874f0eaa))) (q (q (w 0x14247d347a9831e 0x3b7c17686970bae 0x79a176c3050cee 0x45240d6825707ce) (w 0x32141dc82ed0f52 0x2f72176c7cf0526 0x97c3aa43e785c2 0x3a141ba8379067e)) (q (w 0xa0c11348639fd6 0x24b627389b691c3 0x3d1c4b4c43914cd 0x25f667387b492f3) (w 0xbc24c3c5d716f1 0x2ce401089bd038a 0x860cd829f0fd6 0xa7c16a81c5144d))))) (q (q (q (q (w 0x149c297909685e3 0x20fc41e80711336 0x25403f80be9343 0x45c0898247001e) (w 0x2c341788abd05aa 0xa7c1988a2712ca 0x1fcc14f82bb0cc6 0x58c0b58d671252)) (q (w 0x57428e86c2935f 0x11ec7a7861b0812 0x2c4c060828508e2 0xa1602380410132) (w 0x1a7c24189c90811 0x41742be8c2088f7 0x31423884830812 0x147472649b79c92))) (q (q (w 0x56447881fb0486 0x151c00680bd021e 0x428472640bda242 0x195c14682430892) (w 0x2f406080990136 0x198c2a39121136e 0x26482590b8817b 0x1faa121c1fd0662)) (q (w 0x198c17c451d820a 0x1474007811301ea 0xc6e406831b06d2 0x13f428ec66d1065) (w 0x13c5568d7b09e6 0x198c57d8f9103ae 0x26bc0b18835226e 0x2bc2027c31b101a)))) (q (q (q (w 0x29fc0f3882f00a6 0x1afc368883904d2 0x328c1b182470492 0xc6e41381ab03ae) (w 0xb6227ec9cd02c1 0x25cc33181630636 0x281a18dc04f053e 0x2a406187eb92ba)) (q (w 0x14ec2a5840908e2 0x3024d7c0990662 0x37642be80430092 0x20ec038883319e2) (w 0x195c610851b0d9a 0x43c0ae8831029a 0xd8c1988099135e 0x34331896506c2))) (q (q (w 0x11ec14680c48093 0x38046ec86bd0afa 0xa1403889e51066 0x20ec05e8a271062) (w 0x1340208047039a 0xc6c02482dd1662 0x58c1b4829f12e6 0x3a024c04f0cc6)) (q (w 0x1c0c0e482db01f2 0x12446982d9161a 0x5a441a8663053e 0x414c0e94049809e) (w 0x112436684cd1076 0x2ac30c85850b02 0x34542048a2708e2 0x35406b8d5702b6))))))) (q (q (q (q (q (q (w 0x20cc546800f1c0e 0x2c5405e866c81af 0x35c0268045007e 0x2f64198663053e) (w 0xcc404c87eb017d 0x11401f896506c2 0x90a05ec0d7017a 0x20ec3668c9b065a)) (q (w 0x14842a3883100e2 0x7142a440d7853e 0x1c44189121185a 0x35c05e85c91076) (w 0x2f61b4829f1066 0x1b0c2be824f2229 0xc7c89986851822 0x195c0ac88f1144e))) (q (q (w 0x25408589031296 0xf7c011859881af 0x2ac30c82150182 0xa34621402392ca) (w 0x55c3618c95049e 0x17c40118a2713ca 0x14ec7a78e0d0d3e 0x290c645896501ae)) (q (w 0x3c08580950486 0x25cc05e811d023e 0x5a402488350cc6 0xda40b1804f024e) (w 0x1266b388348047 0x36c011404f8236 0x201c03887fc817b 0x13cc28e40d78ffe)))) (q (q (q (w 0x58c03e813d09ce 0x2abc007407d9252 0x45c0898133053e 0x4e203ec16300fa) (w 0x24a40b1807d226e 0x43e538883480fb 0x20d20acc65d0149 0x1384865415b80fa)) (q (w 0x44dc41f8163027a 0x56e0ad8929017a 0x5646bc866915e9 0x58c494815b021e) (w 0x44dc03e8369017a 0xe545ad817080fb 0x234c57d81ab0676 0x47c334883712fe))) (q (q (w 0x281c00784290752 0x3d0c4eb8de1066a 0x56e14f883d1f92 0x1364537900d1d61) (w 0xb7c21c86030ea6 0xcec1b38b25108e 0x2a9441b88d315f6 0xa7c01a83a9023e)) (q (w 0x5c641f867306d2 0x1c020e6c0db03ad 0x235400780f90946 0x1c4419897f039a) (w 0x3c0858d28839b 0xd9c17b81cd023a 0x20cc4b9816306d2 0x15ac4d082ff00e2))))) (q (q (q (q (w 0x20340ad833b0d16 0x73605e883f00fa 0x3c04a8ad7017d 0x2bec125823f023a) (w 0xcec4d082ff039a 0x1a2c4b9856b02c6 0x56c038883302e2 0x2f403e880d107e)) (q (w 0x234c08e8c8e839b 0x1c44198171039a 0x1f4406815b053e 0x446a0b8c0bd107e) (w 0x266c75384170ac2 0x20cc10ac2ff039b 0x20c489086670576 0x56c2b5829f02e2))) (q (q (w 0x24aa0b8c0bd107e 0x1c44189121042a 0x56c0b886691066 0x1242b580bd107e) (w 0x1f4024417180fa 0x171c577882e842b 0x3d4c419424f906e 0x3c890811f1062)) (q (w 0xa7c51882bb1282 0x242142c1711076 0x120c2e680c5007e 0x8fc2e48d071072) (w 0x1f40b1833b0496 0x16e441b80bd107e 0x20bc861880e8123 0x3c08e88330b8e)))) (q (q (q (w 0x383211fc5b9106e 0x310c54684811526 0xbc411e8247047e 0x20f40488b1505aa) (w 0x20fc1428a27066a 0x85441d865d053e 0x1f40b88163017a 0x25cc03e880c8123)) (q (w 0x20ca048c09100fb 0x20fc41b88390f8a 0x3142408a4d105e 0x10402381c9042e) (w 0x2f40b18369001e 0x3e4085833b0b72 0x2bec2e08a27140e 0x1974598815905b2))) (q (q (w 0x24410a80bd053e 0x11e0b8883b00fa 0xdb44ec86211649 0x112c2c28ccb0a42) (w 0x32c42b2407d82c6 0x368c0ad883e8123 0x2d6a05ec83d066a 0x25fc46981ab0676)) (q (w 0x974010883f152e 0x2a5c46940218cd2 0xbfc7458b390676 0x844138b4904d2) (w 0x11c14f80db106e 0x3bd441740218cd2 0x20d207cc5f50b8e 0x8641e80bd0042)))))) (q (q (q (q (q (w 0x1b0205ec55d1069 0x26ac41d84691e92 0x20f401088330852 0x5666dc88308043) (w 0x2a5a0adc0470255 0x56c06e82f914ee 0x20cc3348369053e 0x20e42e0883b1356)) (q (w 0xfc2010c83d0042 0x18c392415b888e 0x856223812c82e3 0x31f424983930f36) (w 0x374c25884b51962 0x8f62e78826842f 0x444211fc0291019 0x167c41442478d9a))) (q (q (w 0x97632482ce8497 0x1eea142c1751911 0x197c4d9428d8da2 0xb6e3308c10859f) (w 0x32ba16fc07f1551 0x139c48a42f189c6 0xc7e2dc8cf68637 0x3292196c17b06ad)) (q (w 0x128c6434357853e 0xd9e368870a86c3 0x228a1cac4f31319 0x197463443a98cc2) (w 0x1126275891e87bf 0x2b2234c0291ce1 0x198438d40ad8012 0x11ee04a904088e3)))) (q (q (q (w 0x3b9a240c22f16e1 0x17f487c451b8b72 0x15261ac8e208a3b 0x16ca017c00b005d) (w 0x19cc3a6459f8cbe 0x17260ba8f3a8b67 0x3cda2e6c18f1b05 0x190c23945cf8bae)) (q (w 0x28cc17a842488e7 0x9f441342f58c9e 0x9fe13f882684fb 0x209a0cbc197104d) (w 0xa1c413427584ea 0xa261448826850f 0x209a2e8c5d1104d 0x172c41345c58b8a))) (q (q (w 0x16fe2df88268b97 0x209a13bc277104d 0x22441341eb83d6 0x23604688268113) (w 0x209a042c085104d 0x66c413407780ee 0x7b60f688268337 0x209a0e2c1c5104d)) (q (w 0x72c41341c7838e 0x6660cc88268397 0x209a0e4c1c9104d 0x7640eb41f183e2) (w 0x174e0ec85d283af 0x262a047c1d9011d 0x187c56a41d980e2 0x151630f85448be3))))) (q (q (q (q (w 0x18661bb879106e9 0x354a324c2992295 0x3e7475346578312 0x724007466d861a) (w 0x1b4c14487ec8d83 0x1c0e06682228e03 0x1c6e38389bf056d 0x1a54290863914bd)) (q (w 0x6242cc85d50d36 0xf742cb471b8e36 0x136c2a1849b0cc2 0x1c9685f870e87bb) (w 0xce2039cb9500e5 0xce62ba84311676 0x1d364638d23110d 0xad23c8c72b02e5))) (q (q (w 0x1eee072812d002a 0x167a3e2c6691cb1 0x38f46a28f870c9e 0x193c08581a08b3f) (w 0x40347b886fc8343 0x1a041978d8c8fd7 0x15b4892893a8ffb 0x1ffe339852d0abe)) (q (w 0x31d2403c52b15b1 0x4fc4d283d10392 0x4fe04684eb0236 0x21403d81ed12c1) (w 0xf460e58ad283db 0x3942407c5f7134d 0x1bfc3cd8789089e 0x209e031805b088e)))) (q (q (q (w 0xf6063803d0185 0x31e35f8d4b0d79 0x27fc57584c920f9 0x13263cd878300da) (w 0x39d2414c6d5107d 0xc1425f874f091a 0x425438885bc9147 0x175c310850f07e6)) (q (w 0x20dc4518ea71336 0xe442b182210bea 0x151c0818aff03b2 0x20bc33984f31fd2) (w 0x1c441e88391062 0x4f20ecc2930ad6 0x2146f640f781ee 0x3de08980f68e23))) (q (q (w 0x3ab40a180251301 0x13cc0c28fe90206 0x235670785989147 0x382c31e83051ae5) (w 0x244453583c31dfa 0x372433985630bea 0x23c641e8839105e 0x2c9441783b9109d)) (q (w 0x240e36f86e511e2 0x20a441e85f51066 0x240a488c8370dbe 0x22b445e88f10c06) (w 0x1b7c372883d1222 0x1f2c89446df9052 0x20a6182800101ca 0x19cc896806d02e1)))))))) (q (q (q (q (q (q (q (w 0x20a4264819282e3 0x23c470582951d72 0x1cf4038867314d6 0x26ac41e81710802) (w 0x20bc2b1861f101a 0x16f436f44c98ac2 0x1fcc0c38287071a 0xcec118845f14fe)) (q (w 0x13245ca87b5224a 0x20d43cb87c9105a 0x131c2b08def02e2 0x20f4339880d0d5a) (w 0x5c641785631356 0x131c0d780030495 0x3dd403d800e835f 0x243c07bc71101ee))) (q (q (w 0x3d44624424b89e6 0x92c41683091336 0x20f441888350ce6 0x1ab42b08def1356) (w 0x382a125c563098e 0x16cc7d7833f0bae 0x19cc18483191892 0xe364d5883d105a)) (q (w 0xe3441888a30179 0x76405e424b8496 0x5c430f89ab1056 0x2f603881710496) (w 0x20ba0b8c0031115 0x2f605e85f5147e 0xa5475c85330565 0x1cd43a581d9860a)))) (q (q (q (w 0x2b1453089a28497 0x46c0bb838d95d2 0x72408f82d28993 0x1b7e06e8a3c8a67) (w 0x2042388c3071dd5 0xe409648f1804e 0x243e4ad8cbe9207 0x243c6ba853f0291)) (q (w 0xbfc160414996ce 0xd8c70081d68a7f 0x46c16c894f0dae 0x2272488c6590b72) (w 0x245606e80e91b26 0x195424f83df001d 0x18f45dd8b9287bf 0x6d45558b630be6))) (q (q (w 0x24ae0428f1a923f 0x11d24a0c3ad15b9 0x6ac5ff447586ba 0x3be24b0c5f512de) (w 0x399c7ba496f846a 0x4140cd82c09317 0x35241ef8594931b 0x323400749a1a006)) (q (w 0x154c64c49a79422 0xb5c12281d6935f 0x916153811d20ea 0x263a4d0ce4b1341) (w 0x26ce09e814100f6 0x4f40a0807b1349 0xb4c0e28200827b 0x26de3ee8965054a))))) (q (q (q (q (w 0x1e6a207c40f1bad 0x6744e249bf901e 0xd0c4fb85ae9393 0x277613a820093af) (w 0x3e1a04bc0970159 0x6c49840ad854e 0x1f3c3464a0d803a 0x285c18285cc8d1b)) (q (w 0xc147dc4a2b9262 0x408430486269463 0x2b608980ac9477 0x97c5f480b91d79) (w 0x28fe20b8a02947b 0x1efa526c34518dd 0x111a528c00501be 0x1847484a5f9b92))) (q (q (w 0xa26144898294eb 0xc9451281c506ad 0x2e8c4ba8d3e86af 0x31741fa8dd89307) (w 0x14ce1ae853287eb 0x289627084a511fd 0x21409b8e37001d 0x3494352413780f6)) (q (w 0x2a2616790fa8d4b 0x3d6a50ec1b51439 0x99c7314a8d9746 0x32842344a9f80d6) (w 0x28c013886688d3 0x28c0138868954b 0x3f2c6b84aa990f6 0x3aaa555c661059e)))) (q (q (q (w 0x24dc53d82ff0722 0x11bc8854a7b81d2 0x19846758d2c955b 0x10b46e28c96955f) (w 0x3a4351830d1e9e 0x18347714ab18a42 0x152c29d84091832 0xc6c2044abd88fe)) (q (w 0x61c5424ad5a21e 0x121c04b854895af 0x283c18d8c290812 0x362a18dc92d09ce) (w 0xeac5964487830e 0x2b520d2c5ed034a 0xbd474a43ab925a 0x110c4a290391286))) (q (q (w 0x136c2cb8aaf19d6 0x2aba17ac6610936 0x136c2cb86bf0886 0x428435e45498936) (w 0x11bc57245ed8d3e 0x23b64768df69287 0x61458b90830811 0x14dc2c24a0f89e6)) (q (w 0x47c0268df695cb 0x348472b4ae9801e 0x13cc0c280f695db 0x2bc61ab846681ef) (w 0x2ae455d84410811 0x14dc6b74441830a 0x14de27785870b06 0x9440628421017d)))))) (q (q (q (q (q (w 0x10862f98d850c5a 0xbfc1598a5906e9 0x43c2ba85210d52 0x9fc4924583900a) (w 0x26dc33f86610b06 0x66406e8835105a 0x26dc0f681390bd6 0x1bbc330882b0236)) (q (w 0x6743a441ed8cd6 0x19ac37781ed0b07 0x13641d885a883db 0x19442c587c50356) (w 0x161e08d86610ca6 0x1ec2c5c085001d 0x15d419b8d4c80f7 0x5d42f58163100a))) (q (q (w 0x26dc33586ef0cfe 0x7ac58246a98236 0xcdc40082270fce 0x1aa443f88b702ea) (w 0x17ac0cc85990056 0x46c4db866b0dde 0x7b441b858702c6 0x281a0ccc4291056)) (q (w 0x3d417c4197832e 0x41436040f58226 0x198c07a82f91f22 0x7b637e8f0e83d7) (w 0x20c46b388e71019 0x66419bc835105a 0x161e3988e168333 0x7260e4811f12fd)))) (q (q (q (w 0x119a0cbc333032d 0x259416a81c5137a 0x198c0cc829f032e 0x66633586ef1056) (w 0x1ef4204842d1811 0x116c78785ef0aea 0x443c26386ad1072 0x7ec5a0833b03fa)) (q (w 0x10222ccc82f0cc2 0x22413f8099205e 0x7ec0b1810f0bde 0x26dc416859903fa) (w 0x664887882b0236 0x331a2ccc429106a 0x20c4417883d0a56 0x166641a8599105a))) (q (q (w 0x1c42958cc71119 0x1aa657c84668bdf 0x7aa2c1c5990b05 0x7ae2cc882b0236) (w 0x1c42958e131159 0x1b0602388351062 0x20f40f58cc1184a 0x7ae19b85990b06)) (q (w 0x272219bcf830801 0x20ac0f581c9139a 0x20f43608cc08b07 0x20ac0f586a90b06) (w 0xc0450b41998332 0x203c5f284ad1a86 0x142418e8c330bee 0x30f45ac845b0aea))))) (q (q (q (q (w 0x20dc41c81eb8526 0xdb447c431d905e 0xcec1b78b088b07 0x20bc22d88f90b33) (w 0x1a2c330831d1072 0x1a8218ec8310cfe 0x3c82354c0e3095a 0xc7441646c1840e)) (q (w 0x14ac5bf431d8332 0xc744168831107a 0x14341f9431d8332 0x12d425980150922) (w 0x14360758a0d1262 0x2fca18ec31d1069 0x38c19e836f03be 0x160c4e18a1711f2))) (q (q (w 0x22340f5850d08b6 0x1c42f788ab115a 0x44d41bc41df9982 0x5ac1368b910e8e) (w 0x156c61e845b00de 0x222c44f88a11136 0x3304149812703be 0x77e0cc831d106a)) (q (w 0x2f220f5c19d03e1 0x17546a18c6d067a 0x29b421c8be50c4e 0x1c342ba85090a42) (w 0x116c038866b16b2 0x143619a8c6c863b 0x116c33f86610b31 0x1d44c6800e8b07)))) (q (q (q (w 0x1fcc49483351e86 0x1ab46cb831d02c6 0x1d641c883d0cfe 0x6742cccc130d71) (w 0x1fcc49480890842 0x198422d857502c6 0x1bbc41c852b0e8e 0x20cc33580750d16)) (q (w 0x77c418882f00e2 0x1d641a882d0332 0x20f20efcb4d03d9 0x1240cc86ad063a) (w 0x2cba2f7c83900ea 0xcec1b686bd0ce2 0x1f9e7aa880c8f8b 0x2df45ac8cab1311))) (q (q (w 0x1f9c40f8169173e 0x20bc03a85ef0a56 0x3bc420b8d428bdf 0xd0436185f30c4e) (w 0x18643f3c33b067a 0x19fc0b4845b0cc2 0xee42ad85868c33 0x142445286191136)) (q (w 0x1a443c38ff88b0f 0x3cbc21a880f0b9e 0x14b43778d3714da 0x5a428485870d16) (w 0x205c44f88a1166a 0x66435685ef1116 0x1d6416866b00ea 0x193467f8c4b099d))))))) (q (q (q (q (q (q (w 0x66633086bd0d7e 0xce203ac0751069 0x1d219cc3090a56 0x11c40840758b8a) (w 0x142c174458782d2 0x46c0bc814085d3 0x1866727883c8bdf 0x200603a80711066)) (q (w 0x139c0bc8e791055 0x28d2402ce3300f6 0x2fcc41c8a6b0ce2 0x38c33088f9067a) (w 0x27f440288371432 0x200403a909b0612 0x17be27385ee900b 0x6f421687b71e29))) (q (q (w 0x27cc47c84090462 0x38c71d800f2116 0x27f44e18a1701ba 0x1ede14984e7024e) (w 0x64c7518f8f0e65 0x24c42938691141a 0x123406e84b10966 0x1ec27388ff0276)) (q (w 0xc141868fdb1c66 0x1ccc7938f2491ff 0x6f400886fb0e9e 0x27cc47c800f0462) (w 0xc3418288ff0232 0x17bc43281790f6e 0x220c71983a900f6 0x20044028cc51102)))) (q (q (q (w 0x16122f7c0750cd6 0x25445df854d087e 0x186403a48018d92 0x1b242a68588900b) (w 0x206441e88cb01ae 0x1c433588050a02 0x44ea06bc5ef00ea 0x1cf43a887d518fa)) (q (w 0x83c31e81930e66 0x1a3c15982b70a5e 0x203407489e11292 0x14061848f4b13fa) (w 0x113c12d85ff0c59 0x64c39987510df6 0x43244a482b7041e 0x22f440e8fdb01d2))) (q (q (w 0x27f428083091e96 0x35e2f780d70612 0x18f45358c7d0a9d 0x3d2c15982b70c72) (w 0xd32280cfdb13fa 0x1a446e9434d970a 0x169a2a7cc7d101e 0x8ac7f683e313b6)) (q (w 0x29bc75191090c4e 0x153c64b85270d22 0x3f6c5188501061a 0x204c0748e4f110e) (w 0x35c66288811106 0x35e03a866b0bde 0x225c2b58f9508e1 0x219a238c071111a))))) (q (q (q (q (w 0x5e403d8e790f6e 0x15ac48d8e330752 0xc244488071111a 0x3a8c1e085a48753) (w 0x83c594863d0196 0x252415982b70a5e 0x3a486489e11d56 0x224c4fe83a9102a)) (q (w 0x11c444883091e96 0x32e03a80d710f2 0x35e364867f12f5 0xea60658075107a) (w 0x5e471d858b0285 0x32c71984e71252 0x1dc05f43c180ea 0x289c4e68155014e))) (q (q (w 0x26c0548408817f 0x2a6706803d018a 0x31404c80a70401 0x443c576857d007a) (w 0x198403b80a9080e 0xf6c1308fe2807b 0x101c20286850942 0x36426c40a78cc2)) (q (w 0x290c6ab800f01aa 0x20aa06ac40907b6 0x20aa06cc9cd0392 0x7ba06cc0d91392) (w 0xf405486870296 0x273403b817d017e 0x186c21f80c0817f 0x7bc5c981531b0a)))) (q (q (q (w 0x9dc513820113ca 0x5f403b80bf04fe 0x345205fc7f3139a 0xf405482f70942) (w 0xa64164407780ee 0x1d3c1da815a8153 0x113c401814b9b9a 0x94403b80a9066e)) (q (w 0xdd41b98b4d02c6 0x148405f833b1dda 0x3d2c06e89cd1f6a 0x1de7f88fdb01b2) (w 0xf413f82770401 0xf63f9819d1f42 0x18b205fc17d0fe5 0x3d2c7518885089e))) (q (q (w 0x168c16541539fb6 0x176431c88410c52 0xcf419d815313ea 0x113c0a541538682) (w 0x5567f887f28297 0x10b47a780a701a9 0x198441b8153066e 0xcf47ed82c31e96)) (q (w 0xf47f880bf02aa 0x3647f880bf00ee 0x52c442403d901a 0x2d347768fdb0152) (w 0xf441b837304b6 0xf641c880d01b2 0x18ec1f18691095d 0x3c647fa862d0c52)))))) (q (q (q (q (q (w 0xdb41b587770bf2 0x20aa03bc3030616 0x4aa053c2ff08ce 0xdb482380b9201a) (w 0x403422381308153 0x1c3482387530e9e 0x374474b910881ab 0x3664a9854f1be6)) (q (w 0xdc406c8f090599 0xc0c0548b4d01aa 0x20e405388370616 0x1d41e0880d007a) (w 0x20b484d83a90196 0xf62e28831105e 0x345430782fb06c9 0x1b44250853b20ce))) (q (q (w 0x18344fc40758cc2 0x3d72053c4090a42 0x2ac419487f9132e 0x9f463f40a981d2) (w 0x1fb419781770197 0x35641e803d0d96 0x46c007807b1ced 0x20ac0bb8533015a)) (q (w 0x3c9c62889be8297 0xa4c7a58a1701c6 0x2ada0aac293187e 0xe14128827d04ea) (w 0x116c0aa82ff2092 0x20d441c8fdb0cc2 0x20dc0a5802902ee 0x35601e80d5105e)))) (q (q (q (w 0x20f20a5c66115e1 0x7be01e815ba0d6 0x9de1ff852b042d 0x203441a882f1072) (w 0xf4415814b106e 0x244a13fc1ef01aa 0x2b9c6e98cb10a9e 0x3ac5f942fb8a56)) (q (w 0x55418282fb01c6 0x14ac6c4881f1fb6 0x374c5db41558526 0x36240aa80e9192e) (w 0x29ba0aac2930a56 0xc346e880d91b9a 0x237c51889530a9e 0x55445b881b0d32))) (q (q (w 0x283461f86f081b3 0x287c7b884b50bae 0x20e440a852b01d2 0x36614980d9111e) (w 0x26e41cc885d0575 0xfc41d883bd076a 0x3740708129167a 0x14ac22d89e3042e)) (q (w 0x20bc41a880d1072 0x20dc335850501b2 0x35606a81ef04fe 0x35206cc9831079) (w 0x23c441140d58b8a 0x7be633883c82ab 0x204213fc6ad06a6 0x112c31342bb82de))))) (q (q (q (q (w 0x149c34888db1d46 0xc342a78c970a42 0x28c44388fdb0a02 0xbee330816f01d2) (w 0xaec17d816f10dd 0x1b541d5866104fe 0xc9c065838e82df 0x5bc065c6d502fe)) (q (w 0x9fe051883c82df 0xe2c343827d13b9 0x29bc64b42bb8d7a 0x20e441b81bb0a9e) (w 0x43f415d833b138e 0x3a417f830d060a 0x32c36a880d11be 0xeac330816f04fe))) (q (q (w 0x20bc01e80d50daa 0x2e4a01ec8310b8a 0x4c49840cb8be6 0x4e5068b3d002a) (w 0x149429686911bcd 0x5be0bb89a881ab 0xf6418803d2135 0x39a41f88a012109)) (q (w 0x9fe1dc845b0ab6 0x1c2a136c26d17f5 0x2e8c4ba86ab0bca 0xf215dcd9f0d8e) (w 0x1b4455e403d8b96 0x12c42468acc85f7 0x1cfa19bc5211e9e 0x3aca1b2c4e30c96)))) (q (q (q (w 0x426450b833d04ca 0x292438682931faa 0x280c4a4426582d2 0x1c243bb43859462) (w 0x26f21d4ca310566 0x2a5c16a8b39038a 0xa7c0cb87dd12ca 0x8f441c41978cc2)) (q (w 0x24ec80f8ec08757 0x15d463084310f06 0x2ed43868dad1b2a 0x11a46bd43c18a56) (w 0x122c31743e38cc2 0x4f2202ce970866 0x2340bb816f094a 0x2ac204408d89d6))) (q (q (w 0xbc2055c68513ca 0xa1c42d443f82fe 0xf62de803c88d3 0x2412238c6c91555) (w 0xb3e36582cf12ea 0x20aa245c0e915cd 0x7643aa44a181b6 0x39045a9825b0e7a)) (q (w 0x76618481692132 0x7ec1b18d811c99 0x2e4c084825c83f7 0x3ce2084c2d3129e) (w 0x2f8c687425d836e 0x8942fb8e850e9e 0x9a4712845b04ba 0x3b6c38888370602))))))))) (q (q (q (q (q (q (q (q (w 0x17cc33f86c30676 0x20bc33082691c4a 0xb4e01e88351072 0x27c17f8e1b0065) (w 0xde42aa8c730742 0xf2c4a388d9134a 0x13446138b0b1832 0x19fc01e8e7b1c6e)) (q (w 0x43c08d84eb18ba 0xb4c415811b1cf6 0x203402488e6813f 0x4260fd810885a7) (w 0x3dac419809f05a5 0x29c406e8990813f 0x448c4068163009e 0x20ac2958e870672))) (q (q (w 0x13e33585d3107a 0x40dc4558f190eed 0x1c445642d380e2 0x62c31a867705a6) (w 0x14ac18487070d2e 0xf4356804f107a 0x1822027c835013e 0x20da04fcd4307f6)) (q (w 0xf402782d399fa 0xce667e88b4809f 0x20b21b1c3bd1d25 0x41ac419404f809e) (w 0x3121d0c04f1ed6 0x31741fa8dd907ee 0x2a5c0418994818b 0x1b0c5a18d85018a)))) (q (q (q (w 0xd74330868518e6 0x272c21340c582f6 0xf2e1ae80c11b0a 0x3c26183f71c6d) (w 0xf2a03cc08300f2 0x314204809b08ee 0x2647c5408382f6 0x367486080c10caa)) (q (w 0x100c0bd835d0cc2 0x393204dc46d080e 0x3041408d850156 0x26c54b809516d6) (w 0x1e4041840308da 0x193c084407982f6 0x20ac08d8f870107 0x203204dc6ad06a6))) (q (q (w 0x26c41e882f04ee 0x20aa04dc04f0742 0x3eda055c4eb0992 0x17642eb863b0922) (w 0x28c443086f91ee2 0x2db443a873915ce 0x34c403c87f28183 0xf4055880d07fe)) (q (w 0xe8404d80ab0182 0x1c4419804f007a 0x33f401e404f906e 0x20d441c8837009e) (w 0x75a03cc619009f 0x1343618fad0492 0x20b419d9036809b 0x46c3268655009a))))) (q (q (q (q (w 0x19844158d7b145a 0x13601e8079009e 0x13449686d515a9 0x1754499404d809e) (w 0x19846e185f30c52 0x20b401e8269107a 0xffc1d44079809e 0x1ab41848faf206e)) (q (w 0x13401e8079105a 0x205489887f080f3 0x395204dc9b51cba 0x26a055c1871686) (w 0x2a5c6c280ab087e 0xd7434381250d7e 0x13c36a910f153a 0x20ac01e804d00f2))) (q (q (w 0x20dc41c803d19fa 0x34f44a8404da136 0x8d4304404f8d92 0x1e67128f2f03c6) (w 0x146c2f98e251069 0x26e1348edb0676 0x1e426c82af1d61 0x31b4290897507a6)) (q (w 0x19ac22d8fbf0baa 0x13432f859b0d5a 0xf41348d390236 0x20d4180830705fe) (w 0x20ac69c804d0136 0x34e4416882f007a 0x46c0268c1d1056 0x5d461540799056)))) (q (q (q (w 0x3061ae859e8157 0x49203cc0791079 0xda481b86ef0676 0x46c06040c58d16) (w 0x46c33580c5105a 0x31679387be8183 0x113c02e83b707e1 0x20ac06080788213)) (q (w 0x3efa03cc03d009a 0xc1c1809149013e 0x1ab404d845b1c4a 0xda403c804d0b36) (w 0x3074417803d04d2 0x26c43f9409b809a 0x185413689750646 0xcec28d85f30c26))) (q (q (w 0x13404d84a511f2 0x24c204dc07906d2 0x26c41e409f83ba 0x1f1441a409b906a) (w 0x1a2c81b89e70dde 0x13432f866b0136 0x26e01e826906d2 0x9846ec83d9001d)) (q (w 0x30620486850812 0x134092c2cf1059 0x1b045c4409b8136 0x26e04d883c830f) (w 0xc14124c677165d 0x9de38e89f284c3 0x32142958f8504c2 0x1e47e682930136)))))) (q (q (q (q (q (w 0x8ec3a74079807a 0xb3e7c2809b8dee 0x20f203cc0791069 0x434428d4125824a) (w 0x9a471285f306d2 0x1e40268f9f007a 0x20ba092c04d024a 0x12342dd850513e2)) (q (w 0x19ac40683ff10c2 0xf4026865f024a 0x1e641c883500f2 0x1b540c282f10635) (w 0x31748458408824b 0xc6e2738f890236 0xcf41a08579105d 0x285c78e8abf01c6))) (q (q (w 0x9a41848faf12d6 0x20f418d882b105a 0x139c6148011024a 0x1e42b5804d08e2) (w 0x11c4026431b807a 0x20ba191c83d00f2 0x1ddc4a5823114fe 0x25cc4f088dd0a42)) (q (w 0x3ebc81b8b49101a 0xf435682690612 0xea680a882e8743 0x1b542b58f6905e2) (w 0xc8c1d0882d101a 0xe8618d803d00f2 0x27f4071833d04ed 0x32141848a19206e)))) (q (q (q (w 0xf41d082930646 0x21e419b83648647 0xcde40980e9202a 0x3da417883a91019) (w 0xc6c19183370daa 0x15ac026865f007a 0x1c4419883900f2 0x46c4ab894e809b)) (q (w 0x3b6a03cc29f008e 0x3efc2c1820f1be2 0x6d422d831d044a 0x1ab441b882f206a) (w 0x9a403c882b0052 0xc6e026883d007a 0xe4165829b1c39 0x398c00a81b5123e))) (q (q (w 0x9a433f8837206a 0x20ac093831b07c2 0xf46cb826900f2 0x20d4026883d0cfe) (w 0x9a403c882a8073 0xb3203cc04d007a 0xf4c77785b50356 0x24a453285410812)) (q (w 0x17cc2c185d5066a 0x116c712831d1f7e 0x9a401486610d5a 0x108c286431b907a) (w 0x102420f84770892 0x13ac0ea808b1aea 0x1fcc18d882f079e 0x19fc6cb80290cd6))))) (q (q (q (q (w 0xe403c803d107a 0x32a01cc835009a 0x6d41668e310676 0xa401c882c80f3) (w 0x308c2044039809a 0x13ac61481d51aea 0x84415408b879e 0x84c5af870d101a)) (q (w 0xb845c985f30c52 0x1245a483770676 0x433c18a40cb84d2 0x32a18ac2130bbe) (w 0x19fc026803d0072 0x18a420883148073 0xb845c985f30c5a 0x9a45a483770676))) (q (q (w 0xc5621984628197 0x2d2c2ef8c3916a1 0x389431484510426 0xe441e431b8c5a) (w 0xe4835882c8073 0xa6c7e04039907a 0x18402c81290596 0xc760da8e6314fe)) (q (w 0x8c40f186571961 0x193c1e08a6d0eee 0xcec218845b0d7a 0x2d241bb857505fe) (w 0x131c3568d9520ca 0x14ac5da82690cc2 0x20ac74d88368647 0xc8c33080470f8a)))) (q (q (q (w 0xcde1888404866b 0x40d473185f9002a 0xd967768269143a 0x19ac1b486ef0669) (w 0xf402680390d16 0xe86014882c866b 0x43fa1d4c335009a 0x376c74b81b700b2)) (q (w 0x4ac5b080e114da 0x116c26386ad101a 0x14ac2ba845908a2 0x188471843b7906e) (w 0x12bc5ea89d31d2e 0x14ac0da8a5310c2 0x2e021e0c45908b6 0xf2e1318e310c46))) (q (q (w 0x20ac14f8c9d08e9 0x20b41ecc04d079f 0x11441e043f5866a 0x8941e5831c8783) (w 0x14ac0da83c114a6 0xedc1fa880d106e 0xe4026803d0752 0x22c3fc4335866a)) (q (w 0x15d422d846110f2 0x19ac01486ef0646 0x14ac345803d009a 0x44ba045c3350072) (w 0x14ac57384b50c4a 0x16ec40a432388b6 0x22c295857508b6 0x376a045c039066a))))))) (q (q (q (q (q (q (w 0x2d8409580e117a6 0x15d422d845108b2 0xe4295803d0116 0xea6023882a8117) (w 0xea41dbc0db10c9 0x6b416643c18052 0xf2e69184390c12 0x114443084910645)) (q (w 0xc8c7c690f68647 0x2ed43e28eed0796 0x14ac33086ad04d2 0x14ac5418ae68647) (w 0x3b0463b8e968797 0x166c19183a087eb 0x19ac01486ef0782 0xe4345803d009a))) (q (q (w 0xeda191c08b066a 0x22c191858707b2 0x2032045c04d066a 0xd461743b78646) (w 0x29b425181211962 0xec421a84cf09a2 0xf847ed89ef0a0a 0x1ab47cf84c70cd6)) (q (w 0xe42cd803d0cc2 0xcd4191808b0586 0xc0c19b4039876e 0x9a45a4870d0616) (w 0x3b6c18183648117 0x22e04590348647 0xc7201cc0391069 0x1a443f5431d84d2)))) (q (q (q (w 0xc2c18180b9080a 0x9a43868b4906ee 0xafa19acb6117a6 0x306415083f90062) (w 0x55c29d857b0a32 0xbdc5c9416182c2 0x3d3c28c86130d0e 0x25400484fd02ae)) (q (w 0x1a1482184088013 0x2cdc5c941578c9a 0x2540048a270c2a 0x55c0828e3300fe) (w 0x102203fc4e72116 0x20aa082ce0503aa 0x13401c84e707c6 0x13e238804e82af))) (q (q (w 0x1e41d8864d04e1 0x1740f241d59afa 0x22c1b6815285ef 0x20bc41682690646) (w 0x55c0148661106e 0x44027883d007a 0x1344948e3b001e 0x4601c8e3309ce)) (q (w 0x20bc03f91310fe5 0x38ec007803d0022 0x38cc273804d1252 0x403c13840118072) (w 0x239401983b10856 0x20dc0da83a7034e 0x446828087020a 0xf44948e3b001e))))) (q (q (q (q (w 0x139c02781571c66 0xe40bc804d0072 0xce62e88e28023 0x13e30983d311d9) (w 0x90a03fc359018d 0x341408240879a8e 0x1dc5a4408b89c6 0x11c41b882f06ee)) (q (w 0x13435682691056 0xf401c8801107a 0x20ac10f882c80ef 0x1de01c804d00ee) (w 0x19c0b080950fe5 0x2d2409782ff00a6 0x11c71b8a97139a 0x1b54416882b184e))) (q (q (w 0x138c1788d050066 0xf4026880d00ee 0x13425080110072 0x1a1c5a187f08067) (w 0xcec35e838b0be2 0x198440e88151d36 0x1de36a866b007a 0x398a063c0111019)) (q (w 0x416460889700da 0xcc134806d0269 0xc7209ac0c7007a 0x4d444881b514a6) (w 0xcc1348105066a 0x31c01c8801007a 0x2e3453f4105905a 0x20dc41781b51d36)))) (q (q (q (w 0x41419380770daa 0xf40198011009a 0x75441b40778072 0xf401c803300ee) (w 0x4164e682f280ef 0x13c7a791030181 0x1b46a382c0809f 0x3061348e9d0312)) (q (w 0xcec5c98d471825 0xbfc5138edb0c2a 0x1b474e81890182 0xf41348077009a) (w 0x30641680c7105e 0x26005810b0011 0xb2406e839712ed 0x24027824321ce))) (q (q (w 0x1fc4243833b0406 0xc9c36a88152262 0x24043804e8017 0x1b5403691310fe6) (w 0x1fc005882f064e 0x4433080c10daa 0xe403b803d0066 0x1dc01c808b009a)) (q (w 0x5f44da812e8013 0x44004880d02c6 0x221a005c03d0072 0x1dda008c8750042) (w 0xc0c18580bf1d9a 0x58c3568b4906ee 0x35c2bb801106f6 0x31c004804d02fa)))))) (q (q (q (q (q (w 0x2302008c03d0072 0x58c7278881066a 0x31c00581d50012 0x16ec008803d0072) (w 0xe4004817f0016 0xec473240099072 0x2e3308dab00f2 0x2f42008c4e707c5)) (q (w 0xb32019cbd3201a 0x29fc51e803306de 0xc9c0824039836a 0x26004909a809b) (w 0x1902027cf8d1e3d 0x348a03bc29b0926 0x1b422783f1086e 0x26004883080ff))) (q (q (w 0x1902043c52d16e5 0x3bc338879f019a 0x3e3438c86bd0eaa 0x2e419d833d0682) (w 0x3ebc81b8a1919fa 0x22e13486610526 0x7ec5a18aa10245 0x6047c3864f054a)) (q (w 0x37ec2ab8f408183 0x447c37940c788b6 0xe743bf86fb0b1a 0x29fc0f28257031e) (w 0x116c810806d018e 0x28ea063c3bb0772 0x175c76f80cd9f4a 0x3b4c5e783b9018e)))) (q (q (q (w 0x31e22d806d13de 0xa4c5b482231455 0x2c6c7c68f7a81af 0x3904095830b0e7a) (w 0x9a474581692132 0x18e42b7900a81df 0xb2c03084f7177a 0x3c5c7318fcf1bba)) (q (w 0x2baa082c557036a 0x363c20a8921092e 0x3e340788bcf035a 0x29fc76990210c5e) (w 0x116c6e2806d0c2e 0xa645c3410b8aae 0x1a6a091c2cd0596 0x19d47df8433081e))) (q (q (w 0x9a418589f50bb2 0x54e7978566826b 0x55e0308f8d0259 0x54c1e3836d16ed) (w 0x6cc38e8dc71e5e 0x1e4c19e8269036a 0x54e09a80b90f7a 0x37740f38ef70df9)) (q (w 0x55c09a80b902a6 0x4d40ab90e704d2 0x11c5a4413584d2 0xdda0a9cfaf0616) (w 0x12ca0b0d037008e 0x3ccc517417d8736 0x20aa0eac18f01d6 0x24419883d0576))))) (q (q (q (q (w 0x3dac06c883283f7 0x3ce4379421f8012 0x429c3bb87cd0462 0x2704403818b126a) (w 0x38c51484af0e0e 0xc242958a5701d6 0xf4004861f0d5a 0x429a111c835043e)) (q (w 0x2d4474b801507d2 0x8c453681e303ce 0x32ac83287770862 0x2ed441580470aea) (w 0xf4004861f0d5a 0x87c11184c70a56 0xd32111c8352136 0x1c1c31a818b1e32))) (q (q (w 0xabc43042438d2e 0x255478c81e30c76 0x984121830d069a 0x90e2958f8503aa) (w 0x220440e86d31fbd 0x2194014881084e3 0xbc65d580088577 0x9c2179c11b11a5)) (q (w 0x427a18ec82b0b6e 0x36d424580e9061a 0x2430f8243063a 0xd3c3b987c70a56) (w 0x87c01e86ad0446 0x20ac178882c8487 0x20d41118243063b 0x90e0748cba8447)))) (q (q (q (w 0xc8e0048ba71079 0x32140e143358676 0xc2414988071ad6 0xd9680e8de8866f) (w 0x541b2830b1b0d 0xe9e73181b503c6 0x14ac6b589350d35 0x14ac1d3877a876f)) (q (w 0xcf41a08335066e 0xf4004861f0446 0x321413b4335a136 0x3f3414982611f0a) (w 0x41bc5d842778a56 0x1f5485386fb0e7a 0x3e3431c86770f9a 0x35ac1db869b1452))) (q (q (w 0xcde2958fb50d2e 0xe9e295909f15cd 0x65439b8769061d 0xcdc1708a9903c6) (w 0x3ccc7c684b4861f 0xcdc13b830e866f 0x5b42ba430f8a56 0xe6c1e0c3e900d6)) (q (w 0x1de43c0872f0fd6 0x7a40d983510ee6 0x1a6c20a820f03c6 0x7d429583371ad6) (w 0xfec2b443c783e6 0x1cbc3de83c10736 0x1dcc3bc80e10f02 0x235c0d983511b4e)))))))) (q (q (q (q (q (q (w 0x78c0f48ae71d2e 0xcdc1e3820b0426 0xc3c0f981f50a56 0x187c35684c704ee) (w 0xcd4111803d0012 0x280a0f9d09b043e 0x88e34b86950a5e 0x3eb20f9c1f31069)) (q (w 0x225c54b8a7f0356 0x208c32785c3034a 0x19343428a2d0812 0x319c35e88750e16) (w 0x1a7c01e86d10cc2 0x20cc0f9833b0012 0x29e434b41a580e2 0x3d8c0f1427786f2))) (q (q (w 0xc2418187770462 0xf4356827705fe 0x11e4338864f034a 0x198435e86850812) (w 0x7cc19d869f0da2 0x221a0d2d09b0012 0x2430f88751086 0xcd685b8812861f)) (q (w 0x17743e68771069d 0xd46205861f0d2a 0x170c596802b11c1 0xcd2015c5e710ca) (w 0x21e21bcc0090da2 0xde403688430b86 0x79c0c4802b145a 0xb841a6823103c6)))) (q (q (q (w 0x1934356835105fe 0x1af434284090ce2 0x1984593830f0d3e 0x20cc19d8c670da2) (w 0x69403880090c3e 0xae2015c03d03e6 0xbfc18481a58346 0x102441e847904ee)) (q (w 0x1af432786710d0a 0x1b443308c67164e 0xcec41980090d3e 0x58c5ba833484ef) (w 0x15fc2c287d509ce 0x1a5c34a85210bba 0xcd623c840b0c3e 0x6964408cfd0349))) (q (q (w 0xbfc0d28283070d 0x19c4327803d066a 0x1a1420486bf0c16 0x1984593869f0d7a) (w 0x2436880711066 0x20cc633883d034b 0x7cc038802b04ee 0x1984593402b8676)) (q (w 0x80c41982778da2 0xcec0f980710056 0xc241d4402b8012 0xddc1b981fb03e7) (w 0x16a219ac0710056 0x18dc31d8a01053a 0x311c15784b1096a 0x9844aa81e303ce))))) (q (q (q (q (w 0x7562958f8503aa 0x20da19ac3351059 0x245e2803d03aa 0x754178882a83ab) (w 0x87c3308335106a 0x14ac19b90e683ab 0xac191883505e3 0x20aa0eac1d5007a)) (q (w 0x36bc004433592ca 0xac1b982ff066f 0xd74443434d907a 0x244c1835190ea) (w 0xdca1c3c1d5069a 0x20b20f9c37703e6 0x7cc1cdc6ad06a6 0x7560ea802b070e))) (q (q (w 0xac17880d90011 0x20cc41a81d5007a 0xcdc41e40d980e2 0xac1b982ff0616) (w 0xc3438341d581b2 0xf40c5821f0a56 0x3640ea8835063a 0x7ce1498c8483ab)) (q (w 0x84e34b82130d25 0xb1c0da877b0011 0x87c29582130c72 0x75401e80d90056) (w 0x1b442f640d9906a 0x257415c41d58cc2 0x1484327868713f2 0x11bc306828d0d72)))) (q (q (q (w 0x37e40ea80750812 0xdcc0b1804705fe 0xda400486d106ee 0x3641a68dcf0cc2) (w 0xc3a03ad09b0056 0x2a341a88009174e 0x2a443c428d8012 0x42dc36880a985f6)) (q (w 0x1a7c1468c4506f2 0xbc600486d103aa 0xbec0d0836115d1 0x1afc30582770d3e) (w 0x1b4435e864f0c9a 0x20cc17888650cc2 0x36403a800900e2 0x20cc36881d5216e))) (q (q (w 0x36600480d900e2 0x1b442738aad21d9 0x1b4405488128343 0xd7c1418aa28153) (w 0x1b440d080a906b2 0x20b2054c28d0012 0x364356835300ea 0xf474d877a80eb)) (q (w 0xae004802b00ea 0x1d67ec8ddf1405 0x98440381c31ad5 0x1c40fd40d98612) (w 0x7841da83ee8343 0x270475c8417140a 0x3d2c12f8f61176a 0x18d470c41c38612)))))) (q (q (q (q (w 0x70c3a78223018a 0xc244fe825f04a6 0x36445a8051018b 0x68412f82530c3e) (w 0x14601e802b0012 0x187c3568d2710e9 0x25945f5883c81b3 0x144004832301b2)) (q (w 0x11942268f6480a3 0xedc1b890650aea 0x1bec3aa87a70f9a 0x3662958bb50ea6) (w 0x187c129825f106a 0xac01e82670012 0x1540f2405180a2 0xabc793827112aa))) (q (q (w 0xe9c1db80e901d6 0x1d3c37d8b990f9a 0x2ecc7c280090c3e 0x14ac01e823b0056) (w 0x1a5c786827080ab 0x792075c52b1b6a 0x377c25782af053a 0x3c347f6863b10c2)) (q (w 0x8ac2958f850b4e 0x5ec5ec41a1845e 0xbfc0d088031102 0x8ac117825501d6) (w 0x944004882b00aa 0xc741cd803d0056 0x20cc41a8051043e 0x94c06c405180e2)))) (q (q (w 0x1562958bb304ce 0xf4004861f0056 0x18fc14c807481b3 0x2e2412440758c72) (w 0x373403a82c7170e 0x20dc2958bb3036a 0x2430f86ad01b2 0x87c41a803d0056)) (w 0x14600485b700a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(3,220453289377796),(4,140203840405625),(5,77380661267709582977196073),(8,9408852905717811847220),(9,4169401049958079438853),(15,66498889919009148279898245),(16,824226905892225049),(17,9408875406115842981921),(19,139103321989303),(20,12953264180),(21,1148534461332889648),(22,38084963779533401053650969),(23,990911778010693765),(24,108312969494662),(25,14942245545807989440537),(27,21442154627079),(28,31132976130367742489731097),(30,140201960611880),(35,100609676443681),(36,123155503390753),(38,12953108532),(39,3394583755666279964677),(40,1148541064509857877),(42,37783064370525570110726185),(43,508946894765039623),(55,255041945181172799619350069264),(56,8120885333),(57,314473646348316744244521140240),(59,549493036313665555),(60,9408965495703126597673),(61,84122438541352),(62,633893306877504030442919567393),(63,4169319985165457760281),(64,80274080735272),(65,631421964071191470241201152150),(66,84121834528808),(67,563012082338471968),(68,84122371432488),(69,348491517230434214730128642959434188136472),(70,968384433756512296),(71,7379346223155702169641),(72,12913153244445618585620),(73,69827377356839),(75,869289846107152517),(77,309512817070758266782334631940),(79,2029380561430907093001),(81,139103321989175),(82,9372053975568166846516),(83,42540468488705584372361588797483647101),(84,42373706440183312083008550176358318133),(85,8117490733720175542417),(86,1148524020133732499),(89,74355948493304302285168775),(91,29017540436006924517302316),(92,1819489987813892140),(94,7379269653164534194229),(95,15100813328),(96,9408708772935536656529),(98,2535578530158234858542726170157097),(99,171523084407739596773551004225328808009753),(101,5172633483935156754003092260069408),(102,20937876514619975096159613612529623048),(104,1148557008301646037),(105,1148536666664902803),(106,2535581006038756241241284419207212),(107,2535509191007744328640678286475268),(109,15503646772),(118,562985691509088288),(119,309519165554809381203818651673),(120,3099287203109908037636),(122,9076662876009137332276),(123,8301994206005082398760),(124,75260318252968777603358761),(125,123709555384467),(126,117107988783156),(128,1121514514984083508),(130,2535581006038756214205941887082521),(132,508950193501446151),(133,1393950399487636765947656400258181032044732441),(135,123154966519841),(136,117107988668468),(145,4648867767190615851046),(146,77077876478043213882990745),(154,2555893129225628389310410262913049),(155,7932924198947870810152),(158,972865490711134248),(159,968384433085423656),(164,9408825884671951413449),(165,9408807857626909409320),(167,77380660758732454326886441),(168,139096341798996),(169,6752071343057886617641),(170,8301904111468586385432),(171,26391030734853),(172,1139534415212478548),(173,140202162528380),(176,55312968442330208312623145),(183,972883632652877957),(184,9334953287748799856712),(190,97926127704614449493213188),(193,123705863905296),(195,38085332642344636151996462),(203,9408979006507377393704),(204,77380661330760535033577662),(205,90718635196456),(206,11073388584),(207,1035875747950420009),(209,11611185204),(210,42373706432749020320318170336841883692),(211,11074052148),(212,14295834777),(215,9334737114967692730421),(220,19345100784849024109084679),(223,508929300297359377),(224,4021678473083544305710),(226,100617059360808),(227,96218475716648),(228,968374534258720808),(229,127005875298344),(230,4686035997458044715068),(232,9335047914476721348704),(233,14228070487),(235,1035923583015108649),(236,309519165554809381203885752345),(239,279794096210708672109986496516),(245,792724803009544232),(246,279794096210699653364920139780),(247,1148541614467563644),(248,792724804889280552),(249,562980193548214313),(252,220455974060076),(260,4686035998006323879961),(262,10773132748769539981316),(264,138544975421525),(265,68727664771117),(266,1787969185918386194),(267,34155954847770358214500372),(268,3579051198604076458009),(269,9445872497404247769121),(270,572013783363952695),(271,1148534461534511189),(272,572024226576769071),(273,309521886191296826383117172780),(274,508963388110790697),(281,572013781216280623),(284,61026586763311),(285,68725651234869),(286,16174882856),(287,12952436760),(288,594278926820349147665411408005),(289,436895897461628953),(290,74357424376948135702872105),(291,1148554810285105371),(293,14499703821029274386472),(294,116556621946973),(295,136904633409618),(302,463910897015136263),(304,563003285439995957),(306,279805582297312136092923109401),(310,508967237542486033),(312,77077913367004664346181656),(314,106114751782952),(317,139104395731121),(318,106114751766568),(319,2535603291981999306071587867402265),(322,84122707042437),(323,106114751537192),(324,9445872508949119574056),(325,72845455346594921403482248),(327,2515288688985080321183351654653972),(335,12282388532),(336,12550823988),(337,12013690932),(340,5111711973284187454607561032073269),(341,2662693),(348,103366039732276),(349,819690320177823768),(350,90170222338100),(351,846774597487591476),(352,103365100077108),(359,309512818251381413798393987076),(360,9335137985368415305780),(361,126447528615977),(365,9408875425917187055816),(367,882795697186939013),(370,116551789518869),(371,16643711061),(372,53882311630898),(373,1459209714809741316),(374,1393950396995070580239846339920270555785502744),(376,42373706440183312046115062028939214901),(377,9076766462650870865972),(378,5192928277476399803536073022775348),(379,328785315336847367),(380,9076662876008936013876),(381,1148550411231879369),(382,16711688345),(392,309519165997400627436425879556),(394,6815169433920379027678899676250128),(396,4686036000755103023157),(397,2515298598550724719111942181355524),(399,9445881521099935449294),(400,139100906020916),(402,106115557072948),(403,12953559092),(404,1153054010859290769),(406,140750441865361),(408,12684992564),(409,139100905906228),(410,140200551743542),(412,8486511133003174289449),(421,787368252881775604444546121774),(423,1432213955031851062),(425,106115690905654),(426,1035937871296913449),(427,9076667382909312073768),(428,140200686117036),(432,8486470661089399333011),(433,4169428084751191056391),(434,19647369106217581253271556),(435,1148550411231617196),(445,15100813376),(446,571992890830880815),(447,2535529008627396288674104045092910),(448,7895855035226115022873),(449,65289853454961072554352700),(450,309518862548492140661449261076),(454,7969961814378463568022),(458,9335065929424986906758),(460,27203967239142594794635270),(464,10268180532),(466,4685720721841541390354),(469,13489799208),(471,1769943792292634630),(479,37781182613461273589989380),(481,60480052453383),(485,8338666980381593083924),(486,68726724984883),(487,1148536115431915572),(488,9408879915220948369448),(491,936862535235256431),(494,5172583969359257645680422563233926),(495,616559429417641902412424970372),(499,69826370838587),(502,6612318096553315727870111797805062),(506,1017903684128563285),(512,224306412503116),(514,309519165960628739777614954540),(524,15101239449),(525,463918595274424375),(526,139102583955577),(528,39881687938962874232937166036769054800),(530,138001326964788),(531,1148548759615365286),(532,1753300),(535,56631426162767),(541,77078097870500593183211686),(542,9445881502405955821775),(544,77380144799408473029222553),(546,7674777889197714972805),(547,1787969185918369801),(555,15052948532648913477649),(563,103366374359080),(564,869299194304798760),(565,968391031362994228),(569,633901168695811223512527077591),(570,9408807857626910064692),(573,66801010715975157009154181),(575,9445818456959310553289),(576,69825900978223),(578,4685981958110337048617),(580,1080987069898621072),(588,14351972260597132320786),(590,37783101291039164658663484),(594,118207768879236),(604,1842001387404394521),(605,309519165554809374606010613785),(609,118210789040275),(612,972895729965523097),(614,1035947224730230935),(616,118761685827734),(618,524924358466898575778549973036),(619,1013428127551529110),(634,1121515618521759816),(637,623994322433242836887278977048),(639,1148557009912299708),(647,3542193743102302847003),(649,140204711608374),(651,38388006873149258003284014),(654,38388006967750691788636218),(655,139102583201876),(665,9408807857626910089256),(667,1153045213960806560),(668,4685968447310448222249),(670,4685981960860659458085),(671,90169886089268),(673,123709488275657),(674,4464621016580968751121),(676,5192928282312287594472423474921662),(700,1480759518735630159382039777918980),(707,5608247083309310836769),(708,1153045214430691473),(710,26106183779),(712,1153060607123562689),(714,972894631594598548),(715,1108009217821417670),(716,77380661402830220276432948),(718,3800421132488487018521),(727,38388006963242141405921340),(729,572025876515356719),(734,1892392),(735,15503794216),(738,1974312),(740,7969682573058819375249),(741,1646632),(742,17531453764976302853758994),(743,802222928558244474498472001585),(744,16711753768),(745,1117024664419893289),(749,1148557009912258713),(760,1116954834894135313),(779,391853303446970375),(782,1139534963693428788),(789,10805780496),(792,14295441480),(802,1013428677844312217),(804,21103766337807413642596781072987815977),(819,123709488275508),(822,4686035973815725793288),(823,1121514516997472409),(830,1121520017039098049),(836,118211794960436),(838,20771479561851480124220328282301956120),(846,106115691372596),(848,15089796980401340850194),(849,414377898989232148),(850,9445872513899807907892),(852,123616096532843496781291541),(855,418877101442629640),(859,1148541614467752086),(861,558497486722416716),(863,140754603065534),(864,62127776178221),(875,2039848),(879,1013428127954141205),(889,213856219611140),(890,216055242866692),(891,218254266122244),(892,414377898519330836),(893,213858904293420),(894,222652312633348),(895,224851335888900),(896,1148550409083887656),(897,3099426816347825291268),(898,1787958190802116614),(899,563000534983155748),(902,508942495712141344),(903,2361467000100808409132),(905,10847144912742462414854),(906,382846105198592005),(907,136903627317395),(909,68312168067065630916313141),(911,2875675),(914,2576175524018721153735848651767828),(915,3350811),(919,3318049),(920,51132458672198),(922,3219749),(923,3252517),(926,3350821),(929,3252519),(930,1121520016569147446),(931,436899746289295377),(932,139099228020788),(933,216057927548972),(934,76171181937636324149952553),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(943,3350833),(944,216060075294796),(945,1842018978516606982),(947,572019282331172911),(949,27808430148951558582378502),(951,3350845),(955,4648863265240792809516),(957,1974374),(958,1040437629076996246),(961,3252549),(962,1153061709118185655),(963,3318085),(965,3187015),(967,3252551),(968,1765463834782605328),(969,3318087),(971,222657145061452),(972,1801487135586017298),(973,217709342736460),(974,26643054691),(975,27381252195),(976,26374619235),(977,33853465129440271045066768),(978,554003234219024457),(979,3318097),(980,1393950399487332507512822236145684633853698085),(981,1646704),(985,3318109),(986,572024230469156911),(989,29140413784069),(990,3318111),(992,563017027187785773),(993,917576),(996,14905541237437054328885),(997,18135842856281025699545094),(999,20771479561851480493236275650102632472),(1000,3285357),(1004,20937612838337926415639070233078210578),(1005,81373725884456),(1006,1148518522240204950),(1007,1139527816666292357),(1009,35737819275296),(1010,14647106647829904506884),(1011,42374213577149086564613025022574321719),(1012,824242854582960260),(1013,14942277077601376845828),(1015,1139543209829392544),(1018,4686036006804967317569),(1022,140754468692161),(1023,314474553079750607941631688748),(1031,508966138433626185),(1040,983142),(1043,2292135139809956572163195141242889),(1044,2576175538827914847540069577990149),(1057,123708011634800),(1058,140204713124060),(1059,563017027993190445),(1060,4169459592355054501933),(1061,21460573363691889757585447),(1062,35738087759892),(1063,56629546967087),(1064,508967235394977837),(1065,1157557610485874752),(1066,139100905013300),(1067,140754468700334),(1068,2271867587300460226150969687719952),(1071,106113677393944),(1073,15090008645184774283296),(1105,1013427027100229785),(1128,7969817686545534189713),(1130,8707854111820072910996),(1132,110511187443849),(1134,382838957635182617),(1135,382838957366747161),(1136,72846488364282292471103628),(1139,46732801212441),(1140,2576009637332894140240437096529924),(1141,572024230469492798),(1143,869299194304921649),(1145,69826370871351),(1146,14295408774),(1147,9445872497405791477908),(1148,4161200181),(1149,2576175538828874190838386907365422),(1150,95668518723636),(1152,972894631594893445),(1153,39034340671495),(1155,1013430326977044532),(1156,1157562001888608320),(1157,27203967239144241109204998),(1158,432395048022818892),(1159,972894631326457989),(1160,77078208451877046538616985),(1162,67707778903647234107318293),(1163,37783101318059662709833774),(1164,572025877320769606),(1166,270246217769164845),(1169,534854480019374285745644036149),(1171,10805780544),(1172,10268876852),(1173,7969952790685863157800),(1175,1013427027905683604),(1176,30240126828564),(1179,1153060609002799292),(1180,17531453764975203342032917),(1181,3320765255823988736044),(1182,136904298913985),(1183,140754200232119),(1184,968391028141760564),(1185,77380661380305078199910573),(1186,117107988676660),(1187,968384434159108228),(1190,990910679707459732),(1193,40133852299271),(1194,31131979875570177766735876),(1196,25389656068923175989297158),(1197,14832804046),(1199,972894631259349139),(1200,65289927183382874245963879),(1201,139100503089204),(1202,140200551833772),(1203,1753173),(1204,4132570628148563394604),(1205,10805780576),(1206,1013427024415604872),(1207,33551454891329966674599942),(1208,1139547609419489463),(1209,79169199546393),(1212,2576168110887034154394895247589420),(1214,4686031508153813434415),(1215,968374536339898420),(1216,100615582834820),(1217,140204713058519),(1218,119861063303365),(1219,4686036006804967260237),(1221,7969952807179208827016),(1223,117108257235078),(1225,508942496181854240),(1228,508967238280945737),(1229,69827377725500),(1230,571992890495336480),(1231,571992890495352870),(1232,9187451443337139265588),(1233,84122639843460),(1234,10268876934),(1235,609131789255725604258800877700),(1237,16979533911),(1238,136903963369685),(1239,139102651064521),(1240,990895282383364229),(1241,7969952794534355320872),(1242,900803498021822473),(1245,3320792278522472734724),(1249,32989040255012),(1250,100616321007668),(1251,34088551882790),(1252,100615246479400),(1253,13825794191),(1254,10000318516),(1255,77077544414123640489361580),(1256,100064081485877),(1258,571987392802971689),(1259,4686036000755103006775),(1260,69827377856604),(1263,1153054008711504032),(1264,4612100396326712680473),(1265,508960090381426720),(1267,562985691106377760),(1268,37783101264002721608179737),(1269,508942494772543496),(1270,508960089106333704),(1271,4169401049959085973529),(1273,3691421734),(1274,563017031214440493),(1275,4686036006802416959543),(1277,633899656173320000190058741935),(1279,238718270792998917),(1280,68727664648261),(1281,4132561606655657492524),(1282,4132561614353581309996),(1284,117109934825524),(1285,382836208453320729),(1286,37936842579973),(1287,633902378027459203914215727257),(1288,9076694401208206639236),(1289,414377898519330841),(1290,27203708975713965157310508),(1291,32989040254996),(1292,562985691240636436),(1293,508960089106333764),(1296,328801260268757017),(1297,88512363921416),(1298,9408807868623838453892),(1300,68725651431484),(1301,37780961243521341529948178),(1303,382843355278901268),(1304,68723436593172),(1305,97868145918004),(1307,18135842874295424141959174),(1308,105559626096665),(1311,4132561616001506328620),(1312,1139548159443697837),(1314,18777414486429685263587256680030216245),(1315,9445746393866841956512),(1316,247727118711201797),(1317,972894631594459229),(1318,572025879065534511),(1319,139103053717710),(1320,18135842856281024625795076),(1322,463918595274367017),(1323,563000534983155732),(1325,990910679572750469),(1326,1013430876733325513),(1327,14647178713120658104329),(1328,7969961814378463568007),(1329,179778674761804),(1331,33854018585804027250196524),(1332,118211795673241),(1333,563017031214342189),(1334,567503036843933772),(1335,37782363340203724858834988),(1337,436884902009708561),(1338,238717171281371141),(1339,97866468073524),(1341,77380587593326026394345497),(1342,972895731307806868),(1343,328789163828887577),(1344,60480052453446),(1346,9445881489757880590388),(1347,508946894765105169),(1348,9445881522747994710209),(1349,106115691372716),(1351,77077544414117043620905126),(1352,2576145825246096493595024995975200),(1353,1121520016971981000),(1354,972895730301067411),(1355,118209782145156),(1356,4648867771589668995111),(1357,38083524784862569146236972),(1359,3800358077694784905233),(1360,12953559214),(1362,1139534414206214216),(1363,38387490413869084560539692),(1364,1139534415010627648),(1367,77077507475602247387824328),(1369,1153027619761291424),(1370,572019281995890735),(1372,9445818456959042052256),(1376,4990062091780815136696132941717512),(1377,4990044759106894406187790411268144),(1378,972865490711134341),(1379,972894630654484501),(1380,38083524775852071222394924),(1381,508946894630887441),(1383,436895898267099206),(1384,29139474259987),(1385,1148524020133937318),(1387,9445881507352281227316),(1388,563009333223759925),(1389,508960090381033489),(1390,968391031027605556),(1391,124807187562548),(1392,544758604907044910778602954773),(1393,124805576818740),(1394,9445746396066267922592),(1397,36876001039406278252265522),(1399,56630687973449),(1401,495452589698654246),(1403,1108016912255041711),(1405,1107986125392363572),(1407,572025875844210733),(1408,1819489987679658030),(1409,35738289020960),(1411,572019282331623472),(1413,1080943079768596521),(1415,1139534415213011127),(1416,1121520016569147575),(1418,1121500773101920308),(1419,77380144799408472895103136),(1420,8855337958878606925848),(1421,1842040971433844782),(1422,314474553042884143590664642606),(1423,633898146602546530435076145214),(1424,7969952822022145908869),(1425,21104030014089462360109902238228889646),(1426,69827377872958),(1429,2576138397605417973879515526840364),(1431,563017030140862524),(1433,6936714396142232043541),(1434,4169401060404647960601),(1437,8389353532),(1438,508960089106317320),(1439,382843355748802580),(1442,1837530776884428881),(1443,77380661420849012738285638),(1444,508942496047636512),(1445,4575283472122610548780),(1446,4161200147),(1447,77379554458557169306640404),(1450,572017632728301606),(1451,5570543671),(1452,436895898267099168),(1453,572019281995743270),(1454,4575080794195117850668),(1455,4575067281746565644332),(1456,382828510462550021),(1457,463924642386993193),(1458,14905541237433698803765),(1459,1148536116775346377),(1460,30239925542919),(1462,9298113876332685008950),(1466,1842018979590438937),(1467,40134926139417),(1468,572019282331623504),(1469,12953329680),(1472,37782916774043436552929324),(1473,5111781310923520682971924109066400),(1475,4648867771589467684908),(1476,4648867771589669011500),(1477,990910679573217301),(1479,68725651243067),(1481,1148555359906619582),(1482,69827176046639),(1483,279807697290302658488111005712),(1484,33852284393686771224117264),(1485,2576143337577404545406726624821264),(1486,127008023158985),(1488,1108003720128962710),(1490,1567320846489067599),(1492,1139542110049198132),(1493,1148550409084133428),(1494,463909248687333417),(1495,508950742586286127),(1496,247725470450524196),(1498,68725651284027),(1499,56631426146377),(1500,2068956826090948387987620001529860),(1502,31133160660864922755940356),(1504,139652339761278),(1505,1157494381789184064),(1506,1148550411634352318),(1507,990910129817288852),(1509,360328107062009881),(1510,572025876515348512),(1512,328785314934104084),(1513,22542136057863),(1517,990910129817288756),(1518,69826370846779),(1519,1148557009375125556),(1520,727939572700690847966047551493),(1521,1837521980522930254),(1523,9445881501854052163636),(1526,4981035277801776291860),(1527,90712930852872),(1528,7969961829224622252167),(1530,1148553161084510380),(1531,117110941868084),(1534,116004651442244),(1536,1153060609002537147),(1537,88253983147315782721110020),(1538,222659628245068),(1539,217711825920076),(1540,1576329145054052430),(1541,1121517267924459668),(1542,1139534415212847257),(1545,137999716352052),(1546,623994323171292798251346698293),(1547,117110941712436),(1548,981902929958609095),(1549,562985690569449504),(1551,463901001410486308),(1556,1040450275608043652),(1560,13221093449),(1561,53331616145476),(1562,364831706756415513),(1563,98531513046213137300832328),(1565,309518863323345474195628040217),(1566,463906499438460975),(1568,255033179546539802133392408580),(1571,631423775983775994486872047654),(1572,563017030878896181),(1574,9408960997608574746814),(1575,123709890928846),(1577,1121528813467656345),(1578,4685909879624235933721),(1579,2147688453),(1580,1139547611433017560),(1581,140204444491929),(1583,1139534415145738326),(1585,1153061709319946433),(1586,1139547610023387289),(1589,972895731106373785),(1590,626472622134718654160500687036),(1596,1108004270018576531),(1601,972865490711117959),(1602,562979093835259945),(1608,1085491219885859022),(1609,140204712829121),(1611,227806659780197648862900715545),(1612,120960709206217),(1613,1153061704621768876),(1614,11946467380),(1615,1013430876733251732),(1619,4575080794195117850661),(1620,12282339380),(1622,4575080795294830805029),(1624,6107602964),(1626,15053106167432971141196),(1627,990910679573217413),(1629,53330676228116),(1630,9335178538107838930996),(1634,1117010369560707136),(1636,8523368657784918974599),(1638,1153060609002799297),(1640,140204712886465),(1641,37783433377460240830177313),(1642,7969817682696907849860),(1644,4094124087),(1645,1112515566226948150),(1646,1787975236655292420),(1647,75263528333258758529654836),(1648,972894631594926228),(1649,9408879927867479834831),(1650,436884902143926289),(1651,572025328839942191),(1652,549493036112338997),(1653,1148536666665402503),(1654,4686022496006085025847),(1655,1013428677710028948),(1656,1108004270019068039),(1657,136903627808903),(1658,53331213099025),(1660,1139529467276443801),(1661,139102651064473),(1662,56628540252201),(1665,123709353959572),(1666,1013428677173125280),(1667,572025879736934462),(1668,436889300593090577),(1669,3542162218454667067412),(1670,8302025743848468381841),(1671,119989282180510362326441990),(1672,174278633439308),(1673,571992890830938160),(1676,1148550411231912081),(1677,69823350890546),(1678,69823350890549),(1679,2039880),(1681,508967236401635369),(1682,139101174472756),(1685,1108003720129036441),(1689,990910129816936500),(1690,1108005919353659542),(1692,140204712665271),(1694,77380661308242536896782496),(1696,91816133935174),(1697,4575283464424686731308),(1699,9999425544),(1700,959367336950964276),(1703,3136194219649938956308),(1704,30829748465705265861550086),(1706,382836208453361689),(1709,4685981958109330333737),(1710,224307687694414),(1711,38386715538020300621275180),(1712,88859848212345678522023942),(1713,4612235519709502054470),(1714,117110270623796),(1715,83569393803297),(1716,1842018980395655174),(1718,1013428127953748101),(1719,123709689569481),(1723,2576175541549953472209375438929973),(1725,1013428126947401881),(1726,56629546901545),(1727,123314603001751481291939888),(1732,563000534513369133),(1736,121502545084448),(1737,118211795820692),(1741,140754602025023),(1744,1974392),(1746,1842001386330562566),(1748,1139548160853287132),(1749,9445881440273816805417),(1750,508960089911697440),(1752,4649079440771954163756),(1753,14905541230836763238432),(1755,9408924968811555397777),(1756,1139534415213011092),(1757,1013428677710069908),(1758,139104395993140),(1759,123709756711113),(1760,463893304023654407),(1761,1148557009711120609),(1762,40134926082068),(1763,5839044627),(1764,56630687899667),(1765,33539064520742),(1766,56628540219439),(1768,3394583758416736583686),(1770,292756517445337105),(1774,3691298835),(1775,563017029335531597),(1776,16980287540),(1778,4685936901221664596009),(1789,62127776063527),(1790,37480869867659605177909324),(1791,563017029805154349),(1792,118761685573767),(1793,118761685328007),(1796,3578997148809330630676),(1798,123709689569425),(1800,1121515609998917656),(1802,30829305680793252013326340),(1803,4575211414528975290444),(1807,21762140573662811898560516),(1809,139104932864215),(1810,508967237542551600),(1811,222854899623056136559195734025),(1812,436896997912944708),(1813,222852783929048800919285923860),(1814,9445818439365111021713),(1815,60480052158502),(1816,60480052191273),(1817,1148541614467260563),(1818,572013781216305199),(1821,7969961801733610045575),(1823,3542193746401240399948),(1824,15053106176229332672544),(1825,572025879736991852),(1826,62127709102121),(1827,217709812572236),(1829,100615582687284),(1832,11953868506118054551622),(1833,9076870067985174806567),(1837,463904850171043881),(1839,29017540449518823783596048),(1840,292766963879583761),(1841,463901001410486280),(1844,463918595744276548),(1845,508929300431577105),(1846,887253111956381721),(1847,314470926228392185669124931588),(1849,549493036447866899),(1852,7969961814378463568008),(1854,1153045213960863904),(1855,47833453936695),(1856,968380035038740532),(1857,689133216293068936),(1858,1842007985816510510),(1860,4685909885668730912772),(1861,436884902143983641),(1862,4685936903971114770473),(1863,2535603291679103700820683603165228),(1868,135802303840308),(1869,56629010030633),(1870,328789163828871193),(1871,572013781887410217),(1872,1035941177416278183),(1874,19647000139804861551255560),(1875,69827377856572),(1876,4686036006804967137335),(1877,382843355748802585),(1881,17114986961677228093904426061900455940),(1882,124257968168997),(1883,27203708975707365537128454),(1884,68723436593188),(1885,14647174208971610841094),(1886,34088820334630),(1887,4685981958108189401125),(1889,46730922057736),(1890,436891499951816712),(1891,69826370871355),(1892,1107989974220161063),(1893,1824010629938421776),(1895,29017540436006924584230928),(1896,1139533859148005463),(1897,360328106927792153),(1898,562985691106394148),(1899,283753167957860360),(1900,212949263467218826628199448582),(1901,508942496182009897),(1902,8389492827),(1903,68726724976693),(1904,2535603291982183741980529763196974),(1906,1153060609606721729),(1908,2576175538829759688598221079699511),(1910,563012080190865453),(1912,62129789599789),(1913,508963389318750249),(1914,4169459609948582846505),(1915,47832446869511),(1916,30829748429675369062522886),(1917,558508482644123696),(1918,563017031214809165),(1919,123315045795677840750624845),(1920,1819524072808636460),(1921,572019281995808830),(1922,2039910),(1923,4575283472122610491436),(1925,123709555384453),(1926,67627347927078),(1928,1130522268021588116),(1929,207993573673852652391512604693),(1931,56630687752199),(1932,56631426015279),(1940,22541666254855),(1941,1013428677710053536),(1942,98531217785703672605704233),(1943,7583948848),(1944,4612194978517299568672),(1945,37936372719621),(1946,5839142991),(1950,14905230449475850674213),(1951,563012081197621296),(1953,16979746868),(1954,283753167957860388),(1955,572024230267854903),(1957,68725584339004),(1959,15101305038),(1963,631423777828923336450127544492),(1964,69825901027369),(1967,314474250848322724232163868748),(1971,1130507972356915350),(1973,712789),(1974,495452588758982663),(1975,508967235126427693),(1977,155037179813915),(1979,29319661237469937213710406),(1980,1121517267924459716),(1983,901257829469489385695336783913),(1984,1139547610023141430),(1986,50583239565331),(1989,9076667379610442629270),(1990,26391030702085),(1993,1736791),(1995,1892472),(1996,14905541204447678767136),(1997,292763115857453076),(1999,1892424),(2001,224306412527692),(2005,62127776047141),(2008,9408979023553701273813),(2009,1639378441399410732),(2014,4685909885671885496364),(2015,508966136890007593),(2017,807160482324201356930176049158),(2018,292763115857379348),(2019,119860794851527),(2020,15101304956),(2021,139103322218702),(2022,382836208453361669),(2024,328798509677707281),(2025,563000536124137532),(2026,436884902144081945),(2027,69826370822199),(2029,563012081533165641),(2030,835656),(2033,609131486839735705318500483206),(2035,9335137974922383663249),(2036,123709353918617),(2037,571992889958408224),(2039,572019281995685929),(2040,508942496047505425),(2041,8214690355266556165292223898001429),(2043,4685756755037546512428),(2044,14905478154053365456928),(2045,238713322386694149),(2046,141304224686144),(2047,139654150996040),(2049,117108257234996),(2051,158880638222340),(2052,132504036884544),(2054,1824004580007124998),(2056,29319882611911819633696838),(2058,382846104058011673),(2061,8255103046),(2064,563012081197359145),(2065,1148557008301678808),(2066,553996086185402441),(2067,9372080965826292457557),(2069,314474553079804653335378083886),(2070,563003284903239712),(2072,7637821338010592051336),(2073,1108003720128938137),(2074,4169428067157797052452),(2075,4612194960923569856553),(2078,360328106927661061),(2079,3800358072196287201305),(2081,1040450275608510671),(2082,59927746158624),(2083,40134322102279),(2084,12818243637),(2087,562985691240636452),(2088,4648863265240792793127),(2089,1013427028107010208),(2090,4648867770489754763308),(2091,1013428677710053521),(2093,9187564039927376838863),(2094,120411020501140),(2095,135800693096500),(2096,29140346839060),(2097,136904298897532),(2098,563003285440143392),(2100,7969952822022145548340),(2101,140204712845505),(2102,9408979007059282010313),(2104,98531217821736868141146180),(2105,1148550410560610476),(2106,118209782268051),(2107,1040450275608510614),(2109,572010483352526873),(2110,11953868502269360668676),(2111,990910129816895621),(2115,60480052543567),(2116,117106310848599),(2118,21103786568223535939442643953273323524),(2119,25389360857959355314749446),(2120,959370085729984564),(2121,1153061707843330238),(2122,571990141984759834),(2123,38388006891177951707627582),(2124,436884902009765913),(2125,14362288213),(2126,309521885379608566890307633196),(2129,2039920),(2130,1153045214162231489),(2132,8855396532612066312278),(2133,9371900836136794628104),(2134,1144030862041358423),(2135,1144031967324389497),(2136,14363033721),(2137,9076770979995937505430),(2138,1035945576267456614),(2141,7121222423158285549708),(2142,490925348289355796),(2143,572025875709927444),(2146,1139533865389334624),(2147,1974344),(2148,382841706414252057),(2149,14362337377),(2153,136903762042976),(2155,38387564173816084314890272),(2157,1139547609352544404),(2158,66800088347237478248366220),(2159,123315045836211887536816206),(2160,972894631594934405),(2162,274853519207739438184538759212),(2163,279253416419860484),(2164,1153061707843231934),(2165,4611978786491718869033),(2167,4169401045560502591513),(2168,4686026990258722816076),(2169,14631419981),(2170,1787969186388189202),(2171,37783101241483074338103300),(2176,97926201500596290023645188),(2178,37781145733485025370120217),(2179,8486074299786130366519),(2182,1134976931260276789),(2183,9445881515601102069975),(2185,802222928558244474498941788230),(2187,972895731307413637),(2188,40135731388421),(2192,14295408692),(2193,563000535318700052),(2194,572024230469304367),(2195,18136064248735107538690054),(2197,5302198280),(2198,4612235519709502054408),(2200,544997682218082321),(2204,13429792697192867651637),(2205,110016861820450413839032364),(2207,216195324518277127),(2208,2576175541549990442262564948262970),(2211,139100167544884),(2212,4169324478868675223593),(2213,21103766337807413642610294070893183017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc06282fb10cd 0x87c01580090c3e 0xca203ac03d00a2 0x1fec4a180d99e9e) (w 0x24368802b04a2 0x36440140eb80a2 0x187c4a180eb018a 0x99c00486d104a2)) (q (w 0x87c01e80510056 0x2403a83670b86 0x152c053407580a2 0x1fdc24183291a32) (w 0x1fc2053c6610da2 0x89c06e809917a2 0x8c00883311466 0xd9c2f18be7053e))) (q (q (w 0x87c1338075014e 0x2401582510da2 0x3aa008c03d00a2 0x44015803d04ce) (w 0x99c05383670b86 0x944028821f007a 0x22008c0090056 0x4600880238b6e)) (q (w 0x36dc273800b1005 0x1d601e80090da2 0xdac1da8a6f188d 0x3a6c6d5833b067a) (w 0x97c129881d036a 0xe441b40a78cc2 0x87c00486d1014e 0xf4133801100ea)))) (q (q (q (w 0xbec41780510056 0x242db80510012 0x2a41784011a136 0x20ac5d5882c8073) (w 0x4403888330072 0x20da01cc00900a2 0x20cc01e86d10016 0x2e02880710012)) (q (w 0x3a6c101833b0349 0x204c40e8075a0e6 0xe400584e7043e 0x240088833007a) (w 0x692005c05100e2 0x3a6c81f833b040a 0x144008821f0056 0xe40058837007a))) (q (q (w 0x21e403a88908017 0x240088833043e 0xe401e805100e2 0x2441982fb0016) (w 0x20c4011805100e2 0xcf418491048017 0x19ac67d86ee8023 0x41240cc40238016)) (q (w 0x8c00584e10057 0xc42cc40399056 0x10248198cf10886 0x34cc80184230fb6) (w 0xb6c011803915ba 0x2c270849b0cc2 0x7b2011c00b0352 0x2e4c095833b01be))))) (q (q (q (q (w 0x16c20b86270be6 0x3eca018c12f00c6 0x203c3d890450fa2 0x14240188e170a6a) (w 0x116c59a81690063 0x21bc43288671022 0x2c253887110da 0x77a01ec67f0d16)) (q (w 0x116c59a90470fce 0x359c41c880d0026 0x20d4330867f0d16 0x29247598cba80a3) (w 0x30f40b483070602 0x223c448881504ca 0x20b402882931126 0x7aa028c023007a))) (q (q (w 0x9442ea8c6d1752 0x19ac2f98e250c4e 0x290203ac52108b6 0x1d45c983350666) (w 0x2cd4290812f00a6 0x219443388110b0e 0x19fc011887110da 0x168c6e5407580a2)) (q (w 0x189c70b8b5f0e62 0x96c63685d5101e 0xdd4581837705fe 0x15d429085090fce) (w 0x19fc34584a70cd6 0x124053c45b0016 0x2a6330881f103a 0x1d3c37e87430e25)))) (q (q (q (w 0x1b0c2f98ef10172 0x31619d833d0682 0x1bf412d8bb90ea5 0x2d347ea8e8b1606) (w 0x4bc02d8063018a 0x19fc330845b014e 0x2a441c80a782d2 0x19ac377807500a2)) (q (w 0x20b441a882f0046 0x8e011880c80a3 0xdac05c8a510df9 0x1afc2f98e251092) (w 0xa4c0ef870d0676 0xed4728407582d2 0x105c05c8a6d0f0e 0x1afc2f986271de2))) (q (q (w 0x2a628486ad0676 0x302418183fb0a69 0x96c3d787b90e9e 0x3f547458b03088e) (w 0x2c25386ad169a 0x3942062c1690a12 0x2e421a80d98f0e 0x19c481689f514da)) (q (w 0xcec05486bd1182 0x20ac03a80a7018a 0x1424097805b00c6 0x129c3568b3508b6) (w 0x1440058661098e 0x20bc41c802302d2 0x41b2011c82d106a 0x256c25e405189ba)))))) (q (q (q (q (q (w 0x10241cf84dd0936 0x144053c6ef221e 0x2c335802316ce 0x2a6534880c8047) (w 0x3ae01180c58016 0x20dc4f1845b0061 0x5a400584a7105e 0x20e40cb867f0d16)) (q (w 0x209a018c0eb0046 0x4ac53680df076a 0x4bc41b883d205a 0x129c35689e30a12) (w 0x20bc0b484c70016 0x326c4a28a32832f 0x2c0cb829f0392 0x19ac01886ef1072))) (q (q (w 0x20b441a80eb0046 0xc64878a968047 0x1445b3866b014d 0x3ec2011c00b0046) (w 0xeb478840518cc2 0x3a8402584d8814f 0x263c6b6800e81d7 0x126c67588111c66)) (q (w 0x19c4491419789b6 0x65c47c833b1726 0x110c26d849b0612 0x20f400586610b2e) (w 0x2c2cb84431b86 0x68600580a90cc2 0x23e419d80a71725 0x38cc4c7800f10ca)))) (q (q (q (w 0x33ac0d0881314d2 0x136c24d8aaf0886 0x29e330800b0b2e 0x424440f82ff0939) (w 0x6741d6800f1c66 0x251425f852114fa 0x68624d84db19d6 0x3c1f58e331029)) (q (w 0x29f41c883ad0342 0x126c26d8ceb128a 0x29c41e88370016 0x165c22183b11b86) (w 0x198401184db155e 0x5ba053c00b0936 0x2162708a25010a 0x68603d816f001d))) (q (q (w 0x2034005849b0109 0x7142134085814e 0x3c42053c4211542 0xb5c2668a97021a) (w 0x286c5c983910c9e 0x43633083b10886 0x9f413a83591ead 0x3a8402181ea834b)) (q (w 0xfc0f5404387b6 0x3ae02184d901d6 0xa1c712848907ad 0x11401f81eb04a2) (w 0x19841ea84d90096 0xbd2022c00b0936 0xc2454c404b8daa 0x2e4c3388a6b1246))))) (q (q (q (q (w 0x20ac47c89f30676 0x110c6e1883d0d5a 0x126c55786610b2e 0x20e4005802309b6) (w 0x2a5c26d8f0a8387 0x8c00586b70386 0x70e00580230cce 0x6f44e18fab146d)) (q (w 0xa4c22d8837030e 0x1ab441a89f30462 0x70c41588f906d2 0x61e41c882f010a) (w 0x6f61b4851310e9 0x1b540cc802b06a5 0x2c356818709b6 0x34e441e402b8386))) (q (q (w 0x2e0c04080a6830f 0x116c67a8b7b0fe6 0x19ac1b081a5106a 0x34e41ae80850cc2) (w 0x40c2053c1c30056 0x1fcc1438081012a 0x434261800f19ea 0x14cc1ae80850016)) (q (w 0x29e053802b0386 0x20e330808305ad 0x20bc41c80a71069 0x14cc041811d07ba) (w 0x49c005802b06ba 0x1f6a015c1c3010a 0x3ac7f140a781fa 0x126c33081a50086)))) (q (q (q (w 0xd645c940438016 0xb046098443064a 0x484088819b09b2 0x29c0218045001e) (w 0x214093849b0cc2 0x2c0e1802b0096 0x70c015804b106a 0xac0a588390016)) (q (w 0x1022015c82f0386 0x2340a4812112be 0x2e840058b6709ba 0x126c33084dd19e2) (w 0xac00585430046 0x2d9c3308ba10062 0x8e005802b09ba 0x30a46718a4f196d))) (q (q (w 0x8a015c49b09c2 0x411c03a40238b7a 0x20b4018c01302d2 0x1163658a888087) (w 0x27cc19d81ab0875 0x198430983d311f2 0x2c022883c8097 0x1d671f837e808b)) (q (w 0x2032042c6bb0ae9 0x30c4536402b8056 0x251c4af8c18811b 0x2d9c26e890f0292) (w 0x146028883c814f 0x3ae0fa8a051dbd 0x29e26e80a7099d 0x5ba011c5c50045))))))) (q (q (q (q (q (q (w 0x134c08a800f1642 0x198424d84e119e2 0x2c0d4800b0072 0x224477a88808073) (w 0x1b0c2f98cfd117a 0x8c330867f007a 0x1bbc01840fd8072 0x21d44638897110e)) (q (w 0x2072086c66b1046 0xcec45e888121de 0x43401e80fd19fa 0x21b201ec0230072) (w 0x33f446040fd8672 0x3f401e906b10ea 0x22c409403d8046 0x2192045c81f1022))) (q (q (w 0x22020a4c87113d2 0x33f445e88910062 0x2c253808b0292 0x19ac37780fd0046) (w 0xf434580230072 0x37c290809a8063 0x89488c812d15c2 0x116c036902116ee)) (q (w 0x219c408886f06c6 0x33f440e409b90e2 0x52667e802281fb 0x2b840a5c5210475) (w 0x452447c812d170e 0x224422d806d16ee 0xda400586ad0292 0x22f20a4c02303e6)))) (q (q (q (w 0x26c07e814919fa 0xc441a80230016 0x19840538039007a 0x445a018c00b0936) (w 0x13846148039820e 0x26e018800b007b 0x219407ec16916ed 0x41e4338811037a)) (q (w 0x4b20a4c09b1019 0x5240368b7715c2 0x2c0258a4f08b6 0x43441780310046) (w 0x2c5ce809b020e 0xc402280310046 0x21e2022c8351072 0x1bbc045804313d2))) (q (q (w 0x11434584a70cd6 0x2c5ce809b1056 0xe72021c0310046 0x1bcc33b877f225a) (w 0x27cc06f8b870366 0x1b4769812d11f2 0x116c0099149101a 0x2c0f984a70d5a)) (q (w 0x10c41783690046 0x2e7404d882b008a 0x43aa018c0310016 0xc441c40118022) (w 0x1241bb4031906a 0x348c2f98b930676 0x204c33f845b04d2 0x2c5348823102a))))) (q (q (q (q (w 0x28e45bb40438046 0x10c025c82f008b 0xc40c380230062 0x34e407e88828087) (w 0x29a44638893103e 0xc402180230016 0x126c33080a68087 0x3a945e8408b8016)) (q (w 0x21fc134804900da 0x223c45c881b1a72 0x8c0458043116e 0x10e005803114d2) (w 0xc4534804b1019 0x4372025c0230016 0x1c6c4e782ff03fe 0x126c2c7907f075a))) (q (q (w 0x22e47a80952176 0x1bf483f814b0ea5 0x23d41b1822501be 0x2a5c41b9119025a) (w 0x27bc1d884d9023e 0x126c22d902100da 0x1fca04dc661105e 0x136408f8a970116)) (q (w 0xec40b181670986 0x126c33089ef16ee 0x12c062809b105e 0x8c00580310086) (w 0x126c33080a71072 0x3a018c8350016 0x34aa01cc1150072 0x10e005849b0cc2)))) (q (q (q (w 0x12e41680fd0045 0x8c045c2d31055 0x203204dc0310b6e 0x2c04d8a690096) (w 0x37451140a7905e 0x1544050815f02ba 0x1b40fe814d0656 0xd84417800b101a)) (q (w 0x1afc342860d0812 0x2fd41ae8785178a 0x8c33080a70da6 0x26c0058a690062) (w 0xc641a80310b86 0x286c43880791179 0x40cc56e83b10722 0x203401186610016))) (q (q (w 0x1e6018883d0cfe 0x221a04dcb770045 0x28604d81691bc2 0x1e6018800b00f2) (w 0x284005802b1079 0x144018800b00f2 0x2dda015c82f0016 0x1144064051808e)) (q (w 0x116011800b14d2 0x2f7c02380cb1125 0x11444b88790cfe 0x56c01880230056) (w 0x1374678846a8057 0x126c330802b008b 0x20e2015c0310016 0x2b741d883911436)))))) (q (q (q (q (q (w 0x2034330800b2066 0x1af203cc82f0062 0xcec17f9121084a 0x21e41348e8b2132) (w 0x1bbc03c804b1126 0xc4330800b0cd6 0x286011802b0d16 0x2e1a053cbaf170d)) (q (w 0x439c5d78b89171e 0x4b45e3801b0a42 0x2cf481083912242 0x1b400586ad08b6) (w 0x1e41e788390046 0xc405083690056 0x112c222402b905e 0x3c1f587f721c2))) (q (q (w 0xec41c88747022a 0x2b7483484d319e2 0x204415d84e12066 0xf4c4ad40798936) (w 0x34cc1d88d7d106e 0xc400586612066 0x198403c880d0046 0x2dda03cc0310016)) (q (w 0x2643f940a18b0e 0x178c470809b02ce 0x12c5fa83250346 0xac018866100f2) (w 0x1984022402b905e 0x2a401540458936 0x12e0058031008a 0x8a03cca0908e9)))) (q (q (q (w 0x12c03c882d00a2 0x2c022802b053e 0x2c022882f0062 0x2042015c8350062) (w 0x126c6758875072a 0xcec0f7403189b6 0x2c015803111f2 0x338406981208063)) (q (w 0xaa022c409024a 0x2e2a025c00b032e 0x204c8218a19189e 0x136c24d8043103a) (w 0x11203cc00b0056 0x152484990e9178a 0x23e419d80790daa 0x1984018804b19fa))) (q (q (w 0x136c24d8ceb0a86 0x8c005802b0d6e 0xe4436f812c8063 0x8c0188a2100da) (w 0x198401585970762 0x2c01586670016 0x21e436a90a48063 0x35f444840458022)) (q (w 0x251425f8c4f2086 0x10c40a8897008a 0x150c011803110ce 0xec426d849b19d6) (w 0xac06886610b2e 0x1302018c0c50016 0x1b41c8812d01ba 0x8c24d80311442))))) (q (q (q (q (w 0x19842cb83b109b6 0x150c417802b0016 0x20fc011c00b0056 0xfc41d884c28057) (w 0x20da018c05300f6 0x14a429585091ebe 0x3a12021c45b0aea 0x3c041ba83770902)) (q (w 0x16f402140459f8a 0x20e4418802b0abe 0x18e40394043905e 0xe5c1bb82591806) (w 0x41c478083011602 0x1aa40228fc51c56 0x15d45ac85590802 0x20f436e8288808b))) (q (q (w 0x114039c82d0097 0x301c60287370f1e 0x157c5ac861f098e 0x1be2022c5750a56) (w 0x4e203ccfc50326 0x18ac41580998236 0x2a604487f28137 0x1e406e8d1d0136)) (q (w 0x343c000873708ba 0x15b42af8b59180e 0x35dc0254079808a 0x157c30f84b10c6e) (w 0x129404a828a8097 0x2a431581390fe6 0x1e4416804b01ba 0x15b42258b590ab2)))) (q (q (q (w 0x10c406804508ba 0x329c50b40438056 0x10c41840459262 0x12e47388308087) (w 0xcbc71640438086 0x10c41740798dba 0x157c3398d768087 0x2fb44d240958ab2)) (q (w 0x268c04c409b81ba 0x2fb2054c089050a 0x46c04c80a901ba 0x34743f9882b0112) (w 0x15bc2af816b02c6 0x10c015856b0092 0x2a62b780428113 0xc4a062c8ef0c59))) (q (q (w 0x1aa450b89310416 0xc404c40cb8ede 0x26c0b185711056 0x2cf2018c02b0abe) (w 0x2e5c6af80b10726 0xd1c1a48ef10c5a 0x156447c86b31072 0xac018855f0ae2)) (q (w 0xe4c2558aea8133 0xa4c6b486a11eda 0xe4c3c990708137 0x157c04a8b65163a) (w 0x15c447c80730692 0xac04c861f098e 0x22402180a90062 0x312018c82f101a)))))))) (q (q (q (q (q (q (q (w 0x325a021c33b0d66 0x157c50986a30416 0x3a4011883f0152 0xc6418882f0062) (w 0x1212039c34711f1 0x174c018408988b6 0x116c8a040958cd6 0x157c41c80998ce6)) (q (w 0x2a6295826113b2 0x40da058c3e716b9 0xa3a062cd231b62 0x348c56185fb095a) (w 0x20b42c782691f7e 0x148c2948857039e 0x1a2c22d86650a42 0x5b41348ac081a3))) (q (q (w 0x343c2f9872900ba 0x15646038dfd0ea2 0x166c2af8575148a 0x342069c45b0b1e) (w 0x15ac011866b0dda 0xb642d884d881a3 0x1df4520864d0c9e 0x34c29080d1065e)) (q (w 0x199426381270236 0x116c2a2882b0d16 0x34604a80310056 0x344083d0151019) (w 0x1aa414740d18062 0x34c5f185230a52 0x221c3a68fbf0bf6 0x49c196845b0a8a)))) (q (q (q (w 0x34e22d85451012 0x21d406990151045 0x19ac06886e70152 0x131c018856b0046) (w 0x20e401580950cca 0x3394359826c812b 0x25604a882e81a3 0x32c421a82371275)) (q (w 0xabc180830707e2 0x1ac22e8b590176 0x99c5398ce51fa2 0x91400740bb82d6) (w 0x15bc4318be281a7 0x218c200410d8abe 0x4862ac84530ae2 0x4961f58e2707e1))) (q (q (w 0x1fca09cc39917f9 0xb7a05dc0310176 0xec00781e50312 0xe441cc83e5006a) (w 0x1364261848d095e 0x156409081250762 0x3e142af811b0cd2 0xac01880bb021a)) (q (w 0x1fbc40440359056 0x2ee3fc81770ff2 0x17602e81b703c9 0xa5c0678f730565) (w 0xe5c25483bd0dfe 0x148c0358d0907e2 0x43622e86a90e4e 0x2ec41e8fe71059))))) (q (q (q (q (w 0x2542958be3021a 0xac2af80351056 0x4e426c40bb8062 0x9ca086c3b1077a) (w 0x97402e82050902 0x301c22e875d1a1e 0x4345678125180a 0x2ec7c2855f0ab2)) (q (w 0xac04a861f0062 0xd4415811b0cd2 0xd43bd8094806b 0xd64178031020e) (w 0xd402ecd1d0055 0x14ac0398044812b 0x3dfc5f140bb93aa 0x116c50d80cb0faa))) (q (q (w 0xd1c41c85290a56 0xac05d88f9095a 0x32e04a80350062 0x233c5e18ccd1111) (w 0x1e43f941078c3e 0x6cc17b4079905a 0x357c5f1818b0dfe 0x12b461985290a46)) (q (w 0x3f3405d80e311f2 0x14ac04a80cb020e 0xd401880230a42 0x37f467e8a44812b) (w 0x15642af88f90d66 0x8ec04c40bb88b6 0x2662af80bb13b2 0x1146e881b31b95)))) (q (q (q (w 0x26c20040bb942e 0x157c2ac86b30d62 0xac04c88388137 0xefc4cd4099898e) (w 0x11741c9809a8197 0x1e441e409b9a12 0x2ec47c833b0136 0xac4ea855f1f0a)) (q (w 0xac7c28fcd0196 0xc404a805d0132 0x389201ac82f006a 0xad202ec5fd04ae) (w 0x203203cc2b3195a 0x174441740958236 0x26e36b883a8133 0x20ba05dc22f14cd))) (q (q (w 0x302c06e80cb9c12 0x26c295883b1062 0x326441841078a42 0x41e290852b020e) (w 0x2032086c1031049 0x41c4188c0b0206 0x41e290852b1076 0x20fa090c4ed0719)) (q (w 0x20f4092c521108a 0x244432a8c6a8273 0x3e409c414989da 0x20ec083809b1072) (w 0x3e641d85c11042 0x3244370847f1525 0x10f4239831e820f 0x4e636682470afe)))))) (q (q (q (q (q (w 0x52e29089ad1061 0x348a0a6c0f91069 0x388c0a6415b8896 0x16e40068244829b) (w 0x3cbc486400d8cb6 0x576263883904d2 0x4e627285b90271 0x14bc29385c102b9)) (q (w 0x52c07c814d107a 0x416c08340f98dae 0x139436681390afe 0x21b408d8960820f) (w 0x3e6c89d41399bca 0x3e607c883a8297 0x53643f852b110d 0x57641882111069))) (q (q (w 0x3de441686d90b21 0x37f20afc0f90a42 0x14a4291868b0abe 0x1e20b5c45b0bea) (w 0x215c1498e5b0452 0x14844b888371056 0x3a436c868b0b72 0x61e1ad89fa82df)) (q (w 0x16e4417816b106d 0x20c40b784e91072 0x3e42e0815f105a 0x98c583416b8dae) (w 0x10b436b8e5b1abe 0x17a40c384091022 0x1ff42dc881d10ae 0x1aac2ea86a70c9e)))) (q (q (q (w 0x148c29486d9065e 0x14840b58817103e 0x17040af882d0cb6 0x61c100415f81f2) (w 0x1aac32786830bd6 0x20d20b5c6d90d4e 0x14844d6415f82be 0x231c29588a082df)) (q (w 0x65e126883c830f 0x5760af816f02b9 0x229a0afccd110ed 0x75c5694199a04e) (w 0x1afc08f864f15ee 0x196c2dc80830f0a 0x3ada041c35d0d9e 0x65a08fc3b5077a))) (q (q (w 0x20d40ae812502de 0x741ce41259076 0x57407282b482bb 0xe5c81e415d873a) (w 0x65e1da856482df 0x66e559827d1515 0x148441d84e50cf9 0x49607c882d024a)) (q (w 0x69627386e50881 0x3e40dec2fd1059 0x1d3a07cc1251076 0x79a092c305061a) (w 0x135c85941c39732 0x17d471241c589c6 0x134c25185c8839f 0x8ec7ed893a83ab))))) (q (q (q (q (w 0x7ae182891683bf 0x20320f6c4e70c89 0x432462041ef966a 0x2d2a0fdc293169a) (w 0x1e447541fd8ab2 0x894258863f0c6e 0x2cd422d868b1e0a 0x1e626f883101d2)) (q (w 0x295c2af855903d5 0x3c14112883d16f2 0x137c41880e900f2 0x1e6417880d08b6) (w 0x7fe0d8848103cd 0x20fc86980791071 0x1e641d80f90136 0x2d3210fcb3510f5))) (q (q (w 0x3a45e842279536 0x8be418822b9472 0x8bc40f81ef1025 0x22a0f7c4df20d6) (w 0x87a041c0830b72 0x13ea045cc150456 0x20c04588131ace 0x20d441784df03de)) (q (w 0x3e427280790136 0x37486d40799076 0x21a2041c06d025a 0x20c2045ccfd202a) (w 0x20e04181efa02a 0x4b406e8e6d0981 0x87e24d845b00da 0x12440ef83b513dd)))) (q (q (q (w 0x12c431f82b50316 0x3c14112883d01d2 0x87c22d80831062 0x3e404d880d1072) (w 0x20e41780791076 0x20c41a85471359 0x196c62c41df9076 0x20ec03c8083106a)) (q (w 0x22c80a889e843f 0x22e2dc86e3127e 0x22c41889e11059 0x3e441a821f107a) (w 0x20ec04d808300f2 0x1e6417880d03be 0x20e007811909a5 0x6f47828de5107d))) (q (q (w 0x202c0ba866e8117 0x3c143a3808910ee 0x22ea044c1bd0116 0x22445a887f0272) (w 0x2262dc82fd09da 0x20ec03c808b0135 0x4e67c0910c8117 0x48418481631691)) (q (w 0x21dc08d8c65107a 0x2240de808b0272 0x3e441d80790136 0x16e416940899072) (w 0x22c0a4882a8117 0x26c41d80790112 0x1e641d85c7105e 0x15646028b45130d))))))) (q (q (q (q (q (q (w 0x22e2a188348113 0x1e641d85c100f1 0x1f2a07cc61f2145 0x43d472341219e52) (w 0xa4c56441398ade 0x1b9c0cd83888293 0x77e36a85368337 0x1722089c11300f5)) (q (w 0x101c017898101f6 0x40c7f484f302f2 0x1b1432c8b46805f 0x1e4419421f8cfe) (w 0x20b417e880c8457 0x8de36c883c845f 0x2954436855d02bd 0x223c2ae889882bf))) (q (q (w 0x324c321816b02be 0xcbc2a986d91dca 0x26c03c8833107a 0x2f2a0afc8211076) (w 0x13e447b416b8772 0x154c0b588130206 0x2204443845b1212 0x57c43f88790aba)) (q (w 0x1e441d88330b72 0x171c41d415f8136 0x1964631415f82be 0x21ec36c855d1782) (w 0x3dac0af88a5113a 0x20e403c883b1066 0x157410f883e82bf 0x20cc78280990772)))) (q (q (q (w 0x20f403c88351076 0x13fc17f8b488133 0x16e40b4855d1186 0xee44f7416b8aa6) (w 0x20cc0b58d1f048f 0x57c04c883b00f2 0xf7a0afc835107a 0x21dc27c8cf914b6)) (q (w 0x154c41d8825021a 0xee42ae8cfd043e 0x347c41d410d9076 0x2644198821021a) (w 0x20f403c815f106a 0x26403c84288133 0x20c441d90631072 0x26603c88331ed6))) (q (q (w 0x157c77081eb142d 0x38d422d89870ab2 0x1e0c889410d8ce6 0x1564603811f16f2) (w 0x436086845b130e 0x1564535811f0f95 0xef422d82250ce6 0x245c80d869282bf)) (q (w 0x155c25d856f0476 0x2084123882e82d7 0x20ec2e3809b0456 0x270a0f5c839106a) (w 0x175c7df421f8326 0x8ae1dc845b1eee 0x20ec0de81eb1019 0x20cc1158f04837b))))) (q (q (q (q (w 0x26c0de883b0132 0x20bc2538079106a 0x6f641c883b0b8e 0x7ae04d8cfd1041) (w 0x20ec0de87451059 0x56c2c041eb83d6 0x3fc405f883f0bea 0x1fca05fc5470612)) (q (w 0x2fc366815b8b12 0xc2427885471fe2 0x6f404c81eb1042 0x203204cc83b0136) (w 0x6f404c809b8832 0x3dac45340999072 0x20cc04c8f92817f 0x1e641d80f900f2))) (q (q (w 0x1f2a04cd0a31075 0x8d42d440f98b66 0xb242ab8a14837b 0x52e339814a83d7) (w 0x41f2115c5bd106d 0x111c16582358076 0x91e3a787830dee 0x3102124cef913e5)) (q (w 0x116c03985f51de2 0x37c4e180190466 0x93641c82930566 0x116c03986c116b9) (w 0x20e41498233021a 0x20ca086c24d094e 0xf8410e810d0062 0x3734712410d80f2)))) (q (q (q (w 0x43441f42398472 0x99462a88c8821b 0x37c82386fd1602 0x32ec61e816901ca) (w 0x14f2086c293021a 0x6406f8c41041e 0x83e14989c30566 0x3f5c14982330089)) (q (w 0x85c0ae40458bea 0x5cc77e86911596 0x4ac02286731c86 0x1cbc3a78783041e) (w 0x8cc2fa8fd70ea6 0x8cc3a787050526 0x17d47eb8f6d0526 0x5761038f6e808b))) (q (q (w 0x83c0ae8d1d0089 0x22ec2fa82331fae 0x8ac149810d116e 0x4c5ae821e821b) (w 0x116c778874f0e6e 0x1d540448d1b1fae 0x8e47788fd70ea6 0x206c412845b0bea)) (q (w 0xa4c115810d103e 0xacc14b82148113 0x8561378d7e821b 0x111c7628b3d02ce) (w 0x157c3cb810d01be 0x1d5437d87570ab2 0x1262086c74f0ea6 0x1ccc2c686410a22)))))) (q (q (q (q (q (w 0x6406f821f8326 0xa5446e82b10566 0x662ae810d0cf6 0x28dc02d8f071679) (w 0x15642af86390ce6 0x642fe91251332 0x1cc44f1401988b6 0x15641f884010252)) (q (w 0x1bd437f878d0792 0x154c570423988b6 0x16f4455424d907a 0x954126803084ab) (w 0x4bc126c3e100f2 0x29ac2ae823900b6 0xac415b863901ca 0x3bc42fd8fab15a2))) (q (q (w 0x1cca00cc45b0032 0x1cc40c983c90f16 0x4c44f1808500c6 0x7459e423988b6) (w 0x854838406380c6 0x8e43c5875b02ce 0x14399873d0e6e 0xc4253821f0326)) (q (w 0x17f422d83e104aa 0x1e415a80630bf6 0x16c48183f0800b 0xb8c2ac8004842b) (w 0x1b042ae8b5d0cf6 0x162fe845b0032 0x15642ae909d20e1 0x19cc18281250f1e)))) (q (q (q (w 0x1b042fe85fb000a 0x41c2002c45b0032 0x64c20a87330f16 0x18e415a80631696) (w 0x2d7489285590abe 0x266422d86c10aba 0x4494387406387ce 0x18c10fc673164a)) (q (w 0x64360800507ce 0x1d6c137400588b6 0x105c03484470c5e 0x116c4f180851d8a) (w 0x116c360855d049a 0x6400280df01d2 0x24ea031c5fb0bfa 0x4942238559225a))) (q (q (w 0x17ec0318673060a 0x116c00c86c10bfa 0x41c2002c00501be 0x157c602878b082a) (w 0x157418987650eda 0xf9c10f845b0d82 0x6436080051332 0x16044883908b6)) (q (w 0x157c3c9841320e1 0x2cd42ae8db321ae 0x1441c816908b6 0x16c1f84005907e) (w 0x449c0864019877a 0x642fa8ef1156a 0x1c3c683401988b6 0x3bc400c83e716ba))))) (q (q (q (q (w 0x20e422d85f5156a 0x266420b90d68033 0x20e40b485f5166a 0x224002883f0032) (w 0x23e2002c80d106a 0x58c22d832f0086 0x66002883d16ee 0x337202dc0732209)) (q (w 0x44b402d8125202a 0x2cf400980190ce6 0x20ac002805d00da 0x15642af8e168033) (w 0x2f444f18ec501d2 0x2a5c26c405b80da 0x27bc1d8849b0fbe 0xd441840638cd2))) (q (q (w 0x59c3f98063006b 0x20cc03c83e100b6 0x1441e8079035e 0x20a44dd40198032) (w 0x44b421a85591276 0x6433990210152 0x1b459e845b13de 0x20fc416800500ba)) (q (w 0x6600280fd1072 0x2664778841503f9 0x1b422d8b3d0bea 0x16e41f89ef076a) (w 0x261c38782e102bd 0x27bc67e82091a0e 0x20fc22d9021044a 0x20e4002801900b6)))) (q (q (q (w 0x8d40f24005906a 0x1d4c15787870dfa 0x1ed200cc23b0d2e 0x23ea02dc2571dae) (w 0x1cac0b9807f0612 0x29ac0748a310e96 0x1b4339805b225a 0x38fc2188bca80c7)) (q (w 0x37c00c8509023e 0x1b47fd8bd101d2 0x1440640698ce6 0x24011841c800b) (w 0x226002883d00f2 0x4ac06f81391065 0x8c044902d13c6 0x29a054c079000a))) (q (q (w 0x116c14988f91b12 0x20ac2b7823b02d2 0x22400286ad0152 0x2a60118832814f) (w 0xcac547410d80f2 0xa9423484270b5a 0x72c1ae83d10ca6 0x33d441b882d0fe6)) (q (w 0x224002810d03b2 0x278a053c839014e 0x91a086cbd1158e 0x4e61499105044e) (w 0x57e5188ac70475 0x40848a480130271 0x31c435401388b6 0x31c41940138026))))))))) (q (q (q (q (q (q (q (q (w 0x5a40af80130586 0x2cf41c88089021a 0x140c00484a70d5a 0x1b433580050046) (w 0x20e403c80a707c2 0x156c39880848027 0x20cc4f1845b0772 0x140118009094e)) (q (w 0x21f2042c0790026 0x5a484488b11926 0x140118009010a 0xc463408580f2) (w 0x8c0048085115a 0x9fa042c079000a 0x20e41dc85572036 0x1401180851066))) (q (q (w 0x1641a80790026 0x37c009d00702e5 0xa4c6e2861713fe 0xecc2278bca810b) (w 0x16002880c8113 0x132c82a82ed1385 0x408414987cf1e6a 0x5c4dd40a788b6)) (q (w 0x199466d401787e2 0x43606e8dba818f 0x36e209ccc5f10f9 0x7bc419806d1a8e) (w 0x6be41e80050456 0x19cc892844b1e55 0x136c086812a8397 0x254c124410d8936)))) (q (q (q (w 0x19cc1108aff1462 0xec02b8eca83b3 0x27cc1648e1516ca 0x8840ec80e501be) (w 0x15ac41f82930ce6 0x2a1c1d8859680af 0x15ac3a9872f02e6 0x92c565879083b3)) (q (w 0x72c0ec815f0722 0x31c0b1867314d6 0x136c2b5810d00ae 0x16244b94057907e) (w 0x1ba441f899b0a42 0x19ac02b83690612 0x43426d868b00f2 0x1d5421a8d5c80af))) (q (q (w 0x16cc4cd87870b9e 0x1f2462489e7179a 0x31e3398a6b0612 0x12c02bc0571065) (w 0x230a086c1af000a 0x29bc167415f8b7a 0x5bc8928215086a 0x19cc535845f150e)) (q (w 0x342a0e5c0e91462 0x1cac1258b951e5e 0x3a47ed81cb02e6 0x15c418867314d6) (w 0x6bc002856b021a 0xcfc79784d483b3 0xc6466985b306de 0x19cc53581d90612))))) (q (q (q (q (w 0x43400281af00ae 0x151c4a6405782be 0x374074883109b6 0x292c00c410d97a2) (w 0x446409680dd01be 0x29ac24d84a700da 0x136c036867300b6 0x20fc0d78057000a)) (q (w 0x18e0e5806282bf 0x72e002856b1062 0x14c40f282ad05d1 0x1bdc3d9907d0076) (w 0x1d3c3a987830f3a 0x29ac00c80df00da 0x76606f806d225a 0x1ddc397903702e5))) (q (q (w 0x72c85541ef8ea6 0x6bc002810d02be 0x15e419805700da 0x4ac06e8db91079) (w 0x113c22a90f0821b 0x12a0afcab512fa 0x3afc15b404b821a 0x415c404410da0c2)) (q (w 0x117c08680dd1b72 0x17d4778815d0896 0x12c41941af89b6 0x2aa4452404b800a) (w 0xa5438786b48397 0x11405882b30c72 0x19e40cb41fd8bea 0x17d41a18f471e06)))) (q (q (q (w 0x169442585a6832f 0xacc1b688ea842b 0x65c10a863d0c6a 0x65e76387530f7a) (w 0x15ac0af85f503fa 0x3a40ac883c83fb 0x4320fec1fd01ba 0x7f40ae81af05ca)) (q (w 0x17d40cb41af8bea 0x7f61de907c832f 0x37c094821f8dfa 0x1e1c0cb80e901ca) (w 0x65e2fa8ec70ea6 0x15c00281af1065 0xa5410a404b8096 0x6be05882b30c7a))) (q (q (w 0x43209cc1391161 0x9c43b410d82ba 0x12c41f40278146 0x10c441383f08097) (w 0x19cc77e890d023e 0x47e06f80e90bea 0x1c3c55a8c35109d 0x11408f8b3b060a)) (q (w 0x341c09580e9018e 0x64a063c67314d6 0xad439587352232 0x3c6422f863d02e6) (w 0x341c022870f156a 0x28c4063867314d6 0x29ac52681968327 0x4a0cbc0c70ce6)))))) (q (q (q (q (q (w 0x2ad4427845f077a 0x47c59d83050e1e 0x1140c980e501be 0x19cc53580c7032e) (w 0x12c2b5883f1a0e 0x16aa009c057000a 0x1f2a022c3bd036e 0x17d4086404b8162)) (q (w 0x4e46dc81ca818f 0x3b1c79e8e9c821b 0x20f437e810d04d2 0x37407480e501be) (w 0x1142b5815f1b8a 0x15c002883f0bea 0x142400c40458026 0x371407280df023e))) (q (q (w 0x16c77e806900c6 0x1b433985f514d6 0x15ac0098045107e 0x1e40548057000a) (w 0x1d0c5f086f68027 0x1e405e883e808b 0x11202bc01307c2 0x1e403887832202)) (q (w 0x18e03680df01ca 0x26ec3cd87e507dd 0x1e4038912d00d3 0x11542eb80cc8153) (w 0x1c405480690cee 0x2a603c808900da 0x4c02b90890011 0xf3415940bd80f2)))) (q (q (q (w 0xabc59d80a8819b 0x47e06f80e51d3a 0x2160368085025d 0x18c1778775069d) (w 0x6418282950a1e 0x2a41fe867503b2 0x394044806d00e2 0x21412b826301be)) (q (w 0x371408f826904d6 0x142b5822b00f2 0x2f400980570d5a 0x17dc6b18e3e8033) (w 0x2a0480d8b3b1452 0x1e41dc807115de 0x358c182807480af 0x18fc24a85f70bf2))) (q (q (w 0x2bbc540901b00ae 0x15ac03c83b900e2 0x6405e8013000a 0x105c7f940059072) (w 0x266c3368ea71e02 0x2c92009c3090632 0x42fc553893b109e 0xee42b185611232)) (q (w 0x297c03440199462 0x246400c879b01ca 0x37241dc85630ac2 0x55405188228033) (w 0x16002880c80af 0xb2424881091abd 0x1e7403b864111d2 0x285c4988a31024a))))) (q (q (q (q (w 0x2754149867314d6 0x1f2a031cfcd1fb6 0x19cc53588fb0212 0x1ea2034ca311fb6) (w 0x7cc4988a310f9e 0x2baa03ac9d50ac6 0x175c1d284970ac2 0x19cc1498ea71386)) (q (w 0x1dc157868c80ef 0x1e203ac56300ea 0x21641980778056 0x22aa054c02b1065) (w 0x22c205ec8c30046 0x1208fc8cf0046 0x24c0f341258ef6 0x20d2049c673172a))) (q (q (w 0x8c43e41558412 0x8c45d415f9112 0x171400241939152 0x1ef43008090832f) (w 0x2463878753164a 0x22e20dbc787043d 0x42f406641d99da2 0x6f43ec421f861a)) (q (w 0x2a0431d84950872 0x6f66e483b915de 0x70a110cdc5032d 0x1e6432041c392aa) (w 0x1d6413981e70b42 0x3a41de83af000e 0x7fc0e1867b052a 0x1e03680e501be)))) (q (q (q (w 0x1bcc3af827304b9 0x1c83e877f0f12 0x3940748b7702ce 0x1e03681ff01be) (w 0x3a403681b70ea5 0x20d20dbc0df01ca 0x3a406e883d021a 0x7f2003c61f000e)) (q (w 0x1f343e986f30f0e 0x6dc003823b2272 0x37c07280e90c3e 0xd2a003c06d03fe) (w 0x1dcc31c907d0b46 0x36941d782b10f12 0x3a746e081e5040e 0x3a400381f50316))) (q (q (w 0x1b40ff8cfd01ca 0x159438f8144800f 0x3f5417786010a2a 0xa5419f867b1d8e) (w 0x97c74e410d8602 0x1c08681b70316 0x2a406f806d03fe 0x494002822100f2)) (q (w 0x39f40e54007832e 0x7640b1816510a6 0x100400c87a30972 0x1c430f85610aba) (w 0x10c42ce840d0896 0x6f403c83b91796 0x187c0928197000e 0x82c4984005800a))))))) (q (q (q (q (q (q (w 0x144064007942e 0xc1c48e8d12800b 0x4741538f8a8033 0x1cc4808410d8cd2) (w 0x1c41dc8aef1452 0x3f4c1f5411d80f2 0x732092c4530a5a 0x62e184807900e2)) (q (w 0xee4149901b0f81 0x1ac0ff893a832f 0x157448c885901d6 0x1e403885610ac6) (w 0x3b747d141b78772 0x1e40388a031ca2 0x6f63aa87890772 0x28143e9843101b1))) (q (q (w 0x3b7c39885092272 0xee403c80710476 0x1574035885881b3 0x158c48c81b70cda) (w 0xee403c80710ac2 0x1a5c30387a4836f 0x1d541fd87310fc2 0x6dc1dc80d9037a)) (q (w 0x350c18a862e81b3 0x4e609c88a8836f 0xaca0dec1cb1139 0x1e5c31c876d0626) (w 0x7dc2af87b50ab2 0x8c01388ba8387 0x1f0a013c11f0272 0x1dec41c411f800a)))) (q (q (q (w 0x22b401188c8839b 0x7d6121883083b3 0x20da0fbc005105d 0x157c68841fd8b7e) (w 0x7da103c5230626 0x219a0fbc8370b76 0x104c103420b961e 0x284c51782b7052a)) (q (w 0x4b2103c0e9056a 0x2c204fc9f3013e 0x17d47eb820f02ba 0x20ba0aec2930466) (w 0xeaa107c005135e 0x7dc002882f02ba 0x6ba0aec0790152 0xf120d7c5f5018e))) (q (q (w 0x70c531884f1206 0x6bc55a845908a2 0x7dc00282e5018e 0x57410780050f86) (w 0x26ac41980790152 0x83c419415d80f2 0x20c40e1c0790006 0x78418d82b28443)) (q (w 0x2a446d681310c7a 0x89e0c780e90bea 0x95c55a84590635 0x1a8a11ac5f50162) (w 0x63c11382350ade 0x81e07480c7040e 0x7dc0ae84c70442 0x88600287c3000a))))) (q (q (q (q (w 0x81e2ae82071135 0x1e426382210151 0x2f0410387c28443 0x5740e1800b0442) (w 0x5760fb800500f2 0x5760ae820f03e9 0x222a0e1c41d00f1 0x10a20fac88d1ed6)) (q (w 0x2f020aec15d0386 0x2a9444741c38016 0x20e2045c08b10f2 0x2c42fa82078b8a) (w 0xa4c46f80070466 0x1e04581bd01d2 0x18d421784111a15 0x12044be8ab50ece))) (q (q (w 0x1c26387c3035e 0x1e04581bd01d2 0x4e403880030395 0x1e40038139a18a) (w 0x1e1c1758b2a800f 0x25f20d7c7530e1e 0x12a107c1b11e1a 0x17d4000806103fe)) (q (w 0x6bc755404b818e 0x17d410741af8162 0x2c446e81ae841f 0x17d4063804b041e) (w 0x6f467e80e90f86 0x4e426380070116 0x339c5aa400780f2 0x57a025c6030362)))) (q (q (q (w 0x4e42638007004e 0x18d4843400780f2 0x9e1a18f471656 0xf12045cd1d000d) (w 0x18f410a8d610c02 0x1d4c3c980010f76 0x2c6426874b0e82 0xde48180370b51)) (q (w 0x300c31e82970dfa 0x1d4c37d87330162 0x387c09640b1909a 0x18f414b8191006e) (w 0xc1c0b282b3056e 0x22c01bc0b11f8a 0x223a045c007098e 0x22c06e8159122a))) (q (q (w 0x22e00281f702ba 0x30dc2b2878f0f71 0x18d433c85a5086a 0x2c630183450d6a) (w 0x1ef425984910ac9 0x9c3a9801d0c02 0xd0c00c8a0b03f6 0x6686480e90162)) (q (w 0x2c404580e9006e 0x140ae8007098e 0x172c446408b83ee 0xda063c07902a2) (w 0x1c407480190162 0x1c03c808b018e 0x6600281f702ba 0x19a45f8890101a5)))))) (q (q (q (q (q (w 0x227443684dd0936 0x222a01bc59b111e 0x150c418408b8416 0x1c6f280370116) (w 0x18b420881b6806f 0x22e13485f5160e 0x1b6c5a78fcb14f5 0x1e9c417808b1072)) (q (w 0x43247cd88350ea6 0x12c01b80e91baa 0x5c44464007800e 0x1e4003851e806f) (w 0x57400c80072136 0x1e002807903ee 0x226445d8543114d 0x35bc2bf40198046))) (q (q (w 0x13bc45990230d92 0x431401b800303a2 0x6603c80190386 0x6403c8f6b0151) (w 0x20f4002815d000e 0x660fe882e800f 0x156428e87ff13b1 0x28c43924037964a)) (q (w 0x223401188988097 0x2c600588a68117 0x32d2063cd931065 0x38bc15940d38a5a) (w 0x28c42b980d51bf6 0x3bfc5de40d58bf2 0x3941e18a811b4a 0x20da09cc55701be)))) (q (q (q (w 0x8f441741518b76 0x16f444841599072 0x21e4421886682bb 0x20b4421882a82cb) (w 0x5960b2888e82e3 0x77a0c8c493019d 0x369486f41af82fe 0x6de2e5882e8363)) (q (w 0x6da0dec5c3116d 0x150c41941b7800a 0x77e005883e83a3 0x74600281d1105d) (w 0x16cc1c28e4514dd 0x448c297821f109a 0x20c40fbc30901d2 0x342c12b8f2e83f7))) (q (q (w 0x19cc2fa80911dfa 0x5c40a88a31043e 0x20c407481fb0ad6 0x353c00381b703a2) (w 0x6dc0e8883101d2 0x32c42fd85648123 0x1c3c3a98b250f7a 0x3cbc77e8d0a82e3)) (q (w 0x5940b882570bfa 0x3554518821f0ce6 0x24444580e903ee 0x6dc002856b03a2) (w 0x15c40954091800e 0x87c01b870f224a 0x20d4074c6731462 0xda0b2c1550f56))))) (q (q (q (q (w 0x175446a41718e1e 0x3ae476f85210312 0x3bf474441d18476 0x5c404985fd00b2) (w 0x29ac45483a303a2 0x37c3d58d930ce6 0x5540b280dd01ca 0x27c03989388127)) (q (w 0x24e049815595fe 0x3a20b2cc3b1061 0x20d4104816505ca 0x1c00281b70126) (w 0x1c0db81550122 0x3e2048c005105e 0x18402240938612 0x341c3cf8e730dfa))) (q (q (w 0x12c3a987550e9e 0x29ac79480931462 0x3bf472f40458ce6 0x17f4892856300ce) (w 0x19cc2b0804500b6 0x95c7a287b4808b 0x266c4ec8917055e 0x10242908561085a)) (q (w 0xe8c6df8c9f03a2 0x1eac02280dd125e 0x12e0aa856b0ce6 0x4a033c1d300f1) (w 0xc243fa8b490252 0x12e02580668027 0x5ca022c09f0089 0x3a9c5e982af037e)))) (q (q (q (w 0x1d3c48b87290dee 0x158c3398a6b0df6 0x4e00980df01ca 0x16c2fe80590361) (w 0x20ba009c5610026 0x1c0db80910096 0x15740de404b800a 0xe8c0e8801280b3)) (q (w 0x1c444e85630ce6 0x164022807901ba 0x244025882f0aba 0x4e0db8007000a) (w 0x29aa022c0790152 0x332025cc850c72 0x414a02cc2b71d6a 0x37402c830906f6))) (q (q (w 0x151c52e8c9f0ca2 0x2c41d18dbf1ade 0x1e4009804500e2 0x3cd46ae4059800e) (w 0x29d431f82970dfe 0x3ca40668a570566 0x20ba033c2690612 0x2fa02cc00500b2)) (q (w 0x7ba048c0790016 0x4a40e881e70462 0x27a41d1806701ba 0x447308b491db6) (w 0x244025830904d2 0x6dc08f80450026 0x15bc3834011800e 0x15bc311869a80cf)))))))) (q (q (q (q (q (q (w 0x12c12b81210272 0x35409040938976 0x27e25d804b14ae 0x20da058c95503cd) (w 0x24c058409f813e 0x12ec033818f0096 0x37c09481d1106e 0x16ec1d1809f01ba)) (q (w 0x24408f88350976 0x6dc022801300b2 0x155c48b4067800e 0x3bcc3aa80d30d26) (w 0x156c02586390c7a 0x10045a28f3e8123 0x51c24b80ce8127 0x155c04987270dfe))) (q (q (w 0x27fc15a812d03c2 0x5aa048c55b0122 0x25546a8803b0ab6 0x4a40f481e504ae) (w 0x24e07280df055e 0x24c794809102a1 0x12c0a483050976 0x47c008883500ce)) (q (w 0x6dc022801300b2 0x2034002882f000e 0x45408c81a0800b 0x20b2003c005027a) (w 0x46415800501ee 0x12009c1030009 0x126c83b40459366 0x66c43b405989c2)))) (q (q (q (w 0x1e0bb800680cf 0x1409381971e25 0x20bc8278a19094e 0xc41e822b105a) (w 0x37244ac409180f2 0x24e78b8005024e 0x65c04983690291 0x20f441784a70456)) (q (w 0x20cc04880790006 0x112048c0050352 0x24e002898b0226 0x8ac184811d105d) (w 0x5e4049409f905a 0x14279882b0127 0x20f4048809f106a 0x140d480790006))) (q (q (w 0x2c6048882a813f 0x27c41f87010009 0x17cc6a08426817f 0xee45778a810c76) (w 0x33e23d8240819b 0x8ac1ae80cd105d 0x58c17f806681ab 0x286c00b902d024a)) (q (w 0xee42ab845b0ab6 0x35446188991192 0x129c2de866b017e 0x3dc41a80030122) (w 0x1e4002809f0162 0x6a403c8003107a 0x157400bc833000a 0x219410e887880cf))))) (q (q (q (q (w 0x5c033822b0316 0x19e03c8003107a 0x20d4008821d105d 0xda400b855d0456) (w 0x4600281a900ce 0x20d400284f30125 0x20cc00880170aba 0x46419807903a6)) (q (w 0x20b200bc0790056 0x5e00b806793a2 0x24626389d10151 0x131c03c80670151) (w 0x14275800680cf 0x1c00240938022 0xc427080078022 0x1400880790126))) (q (q (w 0x303441a4093802e 0x20d204fc005107a 0x1400380b189ce 0x1e00b80930022) (w 0x5e0088005027e 0x24ac09b810319a9 0x1e401884e1008a 0x4400280070236)) (q (w 0x19a463c807a8063 0x4400280070236 0x1144b58e78808b 0xc40088005000e) (w 0x5c01880b1002e 0xd2003c011000a 0x12008c4e109d6 0x18aa00bc06714d2)))) (q (q (q (w 0x31ac0024031815e 0x3443d5404580ce 0x4ec01880070fe6 0x46c02284a311b2) (w 0x1342018c067000a 0x1407980ff128e 0x19c002811b0062 0x1e400b8035105a)) (q (w 0x94c1be4017906a 0x5c03b4031800e 0x5c0088004802f 0x3cbc111401180f2) (w 0x425c19f836f14de 0x3d2c753899b082e 0x20d200bc0310ce6 0x24403c40118022))) (q (q (w 0x19e0f68004808b 0x139c68680ab0811 0x23a03dc00502f2 0x153400f807b1c76) (w 0x139c68281c4803f 0x19a4002811b02f2 0x20f203dc011008a 0x1c17f801f0612)) (q (w 0x46c09d86691a6a 0x7e002817909ce 0x20c441e80690295 0xc437d87cd105e) (w 0x1a6003884d1f36 0x1a8c1c98ba51a15 0x1a2c4178831167e 0x3e6c0fc87b100d2)))))) (w 0xc4263856b109a 0x31800e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,139102516093015),(2,1245237),(3,434216),(4,140203840405625),(5,17114497145),(6,1121514516997365801),(8,123159732289589),(9,14295408693),(11,21104029971996478525304917291558076449),(12,6845693992),(15,557138004820747279606598836277),(16,824226905892225049),(17,17114521721),(19,2576138397605417946854069002158124),(20,12953264180),(21,14429438073),(22,38084963779533401053650969),(23,68010194880095855645499537),(24,4564074539118966268104059073765396),(25,14942245545807989440537),(26,7933054824775393484853),(27,38388006967742992052863020),(28,7969961830870668206214),(30,127008023158937),(33,58337607492823339422580799),(34,118209714331701),(35,100609676443681),(36,123155503390753),(37,563012079385419817),(38,12953108532),(39,3394583755666279964677),(40,6751837129488111837209),(42,37783064370525570110726185),(43,1013416029232005144),(44,1040449725718012054),(45,4686022496002326732808),(46,4685981954811332255785),(49,21104030014091275564322331203066994708),(51,123709488275509),(55,255041945181172799619350069264),(56,8120885333),(57,69822948237365),(58,172884213875435730027797356458354627911704),(59,14429438005),(60,983093),(61,968384433688682549),(62,633893306877504030442919567393),(63,4169319985165457760281),(64,80274080735272),(65,74356907868128915645153412),(66,8456421429),(67,563012082338471968),(68,4169356017261548478489),(69,900789202827526216),(70,7268584668078407254089),(71,7379346223155702169641),(74,118209782145048),(75,869289846107152517),(76,983152),(77,15101239320),(79,968380031079022645),(80,376363091087398656754497953817),(81,139103321989175),(82,9372053975568166846516),(83,1405117107468202776768929826658930691806666776),(84,8456708182),(86,1148524020133732499),(89,74355948493304302285168775),(91,29017540436006924517302316),(92,1819489987813892140),(93,33854018585804027250221100),(94,1035897191648772182),(96,9408708772935536656529),(98,20937876514611511250264157367522656297),(99,117111478452310),(101,7379134514384555155476),(102,9408695262133298585673),(103,39881383660721604309077834667136188549),(105,1837537373954220110),(107,2535509191007744328640678286475268),(108,20771459319056864424069302102176137257),(109,15503646772),(117,37783064338996525166714933),(118,562985691509088288),(119,309519165554809381203818651673),(120,3099287203109908037636),(122,9076662876009137332276),(125,123709555384467),(126,436889300391763993),(128,1121514514984083508),(130,2535581006038756214205941887082521),(131,1148554809278431447),(132,508950193501446151),(133,1393950399487636765947656400258181032044732441),(134,968380035039068307),(135,123154966519841),(136,117107988668468),(142,37782732329133343387385909),(145,4648867767190615851046),(146,4612122909927340032060),(154,2555893129225628389310410262913049),(166,9298167925025503092800),(167,77380660758732454326886441),(169,6752071343057886617641),(171,26391030734853),(172,7516782632),(173,1153045214430691344),(174,109958008471592),(175,864760405808562240),(176,55312968442330208312623145),(183,382849953690755077),(190,97926127704614449493213188),(193,123705863905296),(195,9298239993615932465245),(200,382833457862180883),(201,1008875593884500054),(204,9372081013107238641757),(206,11073388584),(207,1035875747950420009),(209,11611185204),(210,1085491219684401305),(211,11074052148),(212,14295834777),(215,1148541614333436097),(220,19345100784849024109084679),(224,4021678473083544305710),(225,117661972283513),(227,96218475716648),(228,968374534258720808),(229,1013426472713093184),(230,917606),(231,4685981958111477964848),(233,14228070487),(234,74356907868097579362451601),(235,1035923583015108649),(236,1080933187922559062),(239,14228111481),(245,240186664635974776323169468460),(248,792724804889280552),(249,562980193548214313),(250,117661972889672),(252,220455974060076),(255,572013780679335944),(259,917544),(262,10773132748769539981316),(264,138544975421525),(265,68727664771117),(267,34155954847770358214500372),(268,3579051198604076458009),(269,9445872497404247769121),(270,572013783363952695),(273,309521886191296826383117172780),(274,508963388110790697),(277,835624),(279,16710631448),(283,141303955857532),(285,68725651234869),(287,12952436760),(288,594278926820349147665411408005),(290,74357424376948135702872105),(295,136904633409618),(312,77077913367004664346181656),(314,106114751782952),(317,139104395731121),(335,12282388532),(336,12550823988),(337,12013690932),(340,5111711973284187454607561032073269),(341,2662693),(348,103366039732276),(350,90170222338100),(351,846774597487591476),(352,103365100077108),(360,9335137985368415305780),(371,16643711061),(377,9076766462650870865972),(380,9076662876008936013876),(392,309519165997400627436425879556),(400,139100906020916),(403,12953559092),(425,106115690905654),(426,1035937871296913449),(427,9076667382909312073768),(434,19647369106217581253271556),(448,7895855035226115022873),(449,65289853454961072554352700),(464,10268180532),(485,8338666980381593083924),(502,6612318096553315727870111797805062),(506,1017903684128563285),(512,224306412503116),(514,309519165960628739777614954540),(524,15101239449),(525,463918595274424375),(532,1753300),(547,1787969185918369801),(555,15052948532648913477649),(563,103366374359080),(564,869299194304798760),(612,972895729965523097),(634,1121515618521759816),(651,38388006873149258003284014),(654,38388006967750691788636218),(668,4685968447310448222249),(671,90169886089268),(700,1480759518735630159382039777918980),(707,5608247083309310836769),(714,972894631594598548),(727,38388006963242141405921340),(734,1892392),(738,1974312),(741,1646632),(742,17531453764976302853758994),(745,1117024664419893289),(749,1148557009912258713),(760,1116954834894135313),(782,1139534963693428788),(789,10805780496),(792,14295441480),(804,21103766337807413642596781072987815977),(819,123709488275508),(822,4686035973815725793288),(836,118211794960436),(846,106115691372596),(850,9445872513899807907892),(855,418877101442629640),(864,62127776178221),(875,2039848),(889,213856219611140),(891,218254266122244),(893,213858904293420),(894,222652312633348),(895,224851335888900),(897,3099426816347825291268),(902,508942495712141344),(906,382846105198592005),(907,136903627317395),(919,3318049),(923,3252517),(932,139099228020788),(935,217707194990636),(937,222105241501740),(938,224854020571180),(944,216060075294796),(945,1842018978516606982),(949,27808430148951558582378502),(957,1974374),(961,3252549),(967,3252551),(969,3318087),(971,222657145061452),(972,1801487135586017298),(973,217709342736460),(974,26643054691),(975,27381252195),(976,26374619235),(986,572024230469156911),(993,917576),(1005,81373725884456),(1006,1148518522240204950),(1009,35737819275296),(1012,824242854582960260),(1013,14942277077601376845828),(1018,4686036006804967317569),(1058,140204713124060),(1059,563017027993190445),(1063,56629546967087),(1064,508967235394977837),(1066,139100905013300),(1071,106113677393944),(1105,1013427027100229785),(1128,7969817686545534189713),(1141,572024230469492798),(1145,69826370871351),(1148,4161200181),(1150,95668518723636),(1155,1013430326977044532),(1156,1157562001888608320),(1157,27203967239144241109204998),(1163,37783101318059662709833774),(1171,10805780544),(1172,10268876852),(1179,1153060609002799292),(1181,3320765255823988736044),(1182,136904298913985),(1183,140754200232119),(1184,968391028141760564),(1201,139100503089204),(1202,140200551833772),(1203,1753173),(1204,4132570628148563394604),(1205,10805780576),(1206,1013427024415604872),(1207,33551454891329966674599942),(1212,2576168110887034154394895247589420),(1215,968374536339898420),(1216,100615582834820),(1217,140204713058519),(1218,119861063303365),(1219,4686036006804967260237),(1225,508942496181854240),(1229,69827377725500),(1230,571992890495336480),(1231,571992890495352870),(1232,9187451443337139265588),(1235,609131789255725604258800877700),(1240,990895282383364229),(1242,900803498021822473),(1245,3320792278522472734724),(1249,32989040255012),(1250,100616321007668),(1251,34088551882790),(1252,100615246479400),(1253,13825794191),(1254,10000318516),(1255,77077544414123640489361580),(1258,571987392802971689),(1259,4686036000755103006775),(1260,69827377856604),(1263,1153054008711504032),(1269,508942494772543496),(1270,508960089106333704),(1271,4169401049959085973529),(1273,3691421734),(1274,563017031214440493),(1275,4686036006802416959543),(1280,68727664648261),(1282,4132561614353581309996),(1284,117109934825524),(1286,37936842579973),(1287,633902378027459203914215727257),(1288,9076694401208206639236),(1292,562985691240636436),(1301,37780961243521341529948178),(1311,4132561616001506328620),(1312,1139548159443697837),(1315,9445746393866841956512),(1318,572025879065534511),(1322,463918595274367017),(1328,7969961814378463568007),(1331,33854018585804027250196524),(1332,118211795673241),(1334,567503036843933772),(1335,37782363340203724858834988),(1339,97866468073524),(1343,328789163828887577),(1344,60480052453446),(1346,9445881489757880590388),(1354,972895730301067411),(1355,118209782145156),(1359,3800358077694784905233),(1372,9445818456959042052256),(1376,4990062091780815136696132941717512),(1377,4990044759106894406187790411268144),(1378,972865490711134341),(1387,9445881507352281227316),(1388,563009333223759925),(1389,508960090381033489),(1391,124807187562548),(1393,124805576818740),(1394,9445746396066267922592),(1399,56630687973449),(1401,495452589698654246),(1405,1107986125392363572),(1413,1080943079768596521),(1416,1121520016569147575),(1418,1121500773101920308),(1419,77380144799408472895103136),(1420,8855337958878606925848),(1421,1842040971433844782),(1423,633898146602546530435076145214),(1425,21104030014089462360109902238228889646),(1426,69827377872958),(1431,563017030140862524),(1433,6936714396142232043541),(1434,4169401060404647960601),(1437,8389353532),(1438,508960089106317320),(1444,508942496047636512),(1445,4575283472122610548780),(1446,4161200147),(1451,5570543671),(1453,572019281995743270),(1455,4575067281746565644332),(1456,382828510462550021),(1457,463924642386993193),(1458,14905541237433698803765),(1460,30239925542919),(1462,9298113876332685008950),(1466,1842018979590438937),(1467,40134926139417),(1469,12953329680),(1472,37782916774043436552929324),(1475,4648867771589467684908),(1483,279807697290302658488111005712),(1484,33852284393686771224117264),(1485,2576143337577404545406726624821264),(1494,463909248687333417),(1496,247725470450524196),(1498,68725651284027),(1499,56631426146377),(1510,572025876515348512),(1512,328785314934104084),(1513,22542136057863),(1517,990910129817288756),(1518,69826370846779),(1521,1837521980522930254),(1527,90712930852872),(1531,117110941868084),(1536,1153060609002537147),(1538,222659628245068),(1539,217711825920076),(1547,117110941712436),(1549,562985690569449504),(1551,463901001410486308),(1556,1040450275608043652),(1574,9408960997608574746814),(1577,1121528813467656345),(1579,2147688453),(1581,140204444491929),(1601,972865490711117959),(1614,11946467380),(1620,12282339380),(1624,6107602964),(1629,53330676228116),(1630,9335178538107838930996),(1634,1117010369560707136),(1636,8523368657784918974599),(1644,4094124087),(1647,75263528333258758529654836),(1650,436884902143926289),(1652,549493036112338997),(1654,4686022496006085025847),(1655,1013428677710028948),(1657,136903627808903),(1658,53331213099025),(1662,56628540252201),(1665,123709353959572),(1666,1013428677173125280),(1667,572025879736934462),(1669,3542162218454667067412),(1673,571992890830938160),(1677,69823350890546),(1682,139101174472756),(1690,1108005919353659542),(1694,77380661308242536896782496),(1700,959367336950964276),(1709,4685981958109330333737),(1711,38386715538020300621275180),(1713,4612235519709502054470),(1714,117110270623796),(1725,1013428126947401881),(1736,121502545084448),(1737,118211795820692),(1741,140754602025023),(1744,1974392),(1748,1139548160853287132),(1758,139104395993140),(1760,463893304023654407),(1762,40134926082068),(1763,5839044627),(1765,33539064520742),(1768,3394583758416736583686),(1774,3691298835),(1775,563017029335531597),(1776,16980287540),(1790,37480869867659605177909324),(1791,563017029805154349),(1792,118761685573767),(1793,118761685328007),(1796,3578997148809330630676),(1798,123709689569425),(1800,1121515609998917656),(1810,508967237542551600),(1812,436896997912944708),(1814,9445818439365111021713),(1816,60480052191273),(1821,7969961801733610045575),(1823,3542193746401240399948),(1824,15053106176229332672544),(1825,572025879736991852),(1829,100615582687284),(1833,9076870067985174806567),(1841,463901001410486280),(1844,463918595744276548),(1845,508929300431577105),(1847,314470926228392185669124931588),(1849,549493036447866899),(1855,47833453936695),(1856,968380035038740532),(1857,689133216293068936),(1862,4685936903971114770473),(1863,2535603291679103700820683603165228),(1868,135802303840308),(1869,56629010030633),(1870,328789163828871193),(1871,572013781887410217),(1875,69827377856572),(1876,4686036006804967137335),(1885,14647174208971610841094),(1886,34088820334630),(1889,46730922057736),(1892,1107989974220161063),(1895,29017540436006924584230928),(1897,360328106927792153),(1898,562985691106394148),(1900,212949263467218826628199448582),(1901,508942496182009897),(1902,8389492827),(1908,2576175538829759688598221079699511),(1910,563012080190865453),(1915,47832446869511),(1917,558508482644123696),(1918,563017031214809165),(1920,1819524072808636460),(1921,572019281995808830),(1931,56630687752199),(1942,98531217785703672605704233),(1943,7583948848),(1944,4612194978517299568672),(1945,37936372719621),(1946,5839142991),(1953,16979746868),(1955,572024230267854903),(1957,68725584339004),(1959,15101305038),(1964,69825901027369),(1971,1130507972356915350),(1973,712789),(1974,495452588758982663),(1990,26391030702085),(1995,1892472),(1996,14905541204447678767136),(1999,1892424),(2009,1639378441399410732),(2014,4685909885671885496364),(2015,508966136890007593),(2017,807160482324201356930176049158),(2019,119860794851527),(2020,15101304956),(2022,382836208453361669),(2027,69826370822199),(2029,563012081533165641),(2030,835656),(2036,123709353918617),(2037,571992889958408224),(2039,572019281995685929),(2043,4685756755037546512428),(2044,14905478154053365456928),(2046,141304224686144),(2047,139654150996040),(2049,117108257234996),(2052,132504036884544),(2054,1824004580007124998),(2061,8255103046),(2064,563012081197359145),(2066,553996086185402441),(2069,314474553079804653335378083886),(2070,563003284903239712),(2074,4169428067157797052452),(2075,4612194960923569856553),(2079,3800358072196287201305),(2088,4648863265240792793127),(2091,1013428677710053521),(2094,120411020501140),(2095,135800693096500),(2098,563003285440143392),(2100,7969952822022145548340),(2106,118209782268051),(2109,572010483352526873),(2116,117106310848599),(2118,21103786568223535939442643953273323524),(2119,25389360857959355314749446),(2120,959370085729984564),(2122,571990141984759834),(2123,38388006891177951707627582),(2125,14362288213),(2129,2039920),(2132,8855396532612066312278),(2134,1144030862041358423),(2135,1144031967324389497),(2136,14363033721),(2138,1035945576267456614),(2147,1974344),(2149,14362337377),(2162,274853519207739438184538759212),(2163,279253416419860484),(2165,4611978786491718869033),(2169,14631419981),(2171,37783101241483074338103300),(2179,8486074299786130366519),(2187,972895731307413637),(2192,14295408692),(2194,572024230469304367),(2197,5302198280),(2198,4612235519709502054408),(2200,544997682218082321),(2207,216195324518277127),(2211,139100167544884),(2213,21103766337807413642610294070893183017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfbc7cc84350f2d 0x19b420b84ad002e 0x20f47a58ea71336 0x131c2b5882f1062) (w 0x1c00f803100a6 0x46c09d806700f6 0x114002817909ce 0x36a441c40178022)) (q (w 0xcec0d591311ece 0x1c133837303ce 0x7543f9403180f2 0x5c2a6882f0062) (w 0x14c334807b003e 0x139c022811b0276 0x1dc002801102f2 0x139c7018140802f))) (q (q (w 0x3fc007811902f2 0x4400b800501e6 0x33f40034011905a 0x16ec00bc8371056) (w 0x4427584c8803f 0x1e200fc01f000a 0xe2018c01f006a 0x5a01cc00509c2)) (q (w 0x332401c800500b2 0x1427080170936 0x27c018c0310073 0x69441c40458022) (w 0x1401888350022 0xe601c88308063 0x42467484911abd 0x2d943a786fd0f3a)))) (q (q (q (w 0x18c47c80e3068e 0x166c00f882f1fb6 0x3f3401881f3002e 0x19cc00389d50072) (w 0x1e426380a9008a 0x29a401a40179056 0x5c00f8079000a 0x2740614031906a)) (q (w 0xf4c14089cb0812 0x2a54122810d20ea 0x2984047800f1c1a 0x139c69a8ac50282) (w 0x7c0038031030a 0x5c08d86690022 0x42244194011800a 0x432a00bc01100f2))) (q (q (w 0x10541f9401f8022 0x132c56c84111e5a 0x34c0f581db03ba 0x156c67e89f30e06) (w 0x2e40c787550f26 0x286476a8341067a 0x7cc002812721d6 0x20b4003829316d2)) (q (w 0x129c00b801f010a 0x941c140319056 0x25ac6418143001e 0x270c0c485cd0192) (w 0xc240098341067a 0x20d4279800721d6 0xc400b882d000a 0x4441940139056))))) (q (q (q (q (w 0x9631880048023 0x156c11d852d01d5 0x7cc47c8557170e 0x1002018c55d000e) (w 0x5b4816855b0aae 0x8b439481e700d6 0x271c0c786ff0de6 0xc40d68bb11bba)) (q (w 0xa4c5b48005024e 0xda40088025000e 0xc405386308063 0x142ae8127000e) (w 0xc625383690022 0x44ac1f984571731 0x125450680651f1a 0x39cc3208a2b01ae))) (q (q (w 0x1cc3a787550f3a 0x87433989d50526 0x14093800703e6 0x441b484a7004a) (w 0x18c410e8074806b 0x1400384a7024e 0x283a01ac011006a 0x614372883f1572)) (q (w 0x20d441c800509e6 0x5c00980350062 0x17c42a3815a8073 0x13cc03c80070cd6) (w 0x18c441f86d5000a 0x20d401c8035000a 0x20ac00b80130062 0x4c0e980108027)))) (q (q (q (w 0x604468401380f2 0xd682e89848063 0x472017c547005d 0x940e680110612) (w 0x2ed201cc835002e 0x9422d80c50ade 0x12c00982c30aba 0x4441a80391692)) (q (w 0xe600b8309000e 0x1fec06c85b71005 0xdcc13382531616 0x10410182dd0676) (w 0x191c32a896d0552 0x12fc4c0800f005e 0x3ec82e83ad130a 0x40c0bc8fe90a8e))) (q (q (w 0xc00383690026 0x5c18480790022 0x140d4803909e6 0x2c5c57284088007) (w 0x25b2020c6d11572 0x3c32386550166 0xeb407d84bf1302 0x147f4810309e6)) (q (w 0xcec01c80130a8e 0x1c00b8003206e 0x5e36989de8007 0xfc42db83b904e1) (w 0x14093845d00d6 0xe600880070026 0x20fc01c80170ff1 0x20e400289270026)))))) (q (q (q (q (q (w 0x20d40018025003e 0x20fc00b882c803f 0x157441c800502ea 0xc0088013003e) (w 0x17c43f94017906a 0x1e4003866b004a 0x9e425b89ce803f 0x25c06782410b1e)) (q (w 0x4cc066800f106e 0xd4c05680c1022e 0x157441f882d0062 0x5c30f801f004a) (w 0xc00982c30352 0x140818011106a 0xd42378580802f 0x3fa4081817909e6))) (q (q (w 0x7e00b80050a8e 0xbc44191310ff1 0x228c0128035003e 0x4c00381031fd2) (w 0x1400b84f300f2 0x4403888310006 0x417c041400380f2 0x1384801819d0fb6)) (q (w 0x1600189410936 0x2682003c11b0149 0x23ca008c00309f2 0x423473740138bea) (w 0xb342fd8cd90076 0x344c2b08e7f169a 0x9a40ab834311e6 0xc6f0883c802f)))) (q (q (q (w 0x96051882c803f 0x269a017c0030d11 0x44488b4031801a 0x1b40da89ea8073) (w 0xc1908c008077 0x20cc002880c808b 0x26c41a404b8aba 0xc11f404b8096)) (q (w 0x38ec848800e80b3 0x266c67282ff0c56 0x126c27090692006 0x250480185950006) (w 0xc00f849b09c2 0x20b402588330686 0x19e33388b480c7 0x20cc01e80031d3e))) (q (q (w 0xf641680630096 0x78c1488189057d 0x2ec53381ad133e 0x16bc42382ff0606) (w 0xd0c3398b251d3e 0x10b430f80638006 0x400c67789070812 0x1a6001801f09e6)) (q (w 0x1f418189170c5d 0x17f413483771a26 0x1ba459280630ac2 0x10b4356868b00d2) (w 0x400c67789070812 0x7c2ae883509e6 0xf441680030686 0xf602c880d0096))))) (q (q (q (q (w 0x4941f8805f1375 0xee42ad8e6900de 0x81c2ab883708b6 0xbfc41984a70c62) (w 0x16f40028419106a 0x400c0ce82c1003e 0xd9475e40058006 0x89473180150622)) (q (w 0xc13481b5206a 0x1d8458d8124802b 0xd0430387d70fc2 0x2bcc2ad8557175a) (w 0x2a43bd81b50772 0x1a4a025c61f003e 0x1d8429681250382 0x213c31a86070fae))) (q (q (w 0x156c2ab8bad16c6 0xc0da83b915e6 0xa430f804b2012 0x12e001801f0152) (w 0x1e5c03280b921cd 0x26ea02cce29167a 0x175c02c8f330ab6 0x116c2ab90211f7e)) (q (w 0x12c253883904d2 0xf400280a90c62 0xc1d0404b803e 0x20fa025c04b00b3) (w 0x13cc54f81830082 0x33bc204877b08de 0xc483900309e6 0x1b440a788808083)))) (q (q (q (w 0xa402088890b6e 0x383482b40418006 0x13cc41c85f10fe6 0x20d43188041120e) (w 0xf400280a90096 0x16406883b0006 0xf600186d515ad 0x223c721855f2055)) (q (w 0x17d41a383490b96 0x56400c801f1a0e 0x305c44040198152 0xd1c67a8b968083) (w 0x449468385f50686 0x102025c67308b6 0x41ec2de80418006 0xc00f819d0096))) (q (q (w 0x141038019106a 0x14940468bda8097 0x5a459a902d0a42 0xc60b405f8006) (w 0x29b4216803480c7 0x14842928503098a 0x5a459a805f205a 0x64c890806302be)) (q (w 0x641f082070096 0x7c002819d024e 0x2c6c7fc40198006 0x125c79a8e410f2e) (w 0x4bc62b8ef701e2 0x5a465d870d010e 0x20b201ac0030aae 0x674253803500c6))))))) (q (q (q (q (q (q (w 0x81c0028019003e 0x223200cc8350006 0x199c41940358cce 0x448415f404b8006) (w 0xc01c405f8522 0xa641dd896e8073 0x346c73f8847059a 0x19cc10e83431e8e)) (q (w 0x1e6402f864080d3 0xc0c58d81f90f3e 0x341c5a687b505fe 0x19cc1a189f713ea) (w 0xc00f819d094e 0x18c43e405f8152 0x67402f80030cce 0x4c0ae405f8006))) (q (q (w 0xb4115406980d2 0x7c2e58069105e 0x21e2016c56b00be 0x38fc109406380c6) (w 0x358c24a85f7016e 0x106c5778a812036 0x16f425380410772 0x172c02f802d00c6)) (q (w 0x7c00c856b040e 0x20ec001819d000a 0x2f3421a8ed88033 0x22c4488e8d1fd6) (w 0xb65e98c1b16ee 0x19cc7f58bcd12f1 0x170c2db802c8083 0x166c016405f803e)))) (q (q (q (w 0xc2c89080411b26 0x764456834306ea 0xb6001801f00be 0xa6434b8a3f0d29) (w 0xdbc1b882c70c72 0x40fc731820504a6 0x22aa020c06d036a 0x5a4417804100ce)) (q (w 0x6b453f40418006 0x211c181837114ce 0xd0c4eb8f472256 0x20bc03680a90ce6) (w 0x7c2e180410b36 0x22b433388b68083 0xc01681690082 0x9a44ce80a8805b))) (q (q (w 0x441c0544041805a 0xd4447405f803e 0x448429f40358006 0x12c00181931a26) (w 0x16ec01a8e9d0312 0x9a4020816900be 0xb60028019005a 0x37746e38f351f85)) (q (w 0x1063c786f7092e 0x2f4c60d806d0e9e 0x4bc3f180ed18ae 0x5c09a404b803e) (w 0x7c8638839002f 0x67a02fc04b02d2 0x5c41c805f0b6e 0x7c016804b02d2))))) (q (q (q (q (w 0x281200bc019000a 0x8145cd402d8822 0x6d481f8e6303fe 0x59c41b804b80da) (w 0xe7202fc7c316ee 0x74500820d0556 0x398c02580b51da6 0x19cc03681b5207e)) (q (w 0x199c455401d8006 0x2ddc02f8835003a 0xc253801f0f86 0x7641c85b70152) (w 0xc8908d93105d 0x187c2e9404b9066 0x5c00e804b07c2 0x301a02fc0050032))) (q (q (w 0x266c28b81b91d76 0x27bc810856f0006 0x16c8958b7708b6 0xbc0368673225a) (w 0x20cc2cd801f003a 0x6400b804b00be 0x1aba00ec0a9000a 0x3b4a017ce3f1402)) (q (w 0x84c50284111402 0x1574017867313b2 0x129c3e1806d2256 0xbe00f85610ce6) (w 0x3b3a025cf591fb9 0x17c4097912d0aba 0xbc2b1804b00da 0x5c00c86730ac2)))) (q (q (q (w 0xbe00f8005003a 0x224474d8d9b1c61 0x3ffc43c85b70da6 0x732025c8390b86) (w 0x5c017804b14aa 0x48a025c01d0032 0x38c42fc810504c6 0x7400c8fdd036a)) (q (w 0xbc025801f000a 0xc847405f802e 0x5cc020872c80c7 0x18c095812d00c2) (w 0x6d478b8ddd1cd6 0x22040d788b48083 0x1047cf88911186 0x7400b805f094e))) (q (q (w 0x64025802f000a 0x14842eb8b808083 0x6c26282571376 0x140c810810b0722) (w 0x15ac2ab845b167a 0xf842638127094e 0x3740448a5500da 0x10441a80031b8a)) (q (w 0x6400b801d0096 0x1fca002c01f000a 0x14416883f007a 0x12c02085f1005e) (w 0x1641d8019002e 0xc3349003000d 0x20cc011882b101a 0x144154007800a)))))) (q (q (q (q (q (w 0xc8908d02802f 0x1f7407a87e88033 0x68c2ae883f0cc6 0xa7c0148d491c96) (w 0x5c41a880d0006 0x2722003c09b000e 0x224a00dc0032242 0x21c7de401da152)) (q (w 0x21f42c38d0702a6 0x646c988a91156 0x44845fb80db003e 0x3bf460240238006) (w 0x341c2fa81531e02 0x8c448803510f2 0x2fdc06d801f0ce6 0x31c04540238006))) (q (q (w 0x49c863801d0046 0x7600191210036 0x20b4011c00300a1 0xc00e801b17ee) (w 0x760038005002e 0x7c86380ef1071 0x1c00b801b003a 0x28fc753402f8006)) (q (w 0x1fd441c40359336 0x6445b403d906e 0x41440f140199126 0xbfc18182bf0312) (w 0x641348b4902c2 0x306c01790c7007a 0x6c14f80db008e 0x7c00e8005002e)))) (q (q (q (w 0x2fdc41680032242 0x20b2002c003002e 0x14011800317ee 0x20ec00380170036) (w 0x1c5c679800e800b 0x1e0028039101a 0x20ca00bc5c10009 0x142538e11000e)) (q (w 0x20bc01d8838800f 0x224407e88b48033 0x219c050886c803b 0x16e4093801d0032) (w 0xc33340198006 0x171c36b80170032 0x1e0038833000a 0x44844168595182d))) (q (q (w 0x1400184df0936 0x7649e882c8033 0x1e41980070031 0x1200cc6d70009) (w 0x58c1bb40238b8e 0xe6011882e805f 0x20dc00c800714aa 0x1e41580050b72)) (q (w 0x6600280111019 0xc436b403b800e 0x19742538e111066 0xc002829f1412) (w 0x13d4018888c807b 0x106001829f0cba 0x259424f8b15001d 0x35948908ca90b2a))))) (q (q (q (q (w 0xc002829f1412 0xa7c32e80308097 0x12c37540318006 0x15ac00f868b127e) (w 0xda40038005002e 0x3745f789c4803f 0x137c45682691c12 0x8c020806d003e)) (q (w 0x1414f8a09002e 0xc003803d0036 0x8e5fb887c803f 0xa7c504801b0062) (w 0xc00f8005000e 0xc426f80228063 0xc0028007003e 0xc5f78d64803f))) (q (q (w 0xec036883904d2 0x1c00b801b0072 0x6ac0c481e4802f 0x1a7466f82d5138a) (w 0xe400c806d105a 0x197400f84c7002e 0x6c002829f0022 0x20b2008c003000e)) (q (w 0x2c4441a4017802e 0x140038011002e 0x23ac8128dfc800b 0x1e22d855f0bea) (w 0xc0ce87491079 0x2db44fb81868023 0x2eda00bc68b1336 0x1a5c34d89170c6a)))) (q (q (q (w 0x2f446483f5176a 0x5c45381990116 0x2b8c160822905fe 0x1a2c002892911fa) (w 0x3aa445f40198006 0x6443988cd118a 0x172c0ce80110b7a 0x20ea008c0030b8a)) (q (w 0x171400880050012 0x3a7c44f4009901a 0x157c8a54011914e 0x19cc29c8a4d1bfe) (w 0x4429580a9176a 0x66002861f107a 0xd0c027830b21cd 0x6405e889113ae))) (q (q (w 0x187c008852b00aa 0x20da008c005107a 0x16dc00840199d3e 0x4600285c30016) (w 0x202a00dc0030e91 0x3c4cf81191d06 0x24a48a38f430522 0x79413380530006)) (q (w 0x20dc00581b5183e 0x6c0c481a70b6e 0x20ac00180050022 0x203441980091076) (w 0x2a42dd80188023 0x13c87340198012 0x22840c380551126 0x5c4238303006e)))))))) (q (q (q (q (q (q (q (w 0x1441e83430ce6 0x5487290f6802f 0x13c21c8fbf2042 0x9a47128bb508b6) (w 0x229c46481990116 0x14005883d002e 0x5e0028830802b 0xe4c6e581ab1585)) (q (w 0x2d2c5af858f0cca 0x157c7df86c1106e 0x17400382691db6 0x1564417883908b6) (w 0x2d7a003c0030686 0x116c02e86c119b2 0x1a00fc0030d16 0x6400a80170d16))) (q (q (w 0x3b6a003c0090022 0x1c054401f803e 0x22b41a1801e800f 0x5400381c303ea) (w 0x4400280090032 0x203402c883b1056 0x2c2ae90ac800f 0x20ec00380050013)) (q (w 0x20ac83d80a8800f 0x2600280070012 0x157c2ba85590059 0x21547fe89368023) (w 0x2400b85210422 0x2d5c6ef40158006 0x3fdc2ac855f140a 0x19cc597821313b2)))) (q (q (q (w 0x5400b861f107a 0x2441640198006 0x18448798400803f 0x112c09586330ec6) (w 0x15642ba8bd30abe 0x11f47e384ce8047 0xcec58f84290fe6 0x34940b181670716)) (q (w 0x1a04338864d0c86 0x8c00186dd0d4a 0x1a9428282010d02 0x1b740d185c3008a) (w 0x178400f82d104f6 0x15ac2e280150032 0x140038017024e 0x3741e540158006))) (q (q (w 0xc0ce82c115be 0x7e00281de8033 0x16f200ac82b002a 0x188c3b586f71e66) (w 0x2c940dc879b1102 0x3fdc5a685591a0e 0x27642ec85d70abe 0x53444388831336)) (q (w 0x14005856b1112 0x6441e40238006 0x5c0118003064e 0x660038009002a) (w 0x1bdc3118f330ed5 0x301c5a68b250372 0x157c10985d71fee 0x20e4339899b13b2))))) (q (q (q (q (w 0x641088003107a 0x1c0048015002e 0x66002800b107e 0xfc26983810261) (w 0x7c428280530102 0x49c2b581c70b96 0x2734001819d000a 0x2904011c20104ea)) (q (w 0x193c32a82a30542 0xb0415c8e9901ba 0x3dac2908855105a 0x8a016c003033a) (w 0xa8425a83910c3a 0x2b7c06e86550546 0x349416082b91d32 0x6747b5802d105a))) (q (q (w 0x2dd45f140238006 0xc67f78fdc805b 0x6401188390432 0x1c0048015002e) (w 0x640188022806f 0xc60038009002e 0x1cdc2f98e530419 0xec42c786651bfa)) (q (w 0x20dc0b78559180e 0x116c4f6855f1fde 0x10a401b803100da 0x6401188390d16) (w 0x1400b8009002a 0x2c41f8003000e 0x1e41d882b000a 0x1a004c7631ba1)))) (q (q (q (w 0x1a00ac8390b82 0x264c36b40198b8e 0x8e00380150686 0x209422d8d911089) (w 0x20fa018c5c7102a 0x20cc01180310bb6 0x5c003883d1ed6 0x3cc44174023802a)) (q (w 0x5c00a80230032 0x15ac080810e8047 0x1b5c00340318006 0x1c0188966806f) (w 0x8c02480170046 0x8bc00340238ad6 0x5ec54240238046 0x8c41540318006))) (q (q (w 0xdc07e882e8047 0xb200cc0230032 0x2f7449d402d8abe 0xe629185291abe) (w 0x1c8418b81452129 0x403437b876d0ea6 0x15646e880e701c2 0xed41de82630072)) (q (w 0x116c4f78225039e 0xee00185f510f2 0xc9c36c821b0059 0xe2016c0030a42) (w 0x8940e783b504c6 0xb444b845b13de 0x8dc1c7402d8bea 0x2dec41781cf04a2)))))) (q (q (q (q (q (w 0xec193802d15b6 0xb600180170b8e 0x261c31385591dd1 0x20bc2fa845b0abe) (w 0x17d401686730d6a 0xb62dc88370b8e 0x4034073873b0419 0x6d44f783bd1b8a)) (q (w 0xae201cc00300da 0x32f4355864f0b26 0x14842958909107a 0x1fea01dc003064e) (w 0x2264367803115b6 0x5c416803b0072 0xdc41b802d0b8e 0x8c00a80070b72))) (q (q (w 0xb02003c82b0032 0xc14f40158006 0x8e00181948033 0x29da016c00315f5) (w 0xc59940318006 0xe60018b14806f 0x36f201dc0031939 0xc725403d8006)) (q (w 0x1060018962807f 0x1a72022c0031fed 0xc17c40498006 0x13e00180da8097) (w 0x145a028c00312fd 0xc49440538006 0x176001832680ab 0xa202fc0030339)))) (q (q (q (w 0xc01040298006 0x11e00180468043 0x119a030c0030579 0xc4e440638006) (w 0x1a60018e8080cf 0x722035c00301e9 0xc1ab406f8006 0x136001804c80e3)) (q (w 0x207a001c00305e5 0x20f402f85c50036 0xa44168e9f0037 0x15c74f881280e7) (w 0x6c00380731036 0x260c05488cc8037 0x20f47b588330b82 0x231202bc01b002e))) (q (q (w 0x76440f88c918b6 0x3dac00d8057116e 0x20d200dc017000e 0x3a7c0154057800e) (w 0x1ce629883b00b2 0x18044cf88470c91 0x19cc1a185390c06 0x19ac00590af198a)) (q (w 0x140148da1036a 0x6c2e2805700e6 0x18fc14c8e8e8037 0x267c5268435108e) (w 0x19cc0da8e8d0686 0x26d412881e680e7 0x5fc02e8e2d0716 0x6c40640758dca))))) (q (q (q (q (w 0xc2c4b4401b9072 0x1de2d78b250606 0x30a200dc01b0ef5 0x20e203cc4e71362) (w 0x11401a401b8036 0xf441e4035868e 0x1bf42238714807b 0x29bc3a9874f076a)) (q (w 0x16dc039883680f7 0x171401e80051062 0x170441d802b00ae 0x3a7c2db90b48057) (w 0x1400590af0b8a 0x16dc45f400b8056 0xf6457889514aa 0x16e4039c3551065))) (q (q (w 0x2c2e285c3007a 0x44ac485400b8056 0x96012883c8057 0x206005803d80ae) (w 0x7fc10280350599 0x6d4036903f1cc6 0x3a6c19d8074806b 0x15c0da803510f2)) (q (w 0x171409385c30016 0x342a01ac0810036 0x1f8400487630a5e 0xb340d981ad0c0a) (w 0x26036912b164a 0x14bc29381b30055 0x1b4093805300ea 0x241a4833b1122)))) (q (q (q (w 0x5c80485b71122 0x17142e18081006a 0x6c02b800b098e 0x20ec26380a9000e) (w 0x1485840098b82 0x20e400480990017 0x4c44f40099056 0x72c2de80050012)) (q (w 0x21e200dc057000a 0x3ecc25740138026 0x11541c987cd0c4e 0xed40dd893b0df6) (w 0x3c0c5ad86370cf2 0x3f5c1a1885111d6 0x4c012802b8bea 0x20f42e580570146))) (q (q (w 0x16f441b801b0012 0xbfc02a80148027 0x20b402f800913ee 0x2c6402140158052) (w 0xcec30f805d08d2 0x3aa44098d0710be 0x4c0038015103a 0x4e2de85cb0012)) (q (w 0x20c40dd802b004d 0xd0c7548b5b10a2 0x5600485f5000a 0x14c200dc4c7007a) (w 0x11402987ad1676 0x1c72185d90df6 0x17d43398efd1fae 0x9e0048d070692))))))) (q (q (q (q (q (q (w 0x1ec0a3829b0321 0x3db48068cb1042e 0x20bc0fc87230ea6 0x17d47eb8e430bb2) (w 0x6c0138d070692 0x172c00484c7002a 0x4e2de88370026 0x4c0048d5b106d)) (q (w 0x6e02b8025002b 0x3b6c17f8fc900f1 0x15c00d91310fe6 0x203400980090686) (w 0x16e441d801b1f3e 0x3bec6e840258036 0x1fc0d98189006e 0x20c47cf8a7f1d3a))) (q (q (w 0x1c0028edb05fe 0x9400482690686 0x6e01e80130036 0x9639781730065) (w 0x9e13182570ea5 0x1bdc3968173025d 0x6cc0d68753031a 0x1b40138e9d14fe)) (q (w 0x34142044025804a 0x3e7c44884e3148e 0x2430f83690dd2 0x19479983ec8057) (w 0xa6c01585790002 0x147428385110c82 0x1f43ca879f1f7e 0xddc1818b1b02c6)))) (q (q (q (w 0x3cbc2fe8edb1dda 0x187c3358b250dd2 0x1a2c02b84c70d5a 0x33b4134834306d2) (w 0x2400d86730026 0x47cb80148003 0x4c7f788368003 0xae7cf80158012)) (q (w 0x3b7431086231581 0x44b459290970be6 0xb140f340338ce6 0x1cbc3d080270c82) (w 0x14c0b9850b0e56 0x2c8c1a3867300b6 0x44b48958033068e 0x17c40368b7700b6))) (q (q (w 0x1443d8029102e 0x433984c7000e 0x166c009801b0cd6 0x2400a86650b1e) (w 0x16440640278056 0x1b476180248053 0xa40368033068e 0x199401580270be2)) (q (w 0x1c33580150b1e 0x2400d8013098e 0x400e883b0002 0x20ec005800180ae) (w 0x1a005c6d7000f 0x20ca009c82f0b8e 0x2c00385b9033e 0x7c000c0130002))))) (q (q (q (q (w 0x2e36b80079076 0x34f2000c001107d 0x13941348f4f005e 0x313419d81070d9a) (w 0x1c02b80010b8e 0x2202004c0090016 0x313419d80091d36 0x15c49e80010b8e)) (q (w 0x1cc00385b90016 0x1c2dc800b0b8e 0x37409540019056 0x1e000804700ce) (w 0x17c01f8061001d 0x4037880d0002 0x2e038882c8013 0x3e00080630cd2))) (q (q (w 0x5c84d80070011 0x3c003c6d71076 0x1402e8cc48013 0x24003800100c6) (w 0x1432e800a800b 0x160008063000e 0x640188a970095 0x2003c0010cd2)) (q (w 0x8441e880d0082 0x444ec40098002 0x154025400b8a56 0xda404a800b1036) (w 0x11c00b8c1b0cd2 0x206a005c0050002 0xcec48b80030ab2 0x9a40b08f2f080a)))) (q (q (q (w 0x2f3460d86690016 0x402380171fd6 0x14bc0be4003800a 0x1bf43f58bd10926) (w 0x22d46e0800ba01a 0x3e0028001009e 0x8c00790651809 0x1cdc3c1800316c2)) (q (w 0x2f347f5874f0ea6 0x400b80471836 0x28446bd4003800a 0x43348019007e) (w 0x4334806b001f 0xe0018369101a 0x1da005c00b0009 0x2c6e0913f06d6))) (q (q (w 0x1cdc01187830ea6 0x19cc1118b610e9e 0xc7f58bcd1836 0x140008047002e) (w 0x9a489f800a8023 0x1cdc3c180230022 0x3fac5b0874f0ea6 0x11c0018c1b179a)) (q (w 0x7c0028001002e 0x428c001c83b0012 0x20342768e008013 0x254028802d03ae) (w 0xc02780050cd2 0x32c41a400b8002 0x3742e380050016 0x1e1b48003000e)))))) (q (q (w 0xddc19d8ec914fd 0x1c007880d105e 0x171c006800904d2 0x1400c86690006) (w 0xe4198001008e 0xc002c2e7002d 0x1c027824e800f 0xc00b848f0002)) (q (w 0xec0344003905a 0x400c88330006 0xe40264005800a 0x400280030092) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h28 h44 h47 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3909,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2823⟩,⟨⟨Z179,Z4072,Z179,Z179⟩,Z1222,Z2055,(R u121 Z3137 121)⟩,⟨(R u78 Z497 78),Z1501,Z2273,Z3328⟩,⟨Z820,Z1642,(R Z2483 u111 111),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u101 Z1935 101),Z2862⟩,⟨⟨(R u78 Z293 78),Z4120,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3204⟩,⟨(R Z559 u79 79),Z1533,Z2329,Z3445⟩,⟨Z926,Z1751,Z2610,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u101 Z1988 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R (R Z1340 u92 92) u122 122),(R Z2167 u122 122),(R Z3262 u111 111)⟩,⟨(R Z616 u92 92),Z1558,(R u78 Z2365 78),Z3500⟩,⟨(R Z959 u17 17),Z1784,(R u116 (R u114 Z2684 114) 116),Z3757⟩⟩,⟨⟨⟨Z155,Z4048,Z155,Z155⟩,Z1194,Z2031,(R u121 Z3037 121)⟩,⟨Z463,(R u21 Z1449 21),Z2253,Z3307⟩,⟨(R u78 Z723 78),Z1592,(R u47 Z2394 47),Z3559⟩,⟨Z1001,Z1818,(R u114 Z2790 114),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53)⟩,⟨⟨Z184,Z4078,Z184,Z184⟩,Z1226,Z2062,(R Z3155 u117 117)⟩,⟨Z501,Z1513,(R u47 (R u37 Z2278 37) 47),Z3359⟩,⟨Z883,(R Z1655 u92 92),Z2487,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3964 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1288,Z2122,(R Z3209 u122 122)⟩,⟨Z576,Z1539,Z2340,Z3469⟩,⟨(R Z930 u81 81),(R u114 Z1755 114),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R Z2009 u111 111),(R u121 Z2938 121)⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u47 Z2181 47),Z3293⟩,⟨(R u78 Z651 78),Z1571,Z2369,Z3506⟩,⟨Z970,(R Z1791 u33 33),(R u116 (R u114 Z2688 114) 116),Z3773⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,Z1200,Z2042,(R u121 Z3041 121)⟩,⟨Z475,(R u21 Z1458 21),Z2257,Z3312⟩,⟨Z796,Z1606,(R u47 (R Z2408 u15 15) 47),Z3601⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1831,(R u114 Z2796 114),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,(R u21 Z1084 21),(R u37 Z1908 37),Z2842⟩,⟨⟨Z191,Z4107,Z191,Z191⟩,Z1235,(R u57 Z2070 57),Z3178⟩,⟨Z505,(R Z1523 u14 14),(R u47 (R u37 Z2287 37) 47),Z3412⟩,⟨Z900,Z1712,(R u116 (R u114 Z2579 114) 116),Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3970 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u47 (R u37 Z1960 37) 47),(R u116 Z2890 116)⟩,⟨⟨Z370,Z4131,Z370,Z370⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u47 Z3227 47)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R Z2351 u14 14),Z3475⟩,⟨Z943,Z1765,(R u116 Z2630 116),Z3746⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,Z1182,Z2019,(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),Z1384,(R Z2218 u111 111),Z3298⟩,⟨(R u78 Z700 78),(R Z1577 u15 15),(R u78 Z2373 78),Z3522⟩,⟨Z981,Z1800,(R u116 Z2693 116),Z3814⟩⟩,⟨⟨⟨Z163,Z4061,Z163,Z163⟩,Z1205,Z2046,Z3105⟩,⟨(R Z484 u14 14),(R u85 Z1475 85),Z2261,Z3317⟩,⟨(R (R Z800 u14 14) u15 15),Z1620,(R u47 Z2444 47),Z3606⟩,⟨(R Z1036 u92 92),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2803 u117 117),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u37 Z1914 37),Z2852⟩,⟨⟨(R u78 Z287 78),Z4113,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1248 57),(R Z2086 u33 33),(R (R Z3183 u58 58) u190 190)⟩,⟨Z547,Z1527,(R u101 Z2311 101),Z3418⟩,⟨(R u114 Z922 114),Z1730,(R (R u114 Z2592 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3977 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u47 (R u37 Z1972 37) 47),(R u57 Z2925 57)⟩,⟨⟨(R Z377 u136 136),Z4139,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R Z1336 u92 92) u122 122),Z2150,(R Z3258 u111 111)⟩,⟨(R Z612 u92 92),Z1548,Z2358,Z3493⟩,⟨Z953,Z1773,(R u116 (R u114 Z2675 114) 116),Z3753⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,Z1190,Z2025,(R u121 Z3026 121)⟩,⟨(R u65 Z450 65),(R Z1391 u92 92),(R Z2222 u111 111),Z3303⟩,⟨(R u78 Z719 78),Z1583,(R u47 Z2385 47),Z3546⟩,⟨Z989,Z1811,Z2768,Z3821⟩⟩,⟨⟨⟨Z174,Z4067,Z174,Z174⟩,Z1216,Z2051,(R u57 Z3117 57)⟩,⟨(R u78 Z491 78),(R u85 Z1490 85),Z2265,Z3322⟩,⟨(R u78 Z816 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2474,Z3611⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1866,Z2813,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R u101 Z1889 101),Z2824⟩,⟨⟨Z180,Z4075,Z180,Z180⟩,Z1223,Z2057,(R u121 Z3138 121)⟩,⟨(R u78 Z498 78),Z1504,Z2274,Z3351⟩,⟨Z821,Z1647,(R Z2484 u111 111),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2863⟩,⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨(R Z560 u79 79),(R u78 Z1536 78),Z2330,Z3446⟩,⟨(R u114 Z927 114),(R u114 Z1752 114),Z2613,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1341,(R Z2168 u122 122),(R Z3263 u111 111)⟩,⟨(R Z617 u92 92),Z1560,Z2366,Z3501⟩,⟨(R Z962 u17 17),Z1785,(R u116 (R u114 Z2685 114) 116),Z3765⟩⟩,⟨⟨⟨Z156,Z4049,Z156,Z156⟩,Z1195,Z2033,(R u121 Z3038 121)⟩,⟨Z469,(R u21 Z1452 21),Z2254,Z3309⟩,⟨Z777,Z1597,(R u47 Z2399 47),Z3560⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1819,(R u114 Z2792 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z1905,Z2837⟩,⟨⟨Z185,Z4103,Z185,Z185⟩,Z1228,Z2063,Z3158⟩,⟨(R u78 Z502 78),Z1515,(R u37 Z2281 37),Z3372⟩,⟨Z894,Z1656,Z2488,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3965 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,Z1294,Z2126,(R Z3210 u122 122)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u78 Z1540 78),Z2341,Z3470⟩,⟨Z936,(R u114 Z1757 114),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),Z2011,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3294⟩,⟨(R u78 Z654 78),(R Z1574 u15 15),(R u78 Z2370 78),Z3517⟩,⟨Z971,Z1796,(R u116 (R u114 Z2689 114) 116),Z3774⟩⟩,⟨⟨⟨Z160,Z4055,Z160,Z160⟩,Z1201,Z2043,Z3052⟩,⟨Z479,(R u21 Z1461 21),Z2258,Z3314⟩,⟨Z797,Z1608,Z2435,Z3602⟩,⟨(R u116 Z1022 116),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u114 Z2797 114),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u37 Z1910 37),Z2849⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4110,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z541,(R Z1524 u14 14),(R u47 (R u37 Z2290 37) 47),Z3413⟩,⟨(R (R Z906 u17 17) u50 50),Z1723,(R u116 (R u114 Z2580 114) 116),Z3649⟩⟩,⟨⟨⟨Z87,(R (R Z3971 u15 15) u79 79),Z87,Z87⟩,(R u21 Z1141 21),(R u37 Z1961 37),Z2909⟩,⟨⟨Z371,Z4132,Z371,Z371⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u47 Z3231 47)⟩,⟨Z600,Z1544,(R Z2353 u14 14),Z3488⟩,⟨Z944,Z1770,Z2639,Z3747⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1187,Z2022,(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),(R Z1388 u92 92),(R Z2219 u111 111),Z3299⟩,⟨(R u78 Z702 78),(R Z1578 u15 15),(R u78 Z2374 78),Z3524⟩,⟨Z982,Z1808,(R u116 Z2698 116),Z3816⟩⟩,⟨⟨⟨Z164,Z4062,Z164,Z164⟩,Z1206,Z2048,(R u57 Z3106 57)⟩,⟨(R u78 Z486 78),(R u85 Z1481 85),Z2262,Z3318⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2450,Z3608⟩,⟨(R u21 Z1044 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R Z2855 u117 117)⟩,⟨⟨(R u78 Z288 78),Z4114,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z548,(R u78 Z1529 78),(R u101 Z2320 101),Z3420⟩,⟨Z923,(R (R Z1735 u33 33) u50 50),Z2594,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3978 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u151 151),(R u47 (R u37 Z1973 37) 47),(R u57 Z2926 57)⟩,⟨⟨(R Z378 u136 136),Z4140,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R Z1337 u92 92) u122 122),Z2152,Z3259⟩,⟨Z613,Z1553,(R u78 Z2359 78),Z3495⟩,⟨Z954,Z1774,(R u116 (R u114 Z2676 114) 116),Z3754⟩⟩,⟨⟨⟨Z150,Z4041,Z150,Z150⟩,Z1191,Z2028,(R u121 Z3028 121)⟩,⟨Z455,(R Z1392 u92 92),Z2250,Z3304⟩,⟨(R u78 Z720 78),Z1584,(R u47 Z2387 47),Z3547⟩,⟨Z990,(R Z1814 u97 97),Z2769,Z3822⟩⟩,⟨⟨⟨Z175,Z4068,Z175,Z175⟩,Z1217,Z2052,(R u57 Z3118 57)⟩,⟨(R u78 Z492 78),(R u85 Z1493 85),Z2267,Z3323⟩,⟨(R u78 Z817 78),Z1634,Z2475,Z3612⟩,⟨(R u85 Z1060 85),(R u37 Z1873 37),Z2814,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R Z2829 u53 53)⟩,⟨⟨Z181,Z4076,Z181,Z181⟩,Z1224,Z2058,(R u121 Z3143 121)⟩,⟨Z499,Z1507,Z2275,Z3352⟩,⟨Z822,(R Z1653 u92 92),(R Z2485 u111 111),Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2875⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4122,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨(R Z564 u79 79),Z1537,Z2332,Z3447⟩,⟨(R u114 Z928 114),Z1753,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,Z1352,(R Z2169 u122 122),Z3291⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1562,Z2367,Z3503⟩,⟨Z967,(R Z1787 u33 33),(R u116 (R u114 Z2686 114) 116),Z3767⟩⟩,⟨⟨⟨Z157,Z4050,Z157,Z157⟩,Z1197,Z2034,(R u121 Z3039 121)⟩,⟨Z473,(R u21 Z1455 21),Z2255,Z3310⟩,⟨Z794,(R Z1600 u79 79),(R u47 (R Z2404 u15 15) 47),Z3598⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1822,Z2794,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3919 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),(R u37 Z1906 37),Z2840⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,Z1230,Z2064,Z3167⟩,⟨(R u78 Z503 78),Z1518,(R u37 Z2284 37),Z3384⟩,⟨Z895,(R Z1657 u92 92),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3966 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4129,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1296,Z2135,Z3211⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1541,Z2343,Z3471⟩,⟨Z941,(R u114 Z1758 114),(R u116 Z2626 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2016,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2205,Z3296⟩,⟨(R (R Z670 u69 69) u79 79),Z1575,(R u78 Z2371 78),Z3519⟩,⟨Z979,Z1798,(R u116 Z2690 116),Z3810⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,Z1202,Z2044,(R u116 Z3095 116)⟩,⟨(R Z480 u14 14),(R u21 Z1462 21),Z2259,Z3315⟩,⟨(R (R Z798 u14 14) u15 15),Z1609,(R u47 Z2437 47),Z3603⟩,⟨(R u116 Z1025 116),(R (R Z1841 u52 52) u164 164),(R u114 Z2798 114),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u150 150),(R u37 Z1911 37),Z2850⟩,⟨⟨(R u78 Z284 78),Z4111,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z542,(R Z1525 u14 14),(R u47 (R u37 Z2291 37) 47),Z3415⟩,⟨(R (R Z908 u17 17) u50 50),Z1725,(R u116 (R u114 Z2583 114) 116),Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z3972 u15 15) u79 79),Z88,Z88⟩,(R u21 Z1142 21),(R u47 (R u37 Z1969 37) 47),(R u57 Z2923 57)⟩,⟨⟨Z373,Z4134,Z373,Z373⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z606,(R u78 Z1545 78),(R Z2354 u14 14),Z3489⟩,⟨Z945,Z1771,Z2646,Z3749⟩⟩,⟨⟨⟨Z147,Z4035,Z147,Z147⟩,Z1188,Z2023,(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),(R Z1389 u92 92),Z2220,Z3300⟩,⟨(R u78 Z714 78),(R Z1579 u15 15),(R u78 Z2375 78),Z3525⟩,⟨(R Z983 u81 81),Z1809,Z2753,Z3817⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,Z1213,Z2049,(R u57 Z3111 57)⟩,⟨Z488,(R u85 Z1482 85),Z2263,Z3319⟩,⟨(R u78 Z814 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3609⟩,⟨(R u21 Z1046 21),Z1849,Z2811,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u101 Z1933 101),(R Z2856 u117 117)⟩,⟨⟨Z289,Z4115,Z289,Z289⟩,(R Z1256 u17 17),(R u121 Z2096 121),Z3192⟩,⟨Z554,Z1530,(R u101 Z2322 101),Z3441⟩,⟨(R u114 Z924 114),(R (R Z1737 u33 33) u50 50),Z2606,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3979 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,(R (R Z1338 u92 92) u122 122),(R Z2164 u122 122),(R Z3260 u111 111)⟩,⟨(R Z614 u92 92),Z1554,Z2361,Z3496⟩,⟨Z956,Z1775,(R u116 (R u114 Z2677 114) 116),Z3755⟩⟩,⟨⟨⟨Z151,Z4043,Z151,Z151⟩,Z1192,Z2029,(R u121 Z3029 121)⟩,⟨Z459,Z1393,Z2251,Z3305⟩,⟨(R u78 Z721 78),Z1586,(R u47 Z2388 47),Z3550⟩,⟨Z992,(R Z1815 u97 97),(R (R Z2776 u50 50) u53 53),Z3823⟩⟩,⟨⟨⟨Z176,Z4069,Z176,Z176⟩,Z1219,Z2053,(R Z3129 u53 53)⟩,⟨Z495,Z1496,Z2268,Z3325⟩,⟨(R u78 Z818 78),Z1635,Z2478,Z3613⟩,⟨(R u85 Z1062 85),(R u37 Z1875 37),Z2815,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3915,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R Z2830 u53 53)⟩,⟨⟨Z182,Z4077,Z182,Z182⟩,Z1225,Z2060,(R u121 Z3144 121)⟩,⟨Z500,Z1511,Z2276,Z3357⟩,⟨Z823,(R Z1654 u92 92),(R Z2486 u111 111),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3963 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z332,Z4123,Z332,Z332⟩,(R u121 Z1277 121),Z2117,(R Z3207 u122 122)⟩,⟨Z565,(R u78 Z1538 78),Z2335,Z3449⟩,⟨(R u114 Z929 114),(R u114 Z1754 114),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2170,Z3292⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1566,(R u78 Z2368 78),Z3505⟩,⟨Z968,(R Z1788 u33 33),(R u116 (R u114 Z2687 114) 116),Z3769⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,Z1199,Z2035,(R u121 Z3040 121)⟩,⟨Z474,(R u21 Z1456 21),Z2256,Z3311⟩,⟨Z795,(R Z1603 u79 79),(R u47 (R Z2406 u15 15) 47),Z3599⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1825,Z2795,Z3867⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3923,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z2841⟩,⟨⟨Z190,Z4105,Z190,Z190⟩,Z1231,(R u57 Z2067 57),Z3168⟩,⟨(R u78 Z504 78),(R Z1521 u14 14),(R u37 Z2285 37),Z3385⟩,⟨Z897,(R Z1658 u92 92),(R u121 (R u114 Z2516 114) 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3969 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1305,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u47 Z3225 47)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u78 Z1542 78),Z2346,Z3473⟩,⟨Z942,(R Z1760 u97 97),(R u116 Z2627 116),Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2017,(R u121 Z2941 121)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4167,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1381,(R Z2217 u111 111),Z3297⟩,⟨(R u78 Z698 78),(R Z1576 u15 15),Z2372,Z3521⟩,⟨Z980,Z1799,(R u116 Z2692 116),Z3811⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,Z1203,Z2045,(R (R Z3101 u92 92) u122 122)⟩,⟨(R Z481 u14 14),(R Z1470 u157 157),Z2260,Z3316⟩,⟨(R (R Z799 u14 14) u15 15),Z1614,(R u47 Z2439 47),Z3604⟩,⟨Z1027,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2799,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2851⟩,⟨⟨Z285,Z4112,Z285,Z285⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z546,(R Z1526 u14 14),(R u101 Z2310 101),Z3417⟩,⟨Z920,Z1727,(R u114 Z2586 114),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨(R Z376 u136 136),Z4137,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2144,Z3252⟩,⟨Z609,(R u78 Z1546 78),Z2356,Z3491⟩,⟨Z946,Z1772,(R u116 (R u114 Z2674 114) 116),Z3752⟩⟩,⟨⟨⟨Z148,Z4038,Z148,Z148⟩,Z1189,Z2024,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z447 65),(R Z1390 u92 92),(R Z2221 u111 111),Z3302⟩,⟨(R u78 Z718 78),Z1580,(R u47 Z2383 47),Z3545⟩,⟨(R Z985 u81 81),Z1810,Z2767,Z3820⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,Z1214,Z2050,(R u57 Z3112 57)⟩,⟨Z489,(R u85 Z1487 85),Z2264,Z3321⟩,⟨(R u78 Z815 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473,Z3610⟩,⟨(R u21 Z1050 21),Z1853,Z2812,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3936,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u101 Z1934 101),Z2859⟩,⟨⟨(R u78 Z291 78),Z4117,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1265 121),(R u121 Z2100 121),Z3199⟩,⟨Z558,(R u78 Z1532 78),(R Z2325 u111 111),Z3443⟩,⟨(R u114 Z925 114),Z1749,Z2607,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3980 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z400,Z4151,Z400,Z400⟩,(R Z1339 u122 122),(R Z2166 u122 122),(R Z3261 u111 111)⟩,⟨(R Z615 u92 92),Z1557,(R u78 Z2362 78),Z3498⟩,⟨(R Z957 u17 17),Z1782,(R u116 Z2683 116),Z3756⟩⟩,⟨⟨⟨Z154,Z4046,Z154,Z154⟩,Z1193,Z2030,(R u121 Z3036 121)⟩,⟨Z462,Z1447,Z2252,Z3306⟩,⟨(R u78 Z722 78),Z1588,(R u47 Z2390 47),Z3551⟩,⟨Z995,(R Z1817 u97 97),(R (R Z2778 u50 50) u53 53),Z3824⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,Z1220,Z2054,(R u121 Z3132 121)⟩,⟨(R u78 Z496 78),Z1500,Z2270,Z3327⟩,⟨(R u78 Z819 78),Z1636,(R Z2482 u111 111),Z3632⟩,⟨(R u85 Z1066 85),(R u37 Z1879 37),Z2816,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
