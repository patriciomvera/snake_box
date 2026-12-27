import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2598891 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416605713) (lf 14698569883) (lf 17249050817)) (node (lf 5570224147) (lf 11658900736126696767532) (lf 123710025179345) (lf 3326271)) (node (lf 14698373275) (lf 5436383241) (lf 16980484269) (lf 3408241)) (node (lf 1324114368627269638) (lf 1080987069898670284) (lf 17114783959) (lf 1835104))) (node (node (lf 11074183301) (lf 132503030800529) (lf 15101305051) (lf 3416479)) (node (lf 46732801122309) (lf 69823350956079) (lf 15906414757) (lf 3490121)) (node (lf 10805797015) (lf 6241755205) (lf 140203907735759) (lf 3539325)) (node (lf 11879653541) (lf 981902380739747986) (lf 17114816699) (lf 138552693194836))) (node (node (lf 22541666164743) (lf 12685058227) (lf 69825498701915) (lf 3244321)) (node (lf 1237015) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3408215)) (node (lf 1319065) (lf 5302181903) (lf 111225344864161882050265136) (lf 126453501706256)) (node (lf 7315365933) (lf 1540282755446358086) (lf 1139548160517701820) (lf 7315365933))) (node (node (lf 11611021453) (lf 12685107379) (lf 14967070935) (lf 3195179)) (node (lf 1261025489527685140) (lf 5839118407) (lf 1974505) (lf 3359079)) (node (lf 24741763391493) (lf 5436465169) (lf 811059) (lf 116559507521576)) (node (lf 11879702695) (lf 14564384981) (lf 9445881521099733975230) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 62125695639569) (lf 53332555817045) (lf 17248952513)) (node (lf 10403111059) (lf 139100906021045) (lf 141302345474257) (lf 3440961)) (node (lf 14832607387) (lf 1477237857080344584) (lf 1957999) (lf 3506545)) (node (lf 127005338427527) (lf 1080987069898653840) (lf 1908953) (lf 2080894))) (node (node (lf 1543577607) (lf 3557187603) (lf 123709890928845) (lf 3547567)) (node (lf 12147925139) (lf 140200686117051) (lf 129757540286628) (lf 3244363)) (node (lf 999887088542466190) (lf 14832771277) (lf 140203773452463) (lf 3441023)) (node (lf 483373) (lf 1531274456545771540) (lf 68726792364093) (lf 138553498501216))) (node (node (lf 1677795333) (lf 12685058197) (lf 69825364451415) (lf 3326245)) (node (lf 1252047976952643590) (lf 17248559281) (lf 1908841) (lf 3539287)) (node (lf 10805780625) (lf 14966989007) (lf 141303419363565) (lf 1245208)) (node (lf 12684992677) (lf 122610110882003) (lf 1720444884832075870) (lf 12684992677))) (node (node (lf 13892722831) (lf 12550824091) (lf 17114587351) (lf 3326251)) (node (lf 10268893333) (lf 6912794631) (lf 1941613) (lf 3506535)) (node (lf 11611218085) (lf 62128917192781) (lf 2023635) (lf 138549740404776)) (node (lf 12819226791) (lf 14564384921) (lf 17249067261) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 106114751783057) (lf 68725987057749) (lf 3187075)) (node (lf 7748434236364146507923) (lf 16980123837) (lf 9445746397716005191840) (lf 3547567)) (node (lf 14832607393) (lf 1695949) (lf 69826572574799) (lf 3187075)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 8389615707) (lf 126456722931776))) (node (node (lf 4765048839) (lf 102266662445202) (lf 15101305037) (lf 3227927)) (node (lf 12147957909) (lf 17114325179) (lf 13208364209916567371846) (lf 3359055)) (node (lf 999903581216882830) (lf 13758931085) (lf 1144046262788145326) (lf 83572547584016)) (node (lf 1532079) (lf 119311307415701) (lf 1711436585126035516) (lf 139653412798566))) (node (node (lf 2751602697) (lf 1482921) (lf 15101321435) (lf 3326247)) (node (lf 14429659287) (lf 5704884293) (lf 7584161833) (lf 3318163)) (node (lf 15101075617) (lf 16040714439) (lf 8892402629997261095088) (lf 123155503644696)) (node (lf 15906349229) (lf 122609976631495) (lf 14093884496544365527102) (lf 15906349229))) (node (node (lf 927837190414786694) (lf 35738222026805) (lf 53332690051105) (lf 3473717)) (node (lf 10268876937) (lf 118211393151111) (lf 1639378441399271468) (lf 3244397)) (node (lf 12148121765) (lf 62128917192721) (lf 1859795) (lf 116560312827956)) (node (lf 16040583343) (lf 15101272217) (lf 17249067249) (lf 16040583343)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 12839492374438441861196) (lf 3260675)) (node (lf 46732801122323) (lf 16980091053) (lf 1859683) (lf 3375433)) (node (lf 990895282853200020) (lf 1679437) (lf 13503521126143398363182) (lf 3416479)) (node (lf 10920940892388331913224) (lf 14698586323) (lf 17114833147) (lf 117661971955796))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 16980353237) (lf 3424537)) (node (lf 14295408773) (lf 35738356260897) (lf 128108608413863) (lf 3473749)) (node (lf 53330676293657) (lf 5436465223) (lf 62129856946225) (lf 105562780467216)) (node (lf 4094042157) (lf 990909030104334484) (lf 141304224653501) (lf 4094042157))) (node (node (lf 84122371432581) (lf 1384601) (lf 140202833862863) (lf 3457321)) (node (lf 1253401) (lf 13758931077) (lf 15638257833) (lf 3473761)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 1007715) (lf 139648178307096)) (node (lf 4228259887) (lf 8191327264458147414166) (lf 141304358887647) (lf 4228259887))) (node (node (lf 7674638256168252850316) (lf 68723839311925) (lf 12986944728738600452128) (lf 3211583)) (node (lf 7969714099905612644488) (lf 126457663250566) (lf 139104396091597) (lf 3211631)) (node (lf 1368103) (lf 132506252353741) (lf 2089207) (lf 139650057355316)) (node (lf 62125695688745) (lf 14832853203) (lf 141304358904001) (lf 62125695688745))))) (node (node (node (node (lf 141838207991812) (lf 62126769446957) (lf 16846119067) (lf 141304224686305)) (node (lf 10134659219) (lf 12953559227) (lf 141302345490641) (lf 3350935)) (node (lf 10805797013) (lf 7046995977) (lf 15906480301) (lf 3441009)) (node (lf 96218610196615) (lf 1008921229322190992) (lf 16577781975) (lf 1884262))) (node (node (lf 13221666949) (lf 132504104607889) (lf 139103053766869) (lf 3449251)) (node (lf 10182981059645083369476) (lf 1432179870104240174) (lf 129757943185604) (lf 3539273)) (node (lf 14966595739) (lf 7315497029) (lf 140203907735727) (lf 3359103)) (node (lf 11342749833) (lf 1744981) (lf 16846119099) (lf 139652204838996))) (node (node (lf 1677795335) (lf 12148170917) (lf 53332690001999) (lf 3293473)) (node (lf 47830433718291) (lf 12953575601) (lf 9076843046387410583718) (lf 3424599)) (node (lf 1319057) (lf 7449731087) (lf 13577312605488510795824) (lf 131951059927056)) (node (lf 11879686309) (lf 1540282755446358038) (lf 1153060608667254972) (lf 11879686309))) (node (node (lf 13758505101) (lf 12685107355) (lf 17114587355) (lf 3244331)) (node (lf 1261021641035644936) (lf 6912860231) (lf 16175145129) (lf 3408231)) (node (lf 29139809902597) (lf 62128917192783) (lf 679987) (lf 117659019165736)) (node (lf 12819243183) (lf 119311441764505) (lf 9445881521099197104318) (lf 12819243183)))) (node (node (node (lf 9798992004) (lf 62126769446929) (lf 68725987057755) (lf 17248821441)) (node (lf 12013723795) (lf 16980091067) (lf 123709622460577) (lf 3473729)) (node (lf 10805747853) (lf 1477237857751449608) (lf 69826572574823) (lf 3539313)) (node (lf 95668787273862) (lf 1728595) (lf 140753999036632) (lf 116561118134336))) (node (node (lf 4764803079) (lf 12550840499) (lf 139103322218709) (lf 3383707)) (node (lf 14295408787) (lf 12953575599) (lf 129757942939812) (lf 3260747)) (node (lf 999903581619568790) (lf 15906513101) (lf 131407143362735) (lf 3473791)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 1711436586065690716) (lf 139653010145376))) (node (node (lf 2751537157) (lf 12148056213) (lf 69825364418639) (lf 3211559)) (node (lf 10268893331) (lf 17248559265) (lf 7584161895) (lf 3178845)) (node (lf 15100813465) (lf 16040730831) (lf 132507192107185) (lf 105563317338136)) (node (lf 11611185293) (lf 119311441748167) (lf 1720444884832075838) (lf 11611185293))) (node (node (lf 11745222791) (lf 16845856923) (lf 17114587343) (lf 3375413)) (node (lf 10805780631) (lf 56630687948871) (lf 68727060930637) (lf 3539303)) (node (lf 12148088997) (lf 7584096337) (lf 2056419) (lf 139649252048936)) (node (lf 11745419407) (lf 15101272277) (lf 141304359002353) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 132503030849681) (lf 68725987057741) (lf 3195139)) (node (lf 1220629) (lf 12685058221) (lf 9445746397716005126304) (lf 3178821)) (node (lf 14832607373) (lf 1794253) (lf 69826572574767) (lf 3219847)) (node (lf 10920940892388331929636) (lf 6107619411) (lf 8389615675) (lf 131954281152576))) (node (node (lf 11208302727) (lf 1482805) (lf 16980386013) (lf 3277079)) (node (lf 14295441557) (lf 17114325167) (lf 13208364209916567371814) (lf 3375445)) (node (lf 1318945) (lf 15906611405) (lf 1144045712428351662) (lf 92368640737296)) (node (lf 12483674284) (lf 990910679573217476) (lf 141304224768237) (lf 138554572243056))) (node (node (lf 2751668233) (lf 1482905) (lf 123710025162959) (lf 3375401)) (node (lf 14429642899) (lf 5704818693) (lf 1621357445551800360) (lf 3375457)) (node (lf 10805780625) (lf 13893165199) (lf 9445818464107209818288) (lf 126454038577176)) (node (lf 15906218125) (lf 118211661586583) (lf 141304358985967) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 68723839311931) (lf 53332689952801) (lf 3506485)) (node (lf 14563877013) (lf 127007486173319) (lf 16980517101) (lf 3309933)) (node (lf 11611185285) (lf 132506252353743) (lf 1859763) (lf 117659824472116)) (node (lf 16040452239) (lf 1008925627905638552) (lf 17249067233) (lf 16040452239)))) (node (node (node (lf 13221568645) (lf 132504104607917) (lf 12839492372788973043788) (lf 3293443)) (node (lf 29138736029701) (lf 9298023808194401697964) (lf 1892579) (lf 3408201)) (node (lf 990895282853200012) (lf 5436448837) (lf 140203907735783) (lf 3441021)) (node (lf 11342766245) (lf 14295916691) (lf 16980599003) (lf 123159530176596))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 16980353229) (lf 3473689)) (node (lf 14295670933) (lf 1441187619047702576) (lf 127008828350631) (lf 3490133)) (node (lf 53330676293649) (lf 6376005711) (lf 62129722695761) (lf 116557896908816)) (node (lf 7315267629) (lf 990910679573102740) (lf 1153060609606910172) (lf 7315267629))) (node (node (lf 92918464454789) (lf 105565197238424) (lf 15101321423) (lf 3506473)) (node (lf 18143619768341) (lf 14295801989) (lf 16175145191) (lf 3490145)) (node (lf 15101075617) (lf 1712209) (lf 1007699) (lf 98967321215016)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 141304358887615) (lf 7449485359))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 1585320401457348640) (lf 3244351)) (node (lf 1269907) (lf 5436399685) (lf 139104396091565) (lf 3285391)) (node (lf 56628003282983) (lf 123709085556881) (lf 2023655) (lf 1572928)) (node (lf 62126769446959) (lf 16846135515) (lf 141304358772929) (lf 62126769446959))))) (node (node (node (node (lf 1106053) (lf 35737416572945) (lf 9224371956933029675162) (lf 141304224686273)) (node (lf 10403094675) (lf 139101174472891) (lf 123709890961617) (lf 3375425)) (node (lf 10403094669) (lf 1477237857751449668) (lf 139104127393965) (lf 3457393)) (node (lf 127005338443943) (lf 1080978823360118928) (lf 2105577) (lf 1966192))) (node (node (lf 13221798021) (lf 1466419) (lf 14832853205) (lf 3482023)) (node (lf 10268876947) (lf 1432213954964701230) (lf 129757943185572) (lf 3162443)) (node (lf 14966841499) (lf 7315628109) (lf 132507191861423) (lf 3383707)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 1144052860663316666) (lf 131955757547606))) (node (node (lf 2751537159) (lf 12148170901) (lf 69825498701911) (lf 3227941)) (node (lf 47830433718279) (lf 12953575585) (lf 9076870068535266164902) (lf 3473751)) (node (lf 1581217) (lf 100949364644900102929432590) (lf 13577312605488242360368) (lf 138548129792016)) (node (lf 12685025453) (lf 1540278906820018198) (lf 2089087) (lf 12685025453))) (node (node (lf 9731956871) (lf 12819325107) (lf 140202699579599) (lf 3260715)) (node (lf 1261025489527685128) (lf 6912925767) (lf 1908905) (lf 3424615)) (node (lf 1315075283132653572) (lf 6510223437) (lf 2056439) (lf 126455112319016)) (node (lf 11879702671) (lf 15101272279) (lf 9445881518900173848766) (lf 11879702671)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 68725718605909) (lf 9482770506746634698944)) (node (lf 12013756563) (lf 12953559213) (lf 9445746397716005191888) (lf 3506497)) (node (lf 12684894357) (lf 1477237857751433224) (lf 62129856897103) (lf 3252619)) (node (lf 1035923583082487942) (lf 5839167571) (lf 2056315) (lf 117660629778496))) (node (node (lf 2617434119) (lf 12148170899) (lf 15101305045) (lf 3277077)) (node (lf 117110136283283) (lf 140200686117039) (lf 1892455) (lf 3293515)) (node (lf 999903581619568782) (lf 14832738501) (lf 140203773255855) (lf 3506559)) (node (lf 1433773) (lf 1531274456545656852) (lf 1711436586065690684) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 846776247694688404) (lf 123710025195735) (lf 3227943)) (node (lf 118207768879251) (lf 9445602264933595480224) (lf 62129454243881) (lf 3244381)) (node (lf 12953329809) (lf 14027448463) (lf 141303419347153) (lf 116558433779736)) (node (lf 15906218149) (lf 122610110881991) (lf 1720444884831944766) (lf 15906218149))) (node (node (lf 13892706439) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 3391797)) (node (lf 14563877015) (lf 56630687883271) (lf 68727060930605) (lf 3211625)) (node (lf 11342749829) (lf 6510223377) (lf 2056403) (lf 1474612)) (node (lf 16040452263) (lf 123709622493337) (lf 141304359002337) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 97318390276241) (lf 68725718556749) (lf 3227907)) (node (lf 29138736029715) (lf 139100905971885) (lf 9445746397715736690848) (lf 3227973)) (node (lf 846764701211852940) (lf 1794255) (lf 69826438291535) (lf 3375485)) (node (lf 10920940888539839889416) (lf 5839151123) (lf 8523833435) (lf 138551351017536))) (node (node (lf 13355786375) (lf 33538661720085) (lf 139103053717709) (lf 3375385)) (node (lf 117108257235077) (lf 1144019871287689390) (lf 13208337187768711561254) (lf 3391829)) (node (lf 35736342700049) (lf 15906480269) (lf 1974385) (lf 98965710602256)) (node (lf 1417261) (lf 990910679573217428) (lf 141304224768221) (lf 139654083887216))) (node (node (lf 84122371432583) (lf 1581225) (lf 140202833862871) (lf 3408169)) (node (lf 14429642887) (lf 1459212463857246212) (lf 16175145191) (lf 3408225)) (node (lf 15100813465) (lf 16040845519) (lf 9445818464106941382832) (lf 131951596797976)) (node (lf 1433647) (lf 122609976533143) (lf 141304358985951) (lf 1433647))) (node (node (lf 7674566190327676371080) (lf 68723570860085) (lf 53332555735073) (lf 3522869)) (node (lf 14563942553) (lf 127008023044231) (lf 16175177933) (lf 3342701)) (node (lf 12148056197) (lf 123709085573265) (lf 1728691) (lf 131953475846196)) (node (lf 1450033) (lf 6376104027) (lf 17249067201) (lf 1450033)))) (node (node (node (lf 11074117765) (lf 132503030833297) (lf 123709890978005) (lf 3326211)) (node (lf 46730922074117) (lf 1564735) (lf 15906709701) (lf 3424585)) (node (lf 990895282450497676) (lf 6241787981) (lf 132507192058063) (lf 3473789)) (node (lf 11879653543) (lf 14698602707) (lf 16980598971) (lf 126458065109076))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 1826911) (lf 3490073)) (node (lf 117110136283269) (lf 1441187619047702560) (lf 131407143297191) (lf 3539285)) (node (lf 1297089471455625232) (lf 7449747535) (lf 13577312605488510992464) (lf 117657408552976)) (node (lf 4094009381) (lf 1761367) (lf 1153060609606910140) (lf 4094009381))) (node (node (lf 756688309476966532) (lf 4228358203) (lf 17114603743) (lf 3522857)) (node (lf 13745439023113) (lf 116561924366468) (lf 132506789404841) (lf 3514795)) (node (lf 1351717) (lf 6510223439) (lf 1007667) (lf 1376296)) (node (lf 7449468967) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 68723570810925) (lf 1585320401457250336) (lf 3277119)) (node (lf 1532059) (lf 4765294601) (lf 132507057627309) (lf 3342703)) (node (lf 56627600613383) (lf 132505178579089) (lf 2023639) (lf 1736788)) (node (lf 35737416605737) (lf 16846151899) (lf 17249050865) (lf 35737416605737))))) (node (node (node (node (lf 1204357) (lf 62126769446953) (lf 1810525) (lf 17248952545)) (node (lf 12013707411) (lf 12685107381) (lf 123709890961569) (lf 3408193)) (node (lf 12684845205) (lf 1477224662940811272) (lf 1135039063399170220) (lf 3482023)) (node (lf 127004935774343) (lf 1080987069898670224) (lf 2105561) (lf 2064508))) (node (node (lf 1105927) (lf 3959857203) (lf 16980353243) (lf 3514795)) (node (lf 117108257235091) (lf 12953575611) (lf 127558517031076) (lf 3195211)) (node (lf 855771900466610318) (lf 14027432133) (lf 140203773452495) (lf 3408255)) (node (lf 385069) (lf 1531274456545771588) (lf 2072701) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 12685058213) (lf 69825498701903) (lf 3309861)) (node (lf 1252013892092182534) (lf 17248559295) (lf 9076870067985174806694) (lf 3490135)) (node (lf 1843361) (lf 14027448519) (lf 13577312604388730732592) (lf 139647641436176)) (node (lf 15906250925) (lf 1540282755446259734) (lf 69826438225983) (lf 15906250925))) (node (node (lf 11745239183) (lf 12819325083) (lf 14967038159) (lf 3309867)) (node (lf 1261025489527668744) (lf 5839052807) (lf 16175145129) (lf 3457383)) (node (lf 1315079681447600132) (lf 7583965261) (lf 2023651) (lf 131952670539816)) (node (lf 16040468655) (lf 123709622509721) (lf 9408965512754617893054) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 132503030849705) (lf 53332555767885) (lf 3162371)) (node (lf 14161240211) (lf 139101174472877) (lf 8302034753247350751392) (lf 3522881)) (node (lf 14832377997) (lf 181425459019852) (lf 62129856897071) (lf 3449251)) (node (lf 1384489) (lf 6107603027) (lf 8523849851) (lf 123158187999296))) (node (node (lf 4764917767) (lf 12550824083) (lf 139103322218701) (lf 3211543)) (node (lf 10268876933) (lf 17114341567) (lf 61029808136231) (lf 3342667)) (node (lf 999903581619536014) (lf 15906480325) (lf 1080995317645164718) (lf 3539327)) (node (lf 1532077) (lf 121510599237829) (lf 1711436586065559612) (lf 138553901154406))) (node (node (lf 1677860873) (lf 1581237) (lf 140202833862875) (lf 3309863)) (node (lf 10268893319) (lf 1613893) (lf 7047274537) (lf 3277149)) (node (lf 15100813457) (lf 14966972615) (lf 9445818464107210014896) (lf 117657945423896)) (node (lf 12684992653) (lf 119311441649815) (lf 1720444884026638398) (lf 12684992653))) (node (node (lf 13892968591) (lf 1548349) (lf 1843297) (lf 3424565)) (node (lf 10805780629) (lf 127008023109831) (lf 1639371844329504812) (lf 3178861)) (node (lf 99517413499013) (lf 7583965201) (lf 2056371) (lf 105565196386356)) (node (lf 12819226767) (lf 14564368537) (lf 141304359002305) (lf 12819226767)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 12839366271999406669900) (lf 3252619)) (node (lf 46730922074131) (lf 16980091061) (lf 9445746396616225063072) (lf 3342661)) (node (lf 990879889287708812) (lf 14631420108) (lf 69826438291503) (lf 3391869)) (node (lf 10920940892388331929608) (lf 14430150867) (lf 8523833403) (lf 139650862661696))) (node (node (lf 13355835527) (lf 1387141674136125476) (lf 14832804045) (lf 3408153)) (node (lf 12147925125) (lf 1581121) (lf 13208364209916567142438) (lf 3424597)) (node (lf 53328528744465) (lf 1695823) (lf 62129856946257) (lf 1179664)) (node (lf 3288703013) (lf 972894631594852500) (lf 141304224653533) (lf 139654889193596))) (node (node (lf 92918464454791) (lf 1581209) (lf 15101321431) (lf 3424553)) (node (lf 963853893275631750) (lf 14295867589) (lf 1908967) (lf 3440993)) (node (lf 12953329809) (lf 16040714383) (lf 9445818463007429755056) (lf 138548666662936)) (node (lf 3288719399) (lf 9076798002144061571270) (lf 141304358953199) (lf 3288719399))) (node (node (lf 7674638247921714299016) (lf 35738221977645) (lf 1585320401457348688) (lf 3178813)) (node (lf 14563877001) (lf 117661570228358) (lf 16175177901) (lf 3162479)) (node (lf 810742502202318980) (lf 132505178595473) (lf 1126035161941164210) (lf 138550545711156)) (node (lf 35737416622121) (lf 14967087323) (lf 141304358904033) (lf 35737416622121)))) (node (node (node (lf 13221601413) (lf 106114751733905) (lf 139103322218715) (lf 3350935)) (node (lf 46732801155093) (lf 69823350956091) (lf 15906709669) (lf 3457353)) (node (lf 990895282853150860) (lf 7315529805) (lf 132507192058031) (lf 3506557)) (node (lf 11342766217) (lf 14430134419) (lf 17114816731) (lf 131955623329876))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 53332690034775) (lf 3522841)) (node (lf 7822230218758660702340) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3359063)) (node (lf 1297089473536073744) (lf 7449731143) (lf 13577312605488510992432) (lf 123154966773776)) (node (lf 7315234853) (lf 52232641372183) (lf 1153060609606779068) (lf 7315234853))) (node (node (lf 9731940485) (lf 12819341499) (lf 140202699612375) (lf 3162411)) (node (lf 18143619751945) (lf 1630279) (lf 15638257833) (lf 3539297)) (node (lf 29140078370853) (lf 7583965263) (lf 811091) (lf 105564391079976)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 7449600047))) (node (node (lf 3422724115) (lf 11658630518499585720364) (lf 1585320401323032608) (lf 3309887)) (node (lf 1794203) (lf 5436399625) (lf 16980484301) (lf 3375473)) (node (lf 1324083581899038726) (lf 132506252353681) (lf 17114783975) (lf 1753174)) (node (lf 62125695672361) (lf 14967070875) (lf 17249050849) (lf 62125695672361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf023dcc2e50781 0x2a3ddc2eb0886 0x1b5a3dec05500b2 0x1f0631c87bf8e1e) (w 0x163c2e647c388f6 0x1f1e1c683c28f8b 0x1f260e481cb0229 0x1f2e2d5855b074d)) (q (w 0xab615482ad0365 0xf1a3e6c55b0b99 0x39431a862b0d7e 0x1f4604f82388f9f) (w 0x1f4e2c0846507ad 0x1a643eac7250d7d 0x133c18483c70faf 0x1c6438b47d985ca))) (q (q (w 0x4723eec6d50fb7 0x172a3efc331065a 0x15b42ee47e18a16 0x13cc2dd47e38ad2) (w 0x18d23f3c59b0fcb 0x1fae1e187e98faa 0x116c3f6c451062d 0x1fc62b183c28fdf)) (q (w 0x8c3f9c0ab0015 0xed23fac3b3076a 0x16ea3fbc5bb0ada 0xe341d447f98b32) (w 0x3442c083da8ff7 0xf6c2c182f88ffb 0x1c9439147ff87b2 0x2a401c7151003)))) (q (q (q (w 0xf7a402c0cb019e 0x1c021ecc3d90ad2 0x14f42d583df8fb6 0x202612c875e900f) (w 0x1e3a3fcc5e90ff1 0x1e52405c6010bfe 0x202e40587a90c16 0x6ca406c5650b75)) (q (w 0x16fa407c2a70556 0x1aca408c5990bde 0x1a1a409c6bf0e4a 0x95c40448158e32) (w 0x17d42f487949013 0x1edc3008796902f 0x1c4c3534817902e 0x206e2cc85be9033))) (q (q (w 0x1c8c40ec7250da5 0x162a410c47d103f 0x1c3c33748238bd2 0x11a415785e0904b) (w 0x1b9c38386c4904f 0x20ae38c86b49053 0x207435f482d8daa 0x1b6a417c3c1103b)) (q (w 0x20ce34688318dba 0x1ada41ac8150cd9 0x115c1ed48378e1e 0x20ee2ad85c89073) (w 0x1c4433b483d8782 0x21062cc85bc907f 0x31a421c7250d09 0x50409348458c5e))))) (q (q (q (q (w 0x21260a08128908f 0x1b84425c7250dfd 0x213e27985c2909b 0xc3c33386d10d59) (w 0x2b400548518356 0xd041a1883c90a7 0xd0e13785be8683 0x19a60d5861f0cd1)) (q (w 0x16fa41ec2af025d 0x16740d94855852e 0x216614e82be90af 0x3e23fec4690ff9) (w 0x1c34318485b8282 0x217621c83b48c63 0x217e2128437062d 0x170a430c7190cd9))) (q (q (w 0x19ca431c43b09f2 0x11fa432c6bb0dba 0x210c3914867905a 0x219e43383ac9087) (w 0xf62434c6dd0d75 0x1c94370486b88ae 0x21be2ca85cc90db 0x153a438c59b0809)) (q (w 0x109c18b487389e6 0x21de2b183aa90eb 0x1c8a333c6670355 0x10cc42a484b9096) (w 0xfdc196831690f3 0x21f610b855690f7 0x20f60a8845d1079 0x93c0c581b10461)))) (q (q (q (w 0xb6c005487f84aa 0x2096412871a9103 0x16ba441c85f0fe9 0x2f44294885904a) (w 0x2d4053800a90a7 0x221e27484a4814f 0xed2444c2db076d 0x29c43dc3b710f6)) (q (w 0xff42ea85a4814f 0x2f444445d58362 0x2f61cb80d30016 0x29e1cb80a707b5) (w 0x11a43fe856d0bcd 0xc9c19584a29113 0x1db21c0c3811117 0x223e3a4888d84a6))) (q (q (w 0xed411885b50aed 0xe5c05380e9019a 0x16d640a8716814f 0x1c3c3444815857a) (w 0xffc23648918cae 0xffe0978127069e 0x1c82236c5a30aed 0x8da449c5af0c52)) (q (w 0x158c11c4885910a 0x225e099812e912b 0x146418788190df1 0x220a40cc2a10df3) (w 0xf417b8883872e 0x226e38786c29133 0x227e1e0889d8e52 0x4ba450c233111d)))))) (q (q (q (q (q (w 0x1c3c34e48a38286 0xc2c453c6d7114b 0x1772455c47d1153 0x1c3430a48ad8b32) (w 0x22c60018663115f 0x128c25381cd0a0d 0xa5614a81b29167 0x1c0c45ac70f0cad)) (q (w 0xa261448294916f 0xc3c00188af0d51 0x188438b85ae852b 0x22e63ee85ae915f) (w 0xb6c45948bb88fe 0x22fe38686a8917b 0x1a6a460c4450781 0x1012461c6b50e32))) (q (q (w 0x109c20248c581fe 0x13fc25248c781fe 0x8bc2ce85769193 0xb640b4800b0366) (w 0xb6627f84a3094a 0xa2e14582990365 0xad2465c43b10e9 0xad6097812904ce)) (q (w 0x15da30ec61f0c39 0x6bc30682310b3e 0xb74003850704aa 0x94418b88b3073a) (w 0xcbc0cd84a68c3f 0x62a30fc46f0c3e 0x100c2d248cd807a 0xf4c43f88cf8aee)))) (q (q (q (w 0xf4096812f0112 0x2346418847687a7 0x1f5438a48d38e5a 0x1b1e36e86c691ab) (w 0x1f1246bc24304b5 0x1ca423d85af0572 0x18ac31186d30e2a 0xe341e086bf0d86)) (q (w 0x15da46cc4110b1e 0x14140d948db8b36 0x16fc2cd859d062e 0x1416465828b0b86) (w 0x15ec46ec3f30b15 0x129a46fc4b908de 0x13fc18b48e1859e 0x23962c785ae91c7))) (q (q (w 0x11fa473c14507a5 0x20bc23d48e98fba 0x23ae1a782f6905f 0x23ac476c3cd0b15) (w 0x23be25c803d0af6 0x1adc311871b0b55 0x1ec39c48f18752 0x20542d748f3826e)) (q (w 0xaf240ac13904f2 0x11fa41ac239106a 0x20543bd48f586d6 0x94412a84110eda) (w 0x163414e81e90316 0x15ec47785dd0bca 0x20563a484bd007a 0x11ea45cc8b908f5))))) (q (q (q (q (w 0x23b42f248ef903a 0x23de1f0858a91db 0x221e38b88870b59 0x1a1c2ee86210b1a) (w 0x9e409c82bd08d2 0x66c47b87710f16 0x7a40c5825104aa 0x1dc601e88ed053a)) (q (w 0xaf43438621110d 0x4e43b9888784f2 0x62c3c682510336 0x163414e81e9055e) (w 0xbdc1a785dd0bca 0x1db23b8c03d0ee2 0x221e3bd8773910e 0x221c099813911e5))) (q (q (w 0x9440cd819d033e 0xa740f482af0316 0xd3c2ee85e50b1a 0xf417b8353068e) (w 0x12f425d8771077a 0x17723b8c57b0972 0x6740c5488791d6 0x23ac2f248f383c2)) (q (w 0x1d2440a877091f3 0x20562d081b28ee3 0x9e416085b50b59 0x30409983fe91f7) (w 0x1afc36b83c708fa 0x1a6434e862b0c46 0xdac02984d10616 0x23f63ae846f05be)))) (q (q (q (w 0x1e1247fc789088a 0x240617b83470aaa 0x7ac0f481e111fe 0x2402481c03d0316) (w 0x7ac0f481e111fa 0x23f6222803d0316 0x17242d6853708f9 0x189c39187170db6)) (q (w 0x1a1c346862b0c42 0x16b2482c58f0d0a 0x1b74350490789da 0xc2c485c65b1213) (w 0x1344486c36b032e 0x7840c5490f840e 0x12e425e89029223 0x14e42d649038efe))) (q (q (w 0x188439187170b92 0xb0436986d50c56 0x9e41b5890508fa 0x11142c781390eda) (w 0x67448087890ef6 0x1dfc481825104aa 0x240e25c84bd007a 0x39c31fc6290c7d)) (q (w 0x7ac0f488e6920b 0x1df2473c18b0362 0x15ec481891391ee 0x240e3b887490972) (w 0x11f248ac0c101c9 0x20dc38d491786e2 0xb3c2d583ad1233 0x246e25284a709d2))))))) (q (q (q (q (q (q (w 0x156c1d4491d8b1e 0x189c38d86bb0b5e 0x19be33786730c46 0x12ec0cd891d0f11) (w 0x9443b6809f0822 0x185400146bb8972 0x246a48fc617123b 0x8fc2ae892182ba)) (q (w 0x104413c866f0472 0x188c35b83a89247 0x16bc11c871b0ac6 0x230c18349258cde) (w 0x1dc43c44927875a 0x13a40ae84aa9253 0xea440988c09257 0xe8c46f492d871a))) (q (q (w 0xf3447348df9206 0x169c01e87930b16 0x27c2c7892504f2 0x55c166492f8822) (w 0x96c19583831263 0x7a40f085550a9e 0x12f425c803d0316 0x9bc119846f05de)) (q (w 0x24a4208858f124a 0x1d243b886bb013e 0xea21c1c8df1206 0x19b435a823b0ac6) (w 0x5e426881949267 0x24cc310865500a6 0x12e42bd8383125e 0x27c49484110976)))) (q (q (q (w 0x240c3a487710d76 0x1f0c073438391be 0x12e449083828f87 0x1d2404f84110976) (w 0xe0e494858f1206 0x1d7a46fc13708fd 0xf34492827911ce 0x24b41c187630b16)) (q (w 0xb7c04f89290b1e 0x12ec25c803d0af6 0x240c35d84110b4e 0x2421c1c7490ee2) (w 0x15dc00585a50806 0x6c4121824b02ea 0x1694201813091cf 0x5dc003887f0aee))) (q (q (w 0x7ac0f488e704b6 0x169c0c581ad0362 0x16ac27484a51243 0xb3c3e549298b1e) (w 0x239c25284a709d2 0x1c5c49487790316 0x24a620885a70d6a 0xc1c283835b0aa9)) (q (w 0x129425382cf065e 0x62c49081ad03c2 0x24862d3803d05be 0x2482497c0fd0255) (w 0x24a4310869b00a6 0xfcc1e583cd079e 0xe0c23783a30b16 0x1dc448187490d76))))) (q (q (q (q (w 0xf425c84bd0976 0x240c35d875d0af6 0xb721c1c7490ee2 0x12942a88175064e) (w 0x245235dc5ab09d2 0xe7431088e70c6e 0x13d42d583170e2e 0x169c25184a709d2)) (q (w 0x1ffa3b8c58f0b8a 0xe9c060843d0716 0x1b5435b80e508f6 0x1c6c31086230c6e) (w 0x1dc416786bb0e2e 0x62c12d875d00a6 0xadc20883a30b1e 0xe7423646b78272))) (q (q (w 0x1aee012817688db 0x18342bd89110d6d 0x11bc2e285a7056e 0x9e449246b78b0e) (w 0x19a437e4771813e 0xd6c27485508dfb 0x12e401e86b68fff 0x1d2417784bb097a)) (q (w 0x9443b646b78706 0x163c3b886b711cf 0x16aa35bc7490822 0x1bbc27743238646) (w 0x244618786a50c22 0x195a451c8a30e6d 0x1efe23f86578f7e 0xc1a32ec6290cb9)))) (q (q (q (w 0x6ca490c47f114e 0x13441854929830a 0x24de029893586d6 0x249a33ac6290ce9) (w 0x22c40d5492786d6 0x10f436b84769163 0xccc08f49398c46 0x8400e84a31166)) (q (w 0x62c0d68177004a 0x66c2d386090596 0x246c137819b04b6 0x24ee2c7809f124a) (w 0xc2c34e893907a5 0x134402981b103d6 0x1dd43ad818b06d6 0x182416582c704aa))) (q (q (w 0x15ec16f893b0ede 0x1d2425d84b9007a 0x10442e283830b4e 0x13a42d542c78d6e) (w 0x16940d8818a87a7 0xe7c11683130aee 0x1294012800b05ba 0x1da49cc03d0946)) (q (w 0x62c39c81eb03c2 0xdb400d801f049e 0xcbc18382dd06b6 0xe8c01e82df059e) (w 0x188434d8053031e 0x104427485ab0e2e 0x34c098493b8b1e 0x7a42ea85a50806)))))) (q (q (q (q (q (w 0x169c0c581b103d6 0xe7c11685770b8a 0x15ec25381750016 0x182449d875e927b) (w 0xcbc0c581ad0a0e 0x12e401e8251127a 0xe0c2d387490976 0x24e235bc2c70d6e)) (q (w 0xb1c35b84a502d6 0x12ec25c857b0b8a 0x11fa163c5a70746 0x4dc49046b7914e) (w 0x1e4c39c805306d6 0x1efc0c8493b8ebe 0x243c3a1820506da 0x24823dfc13900a6))) (q (q (w 0x1d9c399836b009e 0x1dc49d81390f7e 0x17c40d981eb03c2 0x15dc49c85a10bea) (w 0xe7c11683270662 0x5c400582dd00ba 0xb3c012815d02d6 0x5e416f84a3094a)) (q (w 0xdac3b34939807a 0x24ee09c87bf08fe 0x1ce446fc36b11bd 0x78403b893b0f26) (w 0x6cc19a832b03d6 0x17d42f885a10a0e 0x304048493b82f2 0x100c07380e50126)))) (q (q (q (w 0x13d43cb83170272 0x14c49a87b50c12 0x1a6c36a893b0ed6 0x16ac38b86210c6e) (w 0xe7c11685770b1a 0x5c40ba800b00ba 0x169c01e82df02ba 0xdb4490493b89d2)) (q (w 0x1dc09c80530e8e 0x17c42a687970ed6 0x7ac0f085070c12 0x6c00f818b035a) (w 0x129c167832f05ba 0xb7c49c82511276 0x24ca2a6c5a7007a 0xb3c31084a702ba))) (q (q (w 0x1ed449a89270d36 0x27c49187970c12 0x10443b5877900a6 0x248e04f89329243) (w 0x14c3b7890f0ee9 0xeb40ae88e0924f 0x248e04f86b51246 0x39c49a81390f25)) (q (w 0x248c31086370d36 0x10440298927013e 0x157433782389247 0x1dc413c809f124f) (w 0x248c3af875b1267 0x104449085f50be2 0xe8c30f84a49243 0x168411785768c3f))))) (q (q (q (q (w 0x5a400581b3073e 0x11bc306861f02da 0x17c43cb461f807a 0x10442d389330c3e) (w 0xb7c0bc89210eda 0x1534490818504aa 0x5e42bd82df058e 0xe8c3a484bb0972)) (q (w 0xb1e1c1841105de 0x6aa2a6c36b0609 0x158c478461f8cc6 0x14c18446638aba) (w 0x248e354830e9243 0x24e614982870365 0x16ba49dc5b50b61 0x1ad438b83a70ab6))) (q (q (w 0x1c1c382493d8c42 0x1eca49fc6d90e0b 0x1ed24a0c5e90be2 0x25064a087b70bfa) (w 0x250e42a856f0499 0x23162cf84631189 0x12924a2c053121d 0x66c18b81b30a06)) (q (w 0x17740c5859f0b42 0x162c47683cd03d2 0x1c6431b4947807a 0x9416e49498cda) (w 0x25360e481769297 0xb7419685c3048e 0x235a4a7c4a3004a 0xe8c4a748d78336)))) (q (q (q (w 0x1c43f494f8336 0x15dc12188d702ee 0x73427f83170b36 0xf2c0cd803d129e) (w 0x12ec25c857b0b16 0x19740ca43cb85de 0x14c26889350d46 0x1e1243fc75f0f26)) (q (w 0xb7c0ae887f128a 0x18042fe819b0eba 0xf2e3a481790796 0x1a3c2a386290e15) (w 0x17600c805c8c53 0xc1a46bc09f0475 0x1a7a470c36b11c2 0x254631d894f8e0e))) (q (q (w 0x18ec312869f11c1 0x23604682308c4b 0x10142bb82690365 0xc5c2db85b30a02) (w 0x39a16cc2d9094a 0x232418b48e192a2 0x255646183aa92a7 0xf416c839d12a5)) (q (w 0x61417784bb0972 0x2324230831685b3 0xf2c17784bb05b2 0x614282857b0972) (w 0x17c08f42d985de 0x1dec4a2875c92a7 0x1d240bc82df12af 0x55c097495985b2)))))))) (q (q (q (q (q (q (q (w 0x196c0cb82090e6a 0x14c49a86a10c4e 0x1d6e0bc875b09a2 0x1cca312c62501cd) (w 0x5343128053009e 0x238449a414d825e 0x27c0a6462580a6 0x7ac0f4875b112e)) (q (w 0xf341e7824f0316 0xb7c4ac86010b16 0x12ec25c803d0af6 0x53616c83cb0e92) (w 0xf2e07387c108fd 0xeaa399c5010949 0x1e123adc4a7059e 0x78425e858710e6))) (q (q (w 0xb640a6803d0316 0x15742e642d98972 0x225e2fe878490e7 0x12e42bd82d90b16) (w 0x20ac31b414d829a 0x238620783a685b3 0x183e308860f0005 0x1e1a308c0fb0255)) (q (w 0x19620a6c2c7029a 0x196631d82c78e0e 0x23624acc7e90789 0x19d446b48d9888a) (w 0x198e2d586630e42 0x24b43bd85f50f11 0x256e208809f1266 0x1b540c9853b08fd)))) (q (q (q (w 0x1ad410386210caa 0x5740b583a70eba 0x13a425184a5059e 0x23d20b5c7850822) (w 0x14ee38b86210daa 0x7a42f3843d105d 0x16ac2c682510316 0x1db43c2816b0a76)) (q (w 0x12f425c803d0af6 0x4e41c684110976 0x1e242f882df02f2 0x14ee2fa877a82d7) (w 0x14ec3cb824f0ef1 0x20fc37b416b82d6 0xcf429b851904fe 0x17240e0825d03be))) (q (q (w 0x11dc2d785ab0f8a 0x188c36987150e52 0x230435f86c30c56 0x5ac2c7844511b2) (w 0xe3420884ad05be 0xe0c3bf82df12b6 0x5ae3a4814d0f0e 0x5ac13fc6010ef5)) (q (w 0x19e633c82a28def 0x1e223bcc9450ed5 0xc0423e483f8bd2 0x1acc36980e70756) (w 0x230435f862b0c6a 0xb7c1c6883f088a 0xc5a180c09f0272 0x1c3c31c495b81fe))))) (q (q (q (q (w 0x1dfa4afc68912bb 0xfc48a43018602 0x1cdc0a1807b07fe 0x1b4c23e835b06e2) (w 0x1e1435f862b0c6a 0x11bc16f84451182 0x1de44a049158272 0x7ac0f481e1122a)) (q (w 0x5e416f82510316 0xc043b685a7007a 0x5ac2f485fd0dee 0x5ae1c68749029a) (w 0xc0622288ef1181 0x5ae0a6816b0efd 0x230237bc5990bbd 0x5ac46e48ef871a))) (q (q (w 0x11bc2bd83a3029a 0x23f43c6414d8972 0x5ae3c5879707c2 0x15543b189450f49) (w 0x245616f834705de 0x5e448a891305ed 0x15ec0a684bd007a 0x1de2489c7490972)) (q (w 0xef40bc82df11fa 0x244c1de89010ef3 0x7840c286f702d6 0x1d2425e803d03d2) (w 0x12e42bd858b029a 0x26c02480e691fb 0xf447e818a9227 0x15541a382f6928b)))) (q (q (q (w 0x258e1de890092c3 0x1cdc167804f060d 0x40e08181430772 0xa7415a81310872) (w 0xf1c3e6838b0182 0x1afc391869d0782 0x1b4c36b862b0c46 0x1dec09c836b08fa)) (q (w 0xd3c4568789088a 0xb7c1f982f706a6 0x6744b183bd08de 0x1d2425e803d128a) (w 0x23f425c857b0b16 0xfcc1778504928b 0x15ec2c588fd08de 0xf843bf45058972))) (q (q (w 0x15ec2c589450a0a 0x23fc3bf45058972 0x1bdc2c583e11202 0x62c0f581e90efa) (w 0x15ec282825511e6 0x1d2425e84b9007a 0x5343be4505829a 0x23fe222877e91fb)) (q (w 0xcb4211c423062d 0x108a480c3b7076a 0x8c1d98423886a 0xf6c48080830016) (w 0x15ec17783e1072e 0x23fe21e88ff007a 0x23041c584390fe9 0x11f4369862b0d7e)))))) (q (q (q (q (q (w 0xe5c3bf490186d6 0x1fd601e84390fea 0x1dec09c89010f09 0x17f401e82df0fea) (w 0x141430088fd11fe 0x40c09847f58e92 0x1f34060829d07fe 0x1a7446083c70716)) (q (w 0x18ac31186bf0e46 0xdac23e86d30dae 0x11bc16f877f0f0a 0xd3c3bd84390272) (w 0x1fd41f082f706a6 0x18043a4803d11fe 0x23f428285fd0bd2 0x1a761f088988207))) (q (q (w 0x40c41f47f585de 0xe6c44041038a0a 0x220a282c3b50776 0x424096489985de) (w 0x1d72084c3b50222 0x161c084411184a2 0x15ec2b685a50bca 0xd3c18a8103097a)) (q (w 0x129a084c03d05ee 0x1de43d948ff85b6 0x240647f800a8ef3 0x91c08485770736) (w 0x12ec25c857b0482 0x7a40f581b110a6 0x8b44804109807a 0xbbc1f088828483)))) (q (q (q (w 0xf6a084c03d0212 0xf841cb887b017a 0xf4429857b05de 0x24544b08778817b) (w 0x161c48185e502d6 0x12f425c81790af6 0xbdc1a78103029a 0x2a0a6c749007a)) (q (w 0xe6c126816b804a 0x214c1da83bb0aea 0x7a4128803d029a 0x15d605e810903c2) (w 0x1da120c2430481 0x21fc3df807b021e 0xe6c1db84a10aa2 0x57402e81750016))) (q (q (w 0x101c0a68241049a 0x12e40bc82df0aea 0x214c3a484bb097a 0x7a40f5811104a2) (w 0xbdc1a3810903c2 0x176127803d017a 0x2f6160895f01c9 0xf4128805d0315)) (q (w 0x426449868e80bb 0x39a02ec05d11f9 0x7d43ff410f8136 0x1c54160847d0b5a) (w 0x23f2088c6850da6 0xf417b414d8fea 0x1cdc10f807a8483 0xfc02781330eba))))) (q (q (q (q (w 0xc14183847d09a2 0xd1c45982cf06d6 0x14d416f831106a6 0xf417b86d30d32) (w 0x40c3a484bb0972 0xffc1a982f6843f 0x1f14060829d028a 0xb7c35f8723078e)) (q (w 0x1dfc22285c508de 0x90c315821e8487 0xf423785350c1a 0x111408187870b8a) (w 0x15da10fc14d0efe 0x4c407e85a5011a 0x90418a8353069e 0x1f141c580c1053a))) (q (q (w 0x1afc39188c1078e 0x4e413c81110c56 0x87c3c286090ef6 0x1e1c2c7877f088a) (w 0x15ec16f85c5029a 0x1d2425d84bd0972 0x228a088c05d0206 0xaf4160829d0416)) (q (w 0x1b6c06086270d1a 0x2a0a6c47d078e 0x4c609880fb117a 0x185c30a89130005) (w 0x11fc209830f0d52 0x188c31386390db6 0xa7415e86890d1a 0x30406180c50262)))) (q (q (q (w 0xdac3c382790272 0x85403e421f8f0a 0x13c39b814300c2 0x188c31c80e5007e) (w 0xac415e81b30d12 0x82c05e4243853a 0x4b40a18737009e 0x90c09880d70112)) (q (w 0xb7c0a6843f043e 0x1dfc3c382790272 0x1e2044c78506d6 0x20540a180bd80c2) (w 0x7d410585e70e6e 0x1a1415e82c1053a 0x4e404486bf0c56 0x2263c2878704f2))) (q (q (w 0x1c5c11c855d0b5d 0x1b5406bc6210cda 0x255c0c280888263 0xd4c1a382ef069e) (w 0x5e416f8311066e 0x12ec25e84b9007a 0x902044c77b0f0a 0x17d42f880890d3a)) (q (w 0x40c3a4857b0f12 0x11f2044c11111fa 0x392088c3c7103a 0x2074460414d92a2) (w 0x87e16d83ba83eb 0x17602e80890ed9 0x40c02e83830f0d 0x22648286de80bb))))))) (q (q (q (q (q (q (w 0x11fa081c55d0471 0x223402e42419066 0xe0e0a4807a8487 0x24d22bac36b0221) (w 0x1e343c988ef0fae 0x17f43c588170ebe 0xdac4a046158c02 0x1a6c360830511de)) (q (w 0x1c34022891c8c2f 0x205c4a086a9121e 0x26405088ef061e 0xeac3628409081e) (w 0x1a7c35a8707074e 0xe3430b83050e32 0x18861d085768c2f 0x1e3439e8051121d))) (q (q (w 0x128a311c7630f4a 0x13fc46486278d76 0x5dc16e84a68c57 0x166c2bb8231000e) (w 0xc5a31cc62b062e 0x18ae3158639073a 0x18aa31cc7250ca5 0x62c0d681b1014e)) (q (w 0xfa4177858b04b2 0x12ec25c803d0af6 0x29e121823300ba 0x1cda315c25900b9) (w 0x243c01f80510706 0xd1c16f87850707 0x17f42aa466d86a6 0x1d740f0866d0d3b)))) (q (q (q (w 0x12e40bc862b0316 0xbdc1a3805d097a 0x5da315c03d014e 0xb3c03b84a7003a) (w 0xfc02886170e72 0x8cc0bc86150f16 0x1856300878d031e 0x1ef430bc39b10b9)) (q (w 0xd1c0a4807b01e2 0x824486414986a6 0xfbc0a4873900a2 0x1e4c1b584d10c2a) (w 0xcdc16f81790c02 0x6b417b8353068e 0xf40c7818b03c2 0x3d4076812e8293))) (q (q (w 0x7a434e81490b16 0xd3c0c7818b03c2 0xf417b8353068e 0x12e42bd862b1012) (w 0x90c02e84bd0976 0x4ba053c787014e 0x62c0f581e90282 0x211a0a4c03d04b2)) (q (w 0xf442ea8577011a 0x6c40f581e90292 0x169c01e82590316 0x23ac0a443d18466) (w 0x14620a4c03d07a2 0x9d419e81df0dfa 0x17243e281c10a6e 0x1ca42d585af08ee))))) (q (q (q (q (w 0x1c9438787150da6 0x163c47786bf0d86 0x15ec0a443d18822 0x526053805d0976) (w 0x16aa28cc2590315 0xb6c38a83bb080e 0xf1c35f88050e4a 0x3042c782df088a)) (q (w 0xd1c2a884e90efe 0x3a401e88f305ee 0xfbc12b860d1132 0x11bc25e84b9007a) (w 0x52405385a700ba 0x3fc2d286208a6f 0x344065812d0462 0x62c0d881eb03d2))) (q (q (w 0x8cc2d3825901d6 0x9ac134857681d7 0xf4622283d084d7 0xf42bd853701d5) (w 0x524053805d0976 0xf41ea88ea81d7 0x16b2075c14901d6 0x1e220a4c4ed04fa)) (q (w 0x207423b40eb81d6 0x98e131829a87ab 0x3aa29bc2050581 0xd1c1c1453b8a76) (w 0x62c3ae81eb05ee 0x5e412c88f30f0a 0x17c402e803d05be 0x22221c1c53b01d6)))) (q (q (q (w 0xfa412c818b03d2 0x15ec0758383007a 0x3ae121805d097a 0x90e02e803d0a31) (w 0x12921c1c3ef0b15 0xc4428388b31296 0x25841de85a705ee 0x14ee1c1803d077a)) (q (w 0x14ec3cc83e90b15 0x23b447c453b8706 0xf4446c876e8c2b 0x3d407b807b0c46) (w 0x15541f4825304ae 0x12b41f482f7068e 0x7ac0bc858b05be 0x7840c2803d0a76))) (q (q (w 0x1740758243035a 0x15ec25c84bb097a 0x7a430a8789014e 0xf42bd80eb0486) (w 0x162a02ec4bd0972 0x1462053c7ab07e2 0xf4053861503d2 0x62c0f48614814f)) (q (w 0x1dc439a40eb807a 0x124c03d84070e76 0x1d243b98133026a 0xd4c2f2829d0ef6) (w 0xfac17b834f068e 0x16643c3858b0f02 0x66c443803d0b1a 0x3ac1288255033e)))))) (q (q (q (q (q (w 0x12e425d805d11e6 0x3ae01e84bd0af6 0x15ec07582ef128d 0x3ae25e84bb0972) (w 0x1e220f0c57b0b15 0x12f402e80a701d6 0x256a053c57b0972 0x1fbc097812b06a6)) (q (w 0x90e119825a81d7 0x65a1e8c347091d 0xe5c1db44b9916e 0x1e242f987808977) (w 0x16ba053c05d014e 0x196407345199232 0x14ee02984d1032e 0x65a30ac2ef07e5))) (q (q (w 0x18ae268862380a6 0x174625885590ba1 0xf14336c55f0961 0x1aa61b7830a8d3f) (w 0x1ea28cc5190751 0x142c2e446b580ce 0x1b6e42585448d87 0x126c26146fd8b92)) (q (w 0xc3238bc57b09ae 0x11341eb47199186 0x18e435f4723873a 0x1cd636e86e88d7f) (w 0x1cee141828d0365 0x1a8239ec45d0bc1 0xd4429846a18e6a 0x1d7e0e5811e8e6b)))) (q (q (q (w 0x1d8e28a851710a1 0x12c23b7c55f0969 0xc223b8c53f109a 0x1bfc2a247738fae) (w 0x1fec40983c48ef3 0x12c23d2c38d05ca 0x10f424a47bd8ab2 0x163c37e47bf86b6)) (q (w 0x1b9e38386e68dfb 0x125a383c4570929 0x108424847ef8862 0x18e437047f5889a) (w 0x9b607e826c8c73 0x16f2370c0fd0231 0xd426147ff89e6 0x20261b7830c900b))) (q (q (w 0xc3230ec61d0005 0xb9425b481380a2 0x20ce42185ce902f 0x14fa423c9550611) (w 0x1a44347484d8a16 0x1a4627087848d1f 0xed2372c70f0dc9 0xa140d9470f8856)) (q (w 0x163c2e54285851e 0x1784291881490a7 0x22fc34a485d8bca 0x15ac254487b861e) (w 0x178243fc5bb0953 0x220e40a81b30562 0x178e2f185650bc9 0x2322f2c57d11ed))))) (q (q (q (q (w 0x51c075408d84d2 0x9a6225834081d7 0xa1a0c61b0005 0x186400146138c26) (w 0x186632f81aa8007 0x6aa30dc6610355 0x1a9418741ab8cca 0x1986353830e8cbf)) (q (w 0xc3a332c6ab061d 0x1abc18746a58d5a 0x1c943588344861f 0x18f636e863c868b) (w 0x197a30cc7110c31 0x1c4c309465f8e22 0x186e389861a8c27 0x1912330c7130cc1))) (q (q (w 0x1c3432646458e1a 0x1a5638686948c9b 0x6aa001c6fb0005 0x1bec33241ab8df6) (w 0x190e36886428ccb 0x1a921a0c6d10681 0x1a0c34046a58da2 0x192634186488d03)) (q (w 0x22c2328c6830ca1 0x8e40b18229044e 0xb9c48f4683847e 0x1a9e1e183c7072a) (w 0x1f2355c13911e9 0x7bc03946ad86b6 0xe3c14a46af83c6 0xdac18646b18722)))) (q (q (q (w 0x39c16c83ac8da3 0x1ade35b830c85b3 0x8e236ec65d0331 0x1bee430882b10ee) (w 0x170c2df81c710ad 0x1c4649389248e1b 0x1c4e0bd817d1161 0x6ca392c5990bc1)) (q (w 0x21ba42bc2190422 0xda4187486f8882 0x8ac136487786c6 0x142421e85dc84db) (w 0x15142e3847c910f 0x222610382c08b8f 0x166c230839d118d 0x226631f870a9127))) (q (q (w 0x8b41cf80d30121 0xc3a048c0a901f6 0x215c39b40a98812 0x1b7c38585c6845b) (w 0x32400186328b8f 0x228e0ab87368c67 0x13c635286f309e1 0x1bce204844108f5)) (q (w 0x22c62c084690e49 0x1e2245ec5810e49 0xabc45e48bf855e 0x18b245ec5ef08d2) (w 0x2ec1da40038006 0xccc2df462d8872 0x2104274853c918f 0xda61b4847e91d7))))))))) (q (q (q (q (q (q (q (q (w 0x11fa476c05301c9 0x36c1d448ef8822 0x23e62c985ae91ef 0x23f60ec81db0b95) (w 0x16c2480c5eb1159 0x9cc47c49038372 0xe00180a2920b 0x12d2051c4690f2d)) (q (w 0x106a017c02d005e 0x199448f86cf012e 0x165c2e6441b9246 0x14c185490d853e) (w 0x11f419e85c8922b 0xa7c15e491d888e 0x249e1ae830a924b 0x20604b80810751))) (q (q (w 0x662481c1bb1205 0xf624a0c0e70cb2 0x10f41ec49458182 0x1cda4a3c0c105be) (w 0x172a4a8c7850446 0x148445649578b2e 0x217410d82cc92b7 0x25862fc82af028a)) (q (w 0x199a492c2731249 0xc324b1c1f703fa 0x19f41524965914e 0x259e3ed88e48cfb) (w 0x12d2454c8a908fd 0x2434428496982fa 0x257434482bc921b 0x25b64af80e692d7)))) (q (q (q (w 0x1732419c833057d 0x88c498496f9002 0x24c628485c88447 0x130c25f81ed0365) (w 0x16fc27d856b0b3a 0x147c26249718b86 0x25ce1678308898b 0x21724bac58f1171)) (q (w 0x110435249778566 0x11044914979888e 0x11a43d1497b888e 0xe5c1f083b492fb) (w 0x1184233831692ff 0x260e2f488409303 0x179a32cc65901c9 0x1f0423e498586a2))) (q (q (w 0x1e1a4c4c0e7130f 0x259423b498b8822 0x13b449d82c092cb 0x7b40c5493b84f6) (w 0xeb24c6c4c3097e 0x195c0cb498f905a 0x2b605683b68caf 0x264623d882d0751)) (q (w 0x260a4c9c1f10a5d 0x20c423d48c7918e 0x265e1cf800a932b 0x266623d881f0b91) (w 0x1ca4cdc58f0b91 0xac42ef499d8386 0x87410988150366 0x1e60338078933f))))) (q (q (q (q (w 0xacc2ef49a18426 0x267c2aa49a38a46 0x15e42f8858a933f 0xfe61fc8576934b) (w 0xf5a4d3c34b0a61 0xce425849a985be 0x804160433d867a 0x26ae22f83d68403)) (q (w 0x29e25f80a70981 0x16b24d6c5790b8a 0xd4417c49af84f2 0x26ce1b584769363) (w 0x26d609b836d08f9 0x26de285858f100d 0x4ac09481ef00e1 0x4a621e83c080e3))) (q (q (w 0xbe24dcc42b0775 0x34441c4035806a 0x13a4255483987ce 0xce01988049377) (w 0x201623d881d0785 0x63240ec55b1171 0x63601e81ed097a 0x1ee225ec5ef0ded)) (q (w 0xd3c17c49bd8faa 0x15f41cf83dd07b6 0x143417184b0937f 0x270e28585ce9383) (w 0x27162a2893f08fd 0x1ee2474c8e90b61 0x5c4252476f8ede 0x12841dc49c789ee)))) (q (q (q (w 0x12fc02e84c09393 0x272e24d84a480bb 0x273626b849b0945 0xf724e7c2cf09d2) (w 0x126c02e49d1872e 0x17224e9c57b09ae 0x31430e49d58a22 0xc3c35389d78186)) (q (w 0x9a41a246a79246 0x20043ea851105c2 0xd1641484b084d3 0x1b0c414c84b0a79) (w 0x15e4392484b8a16 0x276e2fa85e093b3 0x1a7e3ea886d0d3d 0x170a4eec6990615))) (q (q (w 0x13c35449df8856 0x23d43ee85b08d53 0xb023eec41309d6 0x278613d89039206) (w 0xed24f1c49b0aed 0x16fa4f2c3b30046 0x14244e949e78522 0x27ae29185e293d3)) (q (w 0x27b62f181f3025d 0x180c4f7c37f0925 0xe5c1f187fc93e3 0x1ff6109807287c7) (w 0x178a1e8c45307a1 0x1ada4f9c52108b2 0x160c1ee49f586da 0x279e2f789e693ef)))))) (q (q (q (q (q (w 0x178a4fcc45d0bc5 0x16f24fdc52108d6 0x27f62808599051e 0x15e42cc82b30e79) (w 0x17fc43c49ff8bfe 0x28063f480e090f3 0x280e1ed834f07b9 0x28162be83e107b5)) (q (w 0x47a500ca010789 0x17a44ec4a078266 0x1c3e1f5870e93b3 0x28261da832d076d) (w 0x12c2505c4651409 0x17cc2c54a0d8a12 0x136c2c54a0f8af2 0x135c0f04a118af6))) (q (q (w 0x285626b858a9427 0x162a50bc4290775 0xec1ed4a198af2 0x10c42484a1b87ae) (w 0x35417883d8943b 0xe5c1f08a1a85e3 0x218c16e4a1f8afa 0xf94303858a9443)) (q (w 0x13cc2524a238afa 0x289e2818176944b 0x1292514c1470921 0x12742c54a2b848e) (w 0x1c3c3fb89b90ad2 0x17744c985e08e1f 0x245a4c9c5790fef 0x15b450d49b9826e)))) (q (q (q (w 0x11742494a2d8aca 0x28c61cd83b4945f 0x178a519c1d30a0d 0x241a51ac3490696) (w 0xdbc2a2490784f6 0x10842024a378416 0x28ee1ce8a1a9473 0x173a51ec2070a89)) (q (w 0x2cc4bf4a3f9042 0xdf4031807c9483 0x291614b884e9487 0x291e2cc82970ffd) (w 0xf6a524c43d08f9 0xf6a525c39d08c2 0x180c4274a4d873a 0x13cc2f585ba949f))) (q (q (w 0x10ac1d94a518b32 0x295628486f694a7 0x5da4adc45912b5 0x9e415e4a578396) (w 0x9b6158826c94b3 0xf641ed82f5132d 0x79c29849978b06 0x147c107854e94b7)) (q (w 0x12fa52ec5c30516 0xfac2c54a5f8afe 0x128c0e486ba94c3 0x15ac532c4a514c7) (w 0x17f4279884f0b76 0x12d40ee817e94cf 0x163c4cc41dd8962 0x132c4e04a698822))))) (q (q (q (q (w 0xa4430285c29383 0x264050861c94d7 0x29be12f81b294db 0x29c62df85bb03a2) (w 0x91604382450461 0x26ae2c0839d1355 0x16f2067c0cf10b5 0x14ba42dc56b0522)) (q (w 0xa6a297c1f306ae 0x211214dc1ad0362 0x25ac0704a738cc2 0x1ec085807692d7) (w 0x20ee41d83c28217 0xb72026c04d01cd 0x166443c4a7582ea 0x29e60b8873294ef))) (q (q (w 0x29ee28d857f0ded 0x1b0a53ec32f05b9 0x11142e44a7f887a 0x10443fd4a818b1e) (w 0x2a161b6847e9507 0xbda262c1850989 0x2a262608a8786a2 0xda2545c51b1359)) (q (w 0xebc4e64369881e 0xee62b683b8951b 0x213a35ac20d0d69 0xd2424b4a8f8872) (w 0x2a2e26d8a8a8693 0x1c42548c4e10b15 0xd2c2994a938822 0x16ea54ac54f0aae)))) (q (q (q (w 0x10ec4a54a978876 0x15ac2e184a50946 0xde42ab4a998ffe 0x2344674a9b89f2) (w 0xcd451948cf84d6 0x28161cb8a049467 0x29ea4fec5ef13f9 0x15ec02e4a7b8bd6)) (q (w 0x282e1cb8a0a80bb 0x291a4edc57913b5 0x13742624a478bd6 0x26fe00489be898b) (w 0x24ea463c599118d 0x112c134493b8406 0x297626e8a5c84d3 0xe1e1c48311070d))) (q (q (w 0x299a1c4c5e9118d 0xd7c13448c789c2 0xcb4198811a84d3 0x29b405483a694cf) (w 0xd941ae80450d62 0x2a605083050612 0x2a76204840f061d 0x2722522c4331489)) (q (w 0x16fc2e189430ada 0x272605d82970872 0x27ba54fc5ed1159 0x219411f49ef8bee) (w 0x16f4203826f0752 0x109c42a48658b76 0x13cc54c4aa18b36 0xcb44a54a998bfa))))))) (q (q (q (q (q (q (w 0xf12552c4a51547 0x2a9e17283950186 0x2aa607087e90f8d 0xf0a555c2e50961) (w 0xb941e24aad8186 0x105419183a6955f 0x59a558c7db1056 0x174c2bb4ab3836e)) (q (w 0xd2424845d78bae 0x2ad62f488ac8693 0x2ade1bc84310925 0x1cf24eac55b13a9) (w 0x6ec278473d855e 0x80255cc53d0a8a 0x73c5374201826a 0x212408b811903de))) (q (q (w 0x34c4cb41cf8256 0x173a0f7c00708ae 0x11242e446db8db6 0x112c42845958b2a) (w 0x89c3e84a6f8892 0xdec1ba83168fa3 0x2af628085ba9577 0xc7623e831d08f5)) (q (w 0x2afe2be85fd0b15 0x1d3e1f083ef0e9d 0x1d3c3cc83e90e99 0x187c326817e8e9f) (w 0x1e1c2bc8ab482ff 0xdac2a247998f12 0x10fc20489909583 0x15e42bd87b09587)))) (q (q (q (w 0xd741708304958b 0x474091811e958f 0x74c0e8811e8247 0x197c36584169593) (w 0x7440e382cc882f 0x1b2e30988448cbf 0x130a0d5c1ab0cf9 0x19f62c1818705ea)) (q (w 0x2116221843f1245 0x662565c2d10529 0xbdc26348b7916e 0x2b3e16e84aa959b) (w 0x38a568c58f0fc1 0x18fc0714ad3813e 0x2b5e276885095ab 0x1c2256cc5611555))) (q (q (w 0x15e42ef48d191a2 0xb941824adb8bea 0x2b7e01182dc95bb 0x12f2313c6270949) (w 0xe40c544bd8afe 0xec01b82b495c3 0x2bc052800a95c7 0x9c413b866895cb)) (q (w 0x20043e687b895cf 0x10444994ae98faa 0x2bb648f897a95d7 0x2bbe139827b10a1) (w 0x187a3b7c2e50edd 0x14c0cc4af18c8a 0xf7401a80f895e7 0x2bd604c86ca806b))))) (q (q (q (q (w 0x1dbe3ea886d0edd 0xb0257bc50f10a1 0x57411f4af9846a 0x1ee42af8aaa95f7) (w 0x1ca444d86e515fb 0x1bf257fc4451502 0x111423b46fd8412 0x1bea581c36b1603)) (q (w 0x25b41604b05813e 0x2c1e44f86c292db 0x1ca42af86e51555 0xb9428586c3160e) (w 0xb0444881989613 0x22604488f49123 0xaea585c26f0e21 0xbe2586cad11086))) (q (q (w 0x89c11b4b0f806e 0x111c28a85c89623 0x1bbe30c86ee9627 0x38a25ac7130969) (w 0x248a58ac0c3012e 0x2c5e48f84490896 0x18ca4abc29f12ad 0x14c18640818102)) (q (w 0x1f4612e87d09633 0x11ec23e840b10ed 0x164c13a85ac9637 0x2c7e2c786c2963b) (w 0x2c862a281bb0a79 0x106252cc13914b1 0xc84332c6650d9e 0xa8414f86668d9f)))) (q (q (q (w 0x2ac61c68ab09647 0x33a592c0b9043d 0x15642594b2780aa 0x2ca628586c30967) (w 0xa0630c86770501 0xeb230cc01b05b9 0x7042a3467785a6 0x2cb6050891e9657)) (q (w 0x2cbe02080c501c5 0x275c30e82ed0789 0xf0419f899a9663 0x11744f7433f8896) (w 0x6640eb81809667 0x10c418b4b35832a 0xc40ca4b378842 0x29163018a448063))) (q (q (w 0x65a59cc5930b59 0x38a559c1951566 0x49a17ec3c505fa 0xbf41d54b3b81fa) (w 0xa3442e42fd871a 0x1a04151428d92c2 0x14a415986f68d03 0x9cc59c485d8afe)) (q (w 0xb4c170829492c3 0x279e2cc89e6852b 0x2ce600780130331 0x8fa59ec1591665) (w 0x2bd259fc15f04ee 0x6ec0cc40a18142 0x165c12e85cc95eb 0x146c24d8a5e9683)))))) (q (q (q (q (q (w 0x2d0e148877a94bf 0x2d160ff81f90c3d 0x2d1e20a840d1245 0x16aa588c2751621) (w 0x2bec43f4b498aba 0x13cc527860304de 0xb4417382948c07 0xc60158030852b)) (q (w 0xf1401680290329 0x7452b40318062 0xb9c022830890ff 0x15fc2948a9e949f) (w 0x2d2e26a84a294af 0x151a5a6c50102ed 0x126c5a54b4f840e 0x59e0df81669697))) (q (q (w 0x1e120e0c1c109dd 0x12925a8c73713e2 0x2d4e271816909ee 0x138c0b484f70955) (w 0x2d5e382853e96ab 0x27aa5acc9a31105 0xacc0d949eb8566 0x2d76280884096b7)) (q (w 0x1db45afc09f0e91 0x2d8e01781dc96c3 0xf125b2c2790b61 0x157411b4b678056) (w 0x9c413b866696d3 0x2da65b485ae96d7 0x29c45b6c42f062d 0x2a7c39285290a4e)))) (q (q (q (w 0x2a7e2f685990afe 0xac42f1852f025d 0x2dbe44181b30afe 0x1dd24f6c2b313d9) (w 0xa2a3bac755013e 0x27b45b74b718566 0x17b4145881a96df 0x199419083aa96e7)) (q (w 0x118c23583168ccb 0x73e07d81ce96eb 0x137428d82170a9d 0x2de6287854496ef) (w 0xc3a52ec4f314b9 0x1bcc18e89d70672 0x111406d809d08fa 0x2df6041800a96f7))) (q (q (w 0x73a5bfc1510f01 0xb4c56540cb8196 0x12dc01680a0839f 0x172c29c82ba9597) (w 0x9e42d681491646 0xdcc24945398b1e 0x23f647e82ba9703 0x1dce17287730781)) (q (w 0x130a30dc61b0cf1 0xc2233cc4df1512 0x24fc2a24a898d36 0x2e1606283409707) (w 0x20c43e38b7b0781 0xeaa5bdc38d0d8e 0x17a440d4b87839e 0x1cce0b487329037))))) (q (q (q (q (w 0x9b25c4c51f0981 0x2a12136c1b3102a 0xb844ee4a858276 0x142c3de4b8b84d2) (w 0x13cc27184a48f7b 0x2e3628081b289c7 0x2c0a5c7c68f0e15 0x7d45814b91905a)) (q (w 0x2abc44e87e083eb 0x2b5656a86c8913b 0x129c252802314f9 0x2b5e2758ad694fb) (w 0xbdc0c28531097d 0xafa5c9c57b0cf2 0xabc4ed4b95971e 0x9a434c8ac693b7))) (q (q (w 0x14b629685e6972f 0xb725ccc2dd1165 0x128c252832702da 0x2e6e27285bb0ad6) (w 0x264a5cec94f0615 0xdd4459856b0936 0x28a25cfc5f306f6 0x2e8e2ff8ba18866)) (q (w 0xc5a4bbc9771105 0x24a45c44ba58842 0x15ac2ce8ba78366 0x23f615088fc9753) (w 0xc3a5d5c2df0781 0x2b5c4d74bad93ae 0xa8414f844b0fb6 0x2abc44e8b090d82)))) (q (q (q (w 0xb3c4dd489d8b1e 0x9e43ed8b05135e 0x1b24360867515f6 0x8e24ddc09f04f2) (w 0x21a417e47f18fe2 0x19ac33987d50c7a 0x2bee12c875885fb 0x13a41d58919135d)) (q (w 0x246625384a5059e 0x8fc3c1815d0936 0x9e41c682fd113a 0xbf6499840d0b1e) (w 0x247c58280491511 0x2c242258b47039e 0x10342c7827905ca 0x21a45c3489d9266))) (q (q (w 0x8fc335867304d2 0x1e0c24d891902ba 0xbf406180c5113a 0x1d245b08933081a) (w 0x239c13c8233071a 0x9643c282fd8b1e 0x181c2f9878909ca 0x2524070489d8f0e)) (q (w 0x2d8c2b082389513 0x1bec35e86e30cea 0x1f5c1824baf8756 0x227644e87808faf) (w 0x2bac5d8c2590e91 0x22763c388e7113a 0x142c172869f13b9 0x1054206885093bb)))))))) (q (q (q (q (q (q (q (w 0x1bbe37784ee9767 0x1ee244ec89d0ef5 0x22721eac36b07aa 0x273c29e489d84aa) (w 0x1ee42ac8344939f 0x11141a2cb0905ca 0x14245554bb58a16 0x2ee61bc82dc976f)) (q (w 0x25b2497c2b1125d 0x25b609a804f0416 0x20b61d4882d08ed 0x2eba5ddc379092d) (w 0x112c0e78b470c9a 0x2abc55383c1018a 0x27c0c7838d05ca 0x4a25d7c40d11ce))) (q (q (w 0x19e42618ae305be 0x15ec27383bd1712 0x1e0c24d89190336 0x9e449989bb175e) (w 0x27c2c784e7071a 0x9643a4877b11ce 0xb7c52f41298f12 0x246655783c50f06)) (q (w 0x4d42038b330e6d 0x18fc41580e10752 0xe3448c86c90d82 0x12643718aaa9233) (w 0x12943c18509160a 0x13dc5bb854f059e 0x220c10b8b5502d2 0x27c48c80c113da)))) (q (q (q (w 0x22742bc84e708ba 0x1dec473827911ce 0x1e1c0a381291762 0x1b8e12c87568253) (w 0x45a48cc45d1451 0x2aec01189bb81fe 0x2e7c1bd82dd003e 0x51c249896d0e6e)) (q (w 0xbf4203878908ba 0xe8c3c284e51266 0x9e404f80d9113a 0x2ec4094877b11ce) (w 0x139450c41298f0e 0xdee1f9875905fb 0x2ec444ecaeb0f01 0x1e1c3bd812911ce))) (q (q (w 0x139c26f87ac8253 0x19e62bd86789433 0xaea094c2550251 0x9dc0b246298c52) (w 0x6ca514c2390476 0x38a52fc215041a 0x31431b86c116ce 0xeac36783a8960b)) (q (w 0xd9c0248bac8d9f 0x1ae44a783050612 0x30c1c681cf0756 0x2d5610182c09667) (w 0x2af25b3c43316e5 0x2d740d94abd8b32 0x27b64f6892f0516 0x97612e81bd0501))))) (q (q (q (q (w 0xa0609485ff0f01 0xa040948445107d 0x8cc12c8b6096e7 0x225c0944b7791ce) (w 0x20ac1348b86912f 0xdac23e86d50da6 0x225c561c38d1586 0x4e455480c3018a)) (q (w 0xa045b98bb1013e 0x4a42f4878911ce 0xa0413f81288503 0xa06145897084ff) (w 0x162a1a2c50b0689 0xfcc3a9857b09be 0x225e23783bd176a 0x13c099843316a1))) (q (q (w 0x180a4b8c0e301c2 0xeac1d482cf080e 0xc5a301c8611056 0x1a7454d841f0a3a) (w 0x1cdc0a7822113e2 0xc14184835b009e 0x25c406183bf039e 0x180c31b869b160a)) (q (w 0x28643c187850f02 0x2ddc13f8129071a 0x2ec4224844b087a 0x20ac332469d91ce) (w 0xe3455787a50d82 0x7742b08a288ccb 0x1241a086470c9e 0x19d4436894f0612)))) (q (q (q (w 0xeac35e86b30d72 0x199406180c5039e 0xe3434e81dd85ca 0x2ddc2d388e7031e) (w 0x2ec4224844b0252 0x131421982808ccb 0x180c36083c105be 0x1e0c2bd87850f02)) (q (w 0x1e02140c38d1432 0xf0436087850c06 0xe34332828105ca 0x2ddc13f812911ce) (w 0x138c0ae88648503 0x162c2b2856709e6 0x1e14273825907e6 0x239c1c683bd0746))) (q (q (w 0x11bc0948b7704fe 0x1ec39b42818502 0xd5c0278133134e 0x67c0ce81850a62) (w 0x1c5c25f80e301c2 0x137c2bd82df077e 0x2ccc1e2419d8936 0x18fc3ea8b05033a)) (q (w 0xe3435e86b31056 0xe343c186cf0a6a 0x112422585c50b4e 0x4a45bb82811762) (w 0x112c2248bb103ba 0x169c473818f071a 0x3aa0cecb770252 0x19e439a81f10076)))))) (q (q (q (q (q (w 0x13fc0cd87170982 0xeac16789cd094e 0x137c2bd838d077a 0x53c09740eb8936) (w 0x116c1ab829d0e6e 0x14245c985cf146e 0xb7c38b84bf030e 0x1c143e383c10182)) (q (w 0x1acc35c87d51002 0x15ec26f849b01d6 0x6741a287810f06 0x1714094838d077a) (w 0x676140853516ee 0x9fc1d18259112d 0x7761c68281033a 0x2aa406180c51585))) (q (q (w 0x11140ee84c58272 0x6761408b77033a 0x29c40eec41f16d9 0x1664392852714ae) (w 0x1e243c087990f06 0x2d9a140cac50b4e 0x138e3c0878913fe 0xa02094c129033a)) (q (w 0xa063c4878108ba 0x3641f982fd0f11 0xe8c094846f1762 0x4a60ce827f077a) (w 0x29c20cec28b0b7d 0x1c9454f8a57083e 0x1d4c3a8845d0b32 0x9fe5628afb04b2)))) (q (q (q (w 0xbf604680fb0c41 0x107e29e893f08f9 0x1d6a310c93100b9 0x9543bd466582ba) (w 0x1d6e1f98a148d3b 0x1e961a783470925 0x14ac1aa83570569 0x7cc1ff871690cb)) (q (w 0x225e29881ed03e2 0x204a498c4d70f05 0x2e441d4481386da 0x1ffc3c2493f871a) (w 0x1d224b8c5651686 0x27fe3bd89f184ae 0x1c9250ac9fd0559 0x177e2cc85df06aa))) (q (q (w 0x263244bc865112d 0x1c145604a19950e 0xef41d1875a9453 0x11bc30089ff01b2) (w 0x295e09b804c8eb7 0x245e09b89170f82 0x5ec2cb868110ed 0x1b0c4e1859508ee)) (q (w 0x21b440086d51652 0xe341d486b31056 0xb322cbc50b088a 0x1674280822d101e) (w 0x165c20385bf0b86 0x27c0a28b43122e 0xe8c46e422d888a 0x180406c8597877a))))) (q (q (q (q (w 0x1d74116869108de 0x18043ad869d0f06 0x93c3b6468193fe 0x252a340c6810eb7) (w 0x231c4e684a5085e 0xfcc24d842f89e6 0x8cc06c83bd0746 0x180426d858b09b6)) (q (w 0x245e56a87c691bb 0x252e16f81790e2d 0x1f5416383c1032a 0x2d120cac66b0ce2) (w 0xb1e59a81990c9a 0x13a45a285090a81 0xbec2e1891f097e 0xf0420382d305be))) (q (q (w 0x1f5438587fb0756 0x1954329865d1056 0x8fc113826f058e 0x12b41c6819511ae) (w 0x245c06180c50936 0x2eaa0cac09f00a6 0x14359898d0faa 0x232416782dd0756)) (q (w 0x1e140ca815d094e 0x27c1c683a30936 0x269a0cac60111ba 0x124c38b84bf03da) (w 0x1fec1e2840705be 0x18dc31a882b0faa 0x27c2e2838d01c6 0xefc59945418936)))) (q (q (q (w 0x14c2a080c5077f 0x11241f9878516fe 0x162c0ca843d0896 0x180406c83bd0746) (w 0x1d7426b88dd013e 0x235c1138b44832b 0x150632e86750332 0x5745558499094d)) (q (w 0x247c3c285410a16 0x31406186030dce 0x1b0436282cf05a6 0xf043b989170d92) (w 0x14c172809f071a 0x237656a8aae8ee7 0x12dc2e887d10e25 0x1b9c396850b02be))) (q (q (w 0x1b1c34886750a82 0xf043b986c90d8a 0xb9442382d3123e 0x14c46e80c3018a) (w 0x73a2a0c38d013e 0x1a4622585d18892 0x31406188470a82 0x1e0c172805311ba)) (q (w 0x150604f838d0f02 0x1a043ad875d032a 0x1aea0cac9ff0d3a 0x1ffc25184a5051e) (w 0x8b43c2468189e6 0x8b429a8970845b 0x27fc34e87830eba 0x1d6c0ca857b0c02))))))) (q (q (q (q (q (q (w 0x6542bd8540845b 0x1a743ae89ff045a 0x8b60998494832b 0xc5a0cac1950eb5) (w 0x16642df838907ee 0xab439285df1686 0x654300878913fa 0xab42bc8788855b)) (q (w 0x16ea0cac77b032a 0x2d7444142ad89fe 0x150639282b30512 0x1bcc02083630835) (w 0x394402847d06d2 0x1b2431f809d071a 0x11143e387d50da6 0x5460a8849086c7))) (q (q (w 0x180412b846f0b2d 0xda63bd81950992 0x126c268842f0f09 0x13241d187810f06) (w 0xda412a824f0eba 0x133c3ae4369832a 0x1dec0ca825506d2 0x106e2bd878286d3)) (q (w 0x159c2b286810f09 0x133412a824f0c02 0x9543ae841b0992 0x6563bd8369032a) (w 0x129a1b4c06b0365 0x130a20dc4a3169a 0x14a425e40398072 0x1302142ca15050a)))) (q (q (q (w 0x252411f442f8a52 0x165e1108556897b 0x15fc0d98929085d 0x15fe27c8556885f) (w 0x6ca340c4270b7d 0x15ac2ce805d0a3e 0x13ec0d9469d89f6 0x1bce15881b28d77)) (q (w 0x1dce04f81391321 0x155a3e8c84310e5 0x2a944e648058386 0x1ffa439c4e10936) (w 0x13cc2b2856714ca 0xa2a2b3c4e10bfa 0x13cc2cc88411346 0x189c40284a48fff))) (q (q (w 0x189c0e184a4900b 0x8a411384b49083 0x1d8a25ac2390ac2 0x245e2e685c9053e) (w 0xf02158c2b116b5 0x1f545828b15162e 0x1af4359882b0c7e 0x138454c46b3871a)) (q (w 0x1ff603387fc9293 0x1ffe2fe87ff0f11 0xa2c08987fd0e6d 0xb943ff83010276) (w 0xfcc07b80f50f06 0x6541c683bd08de 0x17f4270858b080e 0x1e02089c3a31292))))) (q (q (q (q (w 0xadc089825b07e2 0x13cc4638873032a 0x17f42b384e10b16 0x9451041138746) (w 0x189c25184a50392 0xc0627984d50936 0x1b0441580a90df5 0x2432054c6c5129e)) (q (w 0x24b459f840f0812 0x15745894567888a 0x1a0a2b3c5670472 0x13544e54683967e) (w 0x4560e981148ffb 0x74e2b5858d0c41 0x29b432e87d50061 0x1ffe22d848c8c43))) (q (q (w 0xc632a86c10061 0x260a486c59d1719 0xacc44185010516 0x26462bc897193b2) (w 0xc5a4e1c4ff152d 0x142c5ab49cb88c6 0x225c4e949fd899a 0x14fc18f84f0912f)) (q (w 0x274c3c14a21947a 0x392532c5090a16 0x13340c04a878082 0x2c8c0de81910332) (w 0xb041a082a10c9e 0x196c06280dd057e 0x25c04e83630d1a 0x81c2d3813916f6)))) (q (q (q (w 0x18d20dec445032a 0x284c07387ad137a 0x1d541f9813900a6 0x27b21b1c46f077a) (w 0x3b429389c31396 0x135c0f089d301ea 0x9bc25a464f8b32 0xeac20382d30b7e)) (q (w 0x20ac3738b3f0ff6 0x1b2436086c50cea 0x1eb426782e50f72 0x1ed42cc83630c9e) (w 0xd8e1c681950746 0x12d609c80531311 0xb3c20d80051431 0x28f4380882b0756))) (q (q (w 0x135c24d89d30a12 0x13441c683bd0af6 0x1e0a327c19506d6 0xe3437f87d50f72) (w 0x13c433a8b3e8cb7 0x143420784090d92 0xe342d383d50f72 0x2dc437b49ed832a)) (q (w 0x27b456287b11306 0x151c2a284e90a12 0xdac103864f0cb6 0xd8e0ca836309a2) (w 0x2a722a2c85d0515 0xe945278ac714da 0x229441884770c9f 0x142451e87030e12)))))) (q (q (q (q (w 0x6541b584d113a6 0x1ee41d287d68cb7 0xdac1c683d505ca 0x101c46885468faf) (w 0x16644c185bf09d2 0x27642ef89ca91a3 0x270c468828b0566 0x1f5c56287b10b32)) (q (w 0x13441b582070cb6 0xd8e0ca83630f0a 0x196e21e89910f69 0x20ac15f84710ff5) (w 0x28f438587010d1e 0x2ad44ec8509053a 0x260e02281ce91a3 0x11c411a83a70332))) (q (q (w 0x197441582bf0576 0x28f438587010d1e 0x2ad44ec8509053a 0x189609c8624846b) (w 0x10f43c4857911a1 0x654103836b09a2 0x1e242bc823491a3 0xdac10388d10132)) (q (w 0x110c21f865b09a2 0x6541c68363087a 0xd8e2a285be846b 0x151618b828b0d01) (w 0x274c4e185270a52 0x89c428465b8b32 0x754101850d11a3 0xa2c2a3853d0472)))) (q (q (q (w 0x19d438284e904de 0x1b2436285bb0b7e 0x1f5c203840f0812 0x1d941ea87b90996) (w 0xdac2cc838d0cb6 0x10f44b8465b832a 0x1d9c3b585790cb6 0xfc412d4235846a)) (q (w 0x196e0ca82b71426 0x149c2cc89c30a89 0x135c24d89ad0a52 0x16fc48685c28a8b) (w 0x8d427147658516 0x12d61b584b4846b 0x225a271c3f31425 0xef450980ed01ea))) (q (q (w 0xe8c27185c5056e 0xd0a07ac195077a 0x75448b85670b1a 0x19d43968765167e) (w 0x1b1c203840f0812 0xb943dc892d0d92 0xd0e222838d0f5a 0x19d41348b3f10a1)) (q (w 0x13445da878289c7 0x3d41c681950686 0x1c1459f8a2081eb 0x81c35e86b90cea) (w 0xd1422584490d9e 0x159e3d383438a16 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3099287203109908037636),(23,13208337187768711176199),(24,125732122554547016065908743),(25,9076843046387410083975),(26,40878426359450087458638480498427609236),(28,74357498236005667501695111),(38,10330361346455935025169),(46,1071984270166999137),(56,67102983767830900373586054),(60,7674638264415596716172),(64,841827035181132523794230984708),(68,34155733486812333420478472),(70,12081062043),(72,14429888659),(80,3136185196506557620230),(81,1004420927289540672),(83,9076870068535266394238),(84,6957124014900281701947735657586729),(86,7969952822025031950483),(94,7674638263316085088398),(101,8191345248616261517459),(103,972861642084778119),(107,15385147558008749203476),(117,56497342179368456073687944397723443220),(122,348491185430740624951950765993583463178260),(129,1387176309222187028),(132,1445724208050700348),(133,7674638250120938897544),(135,10330415389651463372805),(136,29319919505397767626555414),(137,9335137967774550909013),(138,8744603462786767601812),(145,1004423675800354956),(148,761165517469425729),(152,13023964316573926596628),(164,14020088513050473570349),(166,1481701871268839432),(168,9445746397716005191873),(179,1315111018065862660),(181,108312969494662),(191,2140029502325107515398),(198,131404995559591),(202,139094060081216),(206,1153060609606779054),(213,567488191557648428),(222,5131764100649584568171952368459797),(224,1639371844329504829),(231,3320796782121629925382),(233,115461677083684204045934686),(238,139103322218702),(240,140753059504344),(247,1040455223477985427),(250,38387564173824881884545094),(256,11806208974138261053457),(271,990910679572709509),(273,9445818439365111021713),(278,9445746397715736690721),(282,5192923328736896792367893676990517),(288,1445708812874547232),(289,105564391800885),(290,12483715221),(302,4575080795294830805029),(305,9298023808193998979227),(308,1860056472676393039),(309,1108009767241474203),(310,1148521271220617388),(319,77380587269015177318367256),(320,1153060601284313184),(322,1148557008704118973),(324,139100905971886),(325,16980091054),(326,77380661402831873436557502),(330,3320805793169309999122),(333,1135012671898681519),(342,1153060609606779085),(344,17114325164),(346,76774980764684476340158606),(355,6003873048565607648433229665468422),(364,27808430103891370167140360),(376,999917878962151559),(382,619044376919506660841263366299),(384,77380587593332082232164520),(391,224306412503116),(398,1585320401457225760),(401,14020088513049064480837),(414,13208337187768711651407),(415,115465033918169381509677135),(416,222652312633348),(417,11602052046341262713411812926949211838845028737044),(418,38387564205356127059894354),(420,9445746396616225054880),(433,9445881522749269926108),(436,102266125279367),(445,633893007856174439569759911960),(448,8855482114753982767310),(449,1153056760108064921),(451,131956429430928),(452,140204712763580),(476,1130524467044843668),(479,153824911739261157243046005180645138137094),(485,29319845686869884097691656),(488,68010194893611054185111712),(489,1711498158918287452),(490,34155954870293305429254226),(492,999917878962077846),(495,3121521),(497,140202162692249),(508,9224480046622755741874),(511,628941247698974383220416757902),(523,3542193746401240399948),(525,76473118397796776538341508),(527,279807698323500492044639010848),(529,139103053717710),(535,77077581330138582339649705),(566,9076816018191838306482),(596,138004548583588),(601,13208422760010325221414),(602,34155733495837675690860564),(604,13614165527149926465544),(605,972895731307806868),(606,1265544484197007380),(610,2576145823432560145183944185421844),(625,39556493337033276364475438154781682924694528139284),(632,4575283472122610548780),(642,990910679572709510),(652,37783433282889047305846804),(662,77078245480477032680243375),(663,131957436235919),(667,11806208974137992675345),(668,8195039380925048233427537897201717),(669,34153925476212827893211156),(672,9445881522749001416885),(674,140754603188455),(678,12101573076292473503812),(691,172126895251275879226663181225224754651234555507580948),(698,34155733495849772264980502),(703,77380587593332631719747760),(714,1720444884026613847),(715,77380144848956864553361553),(730,3121473),(739,8762315419703491873508791253598240),(744,314465485176818754946649440262),(746,1157563659545469103),(747,9482775003198496850098),(751,9445881522749001294014),(753,1153061708313116862),(754,140753059373269),(769,1032518466214441774740079550484),(775,213856219611140),(776,999903581619536019),(777,216055242866692),(778,69823731201487537983512728),(779,1139529467275935891),(780,116561924366473),(781,288265014660677676),(782,224851335888900),(783,217707194990636),(784,589437689198110860719480934037938736758805),(785,10920940892388331929625),(786,34155733387751284633968660),(787,8707908162161353261224),(788,279807093712908628154984661040),(789,10920981424784978264089),(790,1139529467276443829),(792,3252503),(793,387322213545590788),(796,2941225),(798,3514649),(799,3547417),(801,3318049),(802,3252517),(804,3350821),(806,3252519),(807,6652887870845801870064245285396501),(808,3350823),(811,13023869716791220813832),(812,1337586683192983560),(813,633901773195614496980944478293),(814,3547433),(815,9445800424966601416864),(816,216060075294796),(817,2535603290470436149120139872378900),(818,102767254974353931615117332),(819,222105241501740),(820,224854020571180),(822,13208364209916567248966),(823,11400650838089163833364),(826,3547445),(827,1531274456545263621),(828,8523413693228685508742),(830,8560329705974398263431),(832,1153060609606770876),(833,762590711458210991978865393670),(839,3547457),(840,38386900045998382567800838),(842,3252549),(846,76473819441648115390406753),(847,124825649627337670324174870),(848,2941257),(850,222657145061452),(851,846779399948766841137961050116),(852,12101573076290661195793),(853,12987016787981905698841),(854,6493974569610130817105),(855,7047444454062500708488),(856,3136320334185749331972),(857,56660919401778962158211960870778503172),(858,7674633757517434462344),(859,31435650392705808942235656),(861,1139543212782207150),(863,2810153),(865,14093884496544566927454),(867,3514711),(869,108099036648620036),(871,841836706956646873289265365012),(872,12101573076292473487368),(877,314470926191642825358326612016),(878,15975348768584749056008),(880,990895284665188500),(881,138549807513624),(882,3449191),(883,3481959),(887,4132561606655657492524),(889,140200551760044),(891,9445881522749001547966),(892,33854018585810625662386222),(893,15384967400829514850324),(894,2576175538829796645145559643267089),(898,3481969),(899,9445746394417134698656),(902,9445872497403912134830),(903,77380587521268441148989588),(904,4612100396326377136148),(905,31131979875570177766735876),(907,15503769766),(908,1535784652907249672),(913,9076811514592278274246),(914,9445881522749001416894),(921,1139538264241578153),(922,1144046262788087982),(925,12953559214),(926,9445881521099733999809),(935,119302783664152),(941,1581108),(943,8117414164280978440340),(945,38387490413869084560539692),(946,140754468700334),(951,15237479035876493942822),(952,279807698323500495343442247728),(953,240188780772708477731258933273),(954,8855247886883912065045),(956,15200626083974682902576),(972,130856782905468),(978,9445746396615621009568),(988,1540287703718486098),(989,12618036870511105556559),(990,108203546882508916916019270),(991,9445746394413442785361),(992,2892057),(993,29319919527889374464344072),(994,1720444885033271358),(995,1540282755446382614),(996,779213455983067284),(997,114860497212369227316109380),(998,1720444882952806462),(999,28412966809682178847457288),(1000,1445725305683034163),(1001,9408812373322977894598),(1002,3383639),(1004,31133308234813112372609032),(1005,3416445),(1006,4612194978516762591264),(1007,923346238124015764),(1008,14093884496544566927422),(1009,1153061708313116883),(1010,1153060609606951132),(1011,1153060609002799323),(1012,2810137),(1013,1265563178176757782),(1014,123710025089228),(1015,9445746394416664912032),(1016,846844077627690166491336065044),(1017,117107988676740),(1018,9445746396066469306528),(1019,633902378359595187678180262094),(1020,140204713017564),(1021,1531274456680013844),(1022,132506990731428),(1023,9445746396616225063119),(1024,3383679),(1025,3137917),(1026,633898146602654644319360024744),(1027,309521886228302930912586989648),(1028,12101573076290526912520),(1029,141295566454848),(1030,1153060609405583580),(1031,12953575596),(1032,1148557007965921468),(1033,12101532540045590077457),(1034,140204578291884),(1035,13208364209916567281702),(1036,2576143351784017104486727181410367),(1037,140204712886460),(1038,37782510954696409440813088),(1039,3137889),(1040,1724931989905735712),(1041,1148557009711071448),(1042,3121461),(1043,9445881521099733917889),(1044,14130714927699797540944),(1045,3416405),(1046,29319919527918515348176916),(1047,29319919527919614859722784),(1048,3514721),(1049,38387453479834795660148768),(1050,19647332235247982129446932),(1051,3449173),(1052,1108009217821393049),(1053,115465033918161135642271766),(1054,1148541612990840974),(1055,17249050750),(1056,8707908162161353302184),(1057,3137857),(1058,1783478785128718412),(1059,31435207625806546081054728),(1060,999883789940473998),(1061,314473646385435442613838397520),(1062,111225861386506744800010288),(1063,1153060609002799292),(1064,3320765255823988736044),(1065,1720444885033402430),(1066,1153060609606779061),(1067,106115355779217),(1068,1441256888481480736),(1069,1153060608667312321),(1070,1153061709319823535),(1071,14832804046),(1072,3416373),(1073,1153060609002676412),(1074,76775608129641512021786774),(1075,29319845709414273399390228),(1076,3514709),(1077,1013428677844189334),(1078,3383655),(1079,1720444883154198590),(1080,9335052421375286984858),(1081,1085497268072325332),(1082,139103053660364),(1083,1837530776884428881),(1084,139104999973045),(1085,178676679950412),(1086,77380144848956864553394345),(1087,98967322140813),(1088,117111210000518),(1089,9445881518899099713708),(1090,37783433282875301464260644),(1091,9445881521099733065823),(1092,11806425149670160670752),(1093,127558517137613),(1094,1253428),(1095,426008),(1096,257511175429753319072771342344),(1097,16980336855),(1098,1387154318989631508),(1100,3023129),(1101,3449175),(1102,8264704341708907126809),(1103,1724930340168548422),(1104,1482776),(1105,12953329680),(1106,3449161),(1107,2892105),(1108,31435650392705809076453384),(1109,31435650401713008331194376),(1110,9445881522749001547998),(1111,1878069772278267964),(1112,1153061709319692478),(1113,9298240004618700030148),(1114,3449129),(1115,13614165527149926449160),(1116,37783433305411993916112928),(1117,37783433305410893599178784),(1118,140204712845505),(1119,12953575550),(1120,12618144956902162448454),(1121,2793801),(1122,140202498285778),(1123,1139543211641307304),(1124,1139538264241840292),(1125,16980353230),(1126,109413085282471),(1127,76776087812551869449273499),(1128,27203708975707367282163756),(1129,1724931989905834064),(1130,3121495),(1131,11363577184513824161817),(1132,38388006895679902000398401),(1133,9335160511064878760114),(1134,31133049957854441526951944),(1135,12987016787981905371153),(1136,12544222866021097775172),(1137,139104127500494),(1138,1711437685778513980),(1139,1384500),(1140,37782916796576829731733536),(1141,7464560636522284730386103480942672),(1142,1261030437799796758),(1143,12987070831176964505632),(1144,37783433354950489835978772),(1145,11879637126),(1146,1585329197751697440),(1147,102762089251004092925550615),(1148,1711436584052031547),(1149,37783433354935644281241632),(1150,115464222261428487545389103),(1151,1044959372659425413),(1152,9408979023553701462238),(1153,940931148534558564588571697184),(1154,1711436584052072507),(1155,14020088513050473668653),(1156,3514697),(1157,2695465),(1159,34155733387751284634075144),(1160,4132561614353581309996),(1161,1261037034869563397),(1162,12101532530699875459097),(1164,1153061707440685272),(1165,574472488588319747308102787092),(1166,115465402853049207104331808),(1167,218254266122244),(1168,12101532525202183102489),(1169,217709342736460),(1170,11806488233050628382752),(1171,12101532540046328512520),(1172,1040433780048076967),(1173,127556503052325),(1175,1148539963320828054),(1176,1908838),(1177,4612100396326712680473),(1178,12101573072442370629640),(1179,12101573072442370629657),(1180,12685058222),(1181,4612194975767178092576),(1182,15385147558010427047996),(1183,38387564173824881884569620),(1184,257506036793989633953746812936),(1185,77380587498732848476881044),(1186,999917878962077719),(1187,972895723387936791),(1188,139104395886780),(1189,15502729255),(1190,851279296895164548),(1191,3481929),(1192,106114751266832),(1193,8117414157133011886213),(1194,1481731012152557588),(1195,1720444884026400827),(1196,1265559329550417942),(1197,77380661434359820882550991),(1198,3449113),(1199,2629913),(1200,1711436585125814331),(1201,1819489987478298665),(1202,31435650401719606072344584),(1203,1878070871991222332),(1204,108202698242201285109817351),(1205,19647332235236435579551764),(1206,4169256927621164466193),(1207,1860056473280430142),(1209,1477288986652753928),(1210,38388006895683750760775712),(1211,9445881518900375175340),(1212,1824027674583752780),(1213,1783495277937418316),(1214,1004420928631717972),(1215,120960709206164),(1216,14967038156),(1217,27203967239140393892331529),(1218,77078245480477032680317118),(1219,1265564827913945120),(1220,29319919473846178935898120),(1221,138544975421525),(1222,74357498236005667501834374),(1223,1589821251701473300),(1225,77380661420845722727334094),(1226,1932097572764876832),(1227,8523395679932774531204),(1228,38387896273767753061204000),(1229,1720444885033402462),(1230,52292129844532700460974216),(1231,633902378211998715990989471889),(1232,8892267488468502978700),(1233,9445881521099734130863),(1234,140203907678424),(1235,1144046262788169902),(1236,9076798002144061571143),(1237,1148538315999994054),(1238,1148548762434330850),(1239,14020088513050138124341),(1240,131407076188294),(1241,1585329197751713884),(1242,1585320401456799761),(1243,314474553079800153585719410768),(1244,12987016787982039588881),(1245,990912325283381388),(1246,1860043277261791314),(1247,1035946675980648595),(1248,1612350795918622799),(1249,140754468946125),(1250,279807698175895011507852148768),(1251,1085495068713197741),(1252,140754468642997),(1254,15839584452),(1255,111229698309275175898185797),(1256,9076770979996407218326),(1257,15973802081),(1258,14093884491595489370191),(1259,1842020078028251140),(1261,140204511576257),(1262,314470925970277389025893597192),(1263,9445872506202488479932),(1264,114859759342597481028755488),(1265,1126035162276708530),(1266,990910679573217413),(1267,140204712886465),(1268,15503056993),(1269,1153061708514443439),(1271,77077913344508114605703313),(1272,1581080),(1273,9445881516150522241214),(1274,31435650392699209456427016),(1275,8523368657784919343254),(1276,1153061708313141438),(1277,1153061708514320574),(1278,128453054316015210472013865),(1279,524312),(1280,26297162157915840696205332),(1281,9076770979996205965462),(1282,122060220833942),(1283,990895282047778849),(1284,972894631594926228),(1285,1148536116775346326),(1286,13208945174268498165830),(1287,140203303641304),(1288,140753663484120),(1289,17181761752),(1290,140204712665279),(1291,8302007727800557535380),(1292,609138741206458775317888958598),(1293,9076798002144061571207),(1294,9445746397715736666272),(1295,122060220833927),(1297,132506722246871),(1298,1139543212446990500),(1299,8744680027829260558468),(1300,15680241429891131383856),(1301,1062977070576410805),(1302,1130525566757953671),(1303,9445881507354093682848),(1304,990910679572709523),(1305,138554573168781),(1306,1153061706366836926),(1307,13577312605488242237457),(1308,9224385468831423414426),(1309,9076798003793396162695),(1310,111225344864159681416273961),(1311,38387453493361538668937248),(1312,120960709206169),(1313,8892253978219376681096),(1314,139104395993269),(1315,140204713058485),(1316,1585389670891126816),(1317,1108005919353659542),(1318,9076798003793396162710),(1320,140204713058524),(1321,9335065929974743187652),(1322,9445881522749001154671),(1323,10330613552982870097937),(1324,96718677692073663508422681),(1325,1144046262788145329),(1326,9445872508951670259881),(1327,102266461036689),(1328,1153056760108163285),(1329,71335183664430754255143077),(1330,69826572574817),(1331,923346238124064922),(1332,38388006954232195318456352),(1333,1139543212715376833),(1334,1842018980395655174),(1335,38386900045993434027507756),(1336,9445872513898734149806),(1337,27203708975691422484283398),(1338,954875284410507429),(1339,140204712927413),(1340,1139538264241643693),(1341,1148557009375518910),(1342,1044959372592316565),(1343,14094316844858177626215),(1344,14093884498193632993367),(1345,12544348973408069525524),(1346,1585320401322909713),(1347,10330361346455935041543),(1348,1391629878721429524),(1349,140203907670242),(1350,1062976520485282005),(1351,1153060609002741948),(1352,140753999110360),(1353,4612122914324513988628),(1354,633902075796053850299794063534),(1358,1837521980522930254),(1360,140754468692149),(1361,121510263562405),(1363,1540287703248216083),(1365,13208364209916567371863),(1366,12617996332616565071891),(1367,1540287703248683030),(1368,15385147574503235821645),(1369,732948758678933967724783665156),(1371,9445818456959444689056),(1372,7464233777429770646554098381996108),(1373,123709689569425),(1374,1153061709319733421),(1375,1139543212446908631),(1376,13577312605488242499632),(1378,16576921702),(1380,1067474069577007252),(1381,59485184133954048143667947668662050837),(1382,609138438938087858917432672390),(1383,8707908154466382413956),(1384,14093884498193834369086),(1385,10330559516384411435016),(1386,1544748417559986184),(1387,37783101318059662709833774),(1388,13208364209916567281715),(1389,1148555359906439358),(1390,12101532543345400348740),(1391,116561924366485),(1392,95668787273879),(1393,76774980796219570276008071),(1394,10268876934),(1395,1842007985816510510),(1396,15237582618667923464254),(1397,4612122914324849532953),(1398,38386973868998523199995908),(1399,37782252628212986168188974),(1400,161082346160172),(1401,10920940892388331913241),(1402,89464532510089730620424200),(1403,279808000370424894123485380652),(1404,96716463884617087231197205),(1406,108211478923908868997890135),(1407,38388006954236044213231703),(1408,12987079838376689066064),(1409,12987079847173117673559),(1410,15348082927575582801927),(1411,314473646385412919117069566022),(1412,38387896287282400838008919),(1413,6973432260398871388180),(1414,314474553079777614144354091056),(1415,126457663250575),(1416,1387177408666705956),(1417,14093884496543895789647),(1420,12101532530699741241369),(1421,123323420671532149682978848),(1422,1711436585125765173),(1423,14093884498193834369118),(1424,13577312605488242360365),(1425,1819524072808636460),(1426,120960776315013),(1427,972861642084851847),(1429,111225344837124888237309997),(1430,14647097629632178044934),(1431,10330568516986596392967),(1432,1012738319093439253095324467204),(1433,153824911637841680979830740526115946921990),(1435,15101305038),(1436,10920940892388331790341),(1437,855786744276238478),(1438,1148550411231920273),(1439,11363487112520941248532),(1440,1720444882952626235),(1441,16980090944),(1443,1783494178157273166),(1444,1711436585126035507),(1445,132506990731460),(1447,111225344855152482161532969),(1449,132506319167657),(1450,11806425149670160703520),(1452,77380661420849022000414892),(1455,83568588398613),(1456,98966247743509),(1457,886453928013460644046087454743),(1458,14020088505352482988085),(1460,114859316620739711664037924),(1461,1819489987679658030),(1463,77380661375799826956157078),(1466,17114587340),(1468,111225344837137533896097839),(1470,83023128215684),(1471,12953329760),(1472,77380144799411771899764896),(1473,13023910283276955811888),(1474,14942254526617757040644),(1477,38387564205347330027282440),(1479,3023169),(1482,1661864000788758560),(1483,38387564205352828055183428),(1484,76171182117836391183908996),(1485,77380587570808036781596841),(1486,1914087021606387720),(1488,1153060607929073880),(1489,139103322226904),(1490,123709890871500),(1491,609139345669368582630597296297),(1492,626473529050466816413817733289),(1496,1384472),(1497,37782363340203724858834988),(1498,38387564205356127261220946),(1499,13208945174268498165847),(1500,8892344070006422151300),(1501,77380144799410672119685280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598891,get4 s2598891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d611a80f50f01 0x3d23b3c2dd0835 0x5e4315476b8cb6 0x1af416f865d0e2e) (w 0x14c26883ab108e 0x19ac22489bc8c57 0x1b343fd86830832 0xd0448f86b316d6)) (q (w 0x31406182d105a6 0x14c0ea88dd108e 0x1d543b284cf05ca 0x6542d3838d0f5a) (w 0x11240628b328833 0x1ace1a287828d07 0x38a366c4d1071a 0x20ac31f8b05077e))) (q (q (w 0x11241c686cf0d7a 0x169c02986cd0896 0x1d4a1dfc4d108de 0x106426883bf0686) (w 0x10cc1c681950b4e 0x1344359434388de 0x554248843d0f0a 0xe34219834307e2)) (q (w 0x3d611a80f50ed6 0xb9c3ea80a10f8d 0xe3458181f50da6 0x2302050c445013e) (w 0x29b45b582e70152 0x2e5c18786a503aa 0xe9420784090eca 0x6541c680a1080e)))) (q (q (q (w 0x8d43c2878109a2 0x7d632d80a981ea 0x1bfc4368acb0d3d 0x51c249835b147a) (w 0xb942858345087a 0x1dd43a984d10866 0xd0e04f8195071a 0x554248843d0d65)) (q (w 0x13441f8838d0866 0x2a40fa83430f0a 0x2a63ae823501ea 0xa5407ac0451269) (w 0x11dc221843f039e 0x2294418864f074e 0x1c0438187091056 0x2641b584d1071a))) (q (q (w 0xa7c15084e283eb 0x2b0436d870b0dfe 0xdac222820709a2 0x24fc207840913d2) (w 0x13445da8783032a 0x281c4a04235871a 0x16dc0ae801d0042 0x2734253841b0b72)) (q (w 0x1344029862b059e 0xa5624d84d7040e 0x200413485950d9d 0xe3438086ff1056) (w 0xfc36e86bc8687 0xb3c0ae807d0756 0x189c420815300c2 0x13a439f89cd094a))))) (q (q (q (q (w 0x28f429f8a3706b6 0x13442d3838d0686 0x126c26b8195040e 0x19940c94343846a) (w 0x1b24360865d1056 0xffc0f482b48327 0x3041a9834f0282 0xbdc0bc8193078a)) (q (w 0x12fc26082df007a 0xa543a883430a12 0xef42bd84d70936 0x81c26885e9056e) (w 0x6542ff883f046a 0xe3411a8567071a 0x134441f85ff0b4e 0x57c3104193832a))) (q (q (w 0x13c418786a30d32 0x103c204864f0a22 0x7d40508a3d0a8e 0x81c26885a7071a) (w 0x1de2050c19506d6 0x7a61af82690a22 0x1e140c980a10f01 0x286054883f0bfe)) (q (w 0x2daa054c4450989 0x2843ae419383f6 0x1b42050c1130eda 0x44e0078b391216) (w 0x189a0fac4330ec9 0x2bda11ac5b90532 0x57c11b42698a1a 0xa660578952852b)))) (q (q (q (w 0xe821a1c7d11069 0x2b32047c08f0802 0x1ae037806b03e6 0x1cf2037c5ed12b5) (w 0x24e413643a18bf6 0xefe26d869c84db 0x1aa200c52710c9 0xabc146406b83d6)) (q (w 0xa362658b0883d7 0x2e2a1a2c4cb0689 0x294065441986be 0x32e2fc81ea814b) (w 0x16fc11583f9062d 0x166414481b30712 0x26b429385290bd2 0x1e2426b849b14f2))) (q (q (w 0x26520f5c0a10af6 0xa262a0868d087a 0x18941f98a910f09 0xb941de83a308de) (w 0x15021fcc19501b2 0x15e41fc878108ba 0x8cc3c1888f0bd2 0x2840f5875d0f12)) (q (w 0x13840f0878283d7 0x39c31a87d50f72 0x1e041c684450272 0x6541de83a307e6) (w 0x14c52285fd01b2 0x1e1422284b487f3 0x12fa20dc1950f02 0x116c2958493068e)))))) (q (q (q (q (q (w 0x51c2e184ff062e 0xa5c550843303ea 0x15ec26b84b58936 0x1a0c46e44c58bfe) (w 0x13143c182e5068a 0x106c3c284d10832 0x2284029838d07f2 0x134426787ac87f3)) (q (w 0x7ac1fc875c8837 0x167435d41eb8142 0xfe614585bf0b86 0x1be03781dd14a1) (w 0x1bc3c284cb0501 0x13242c583f308de 0x1e242bc85e90252 0x3640ca83bd0746))) (q (q (w 0x2d64242887c80df 0x1d5452884f308ba 0xdec237827f0996 0x15e42cc85e90b16) (w 0xef41d182590eb2 0x7ac03781950252 0x39a037c1eb09ca 0x155a0eec135009e)) (q (w 0x13cc1fc8b9b041e 0x1dcc3c284070bfa 0xe341d184450152 0xdfc2cb40a9832a) (w 0x13cc31b81dd0e6e 0x1204097427f8c06 0xcc01d81f10d6a 0x19c33c87170982)))) (q (q (q (w 0x53c24d857b030a 0x18fc0ee873703ea 0x1e0c0f080eb0d7a 0x17fc13f87850996) (w 0xef43b680a90f02 0x65409485c5071a 0x7ac0378bb109ca 0xbf2033c1eb04a2)) (q (w 0x58c11d406f81fe 0x3ae1a182bc8153 0x1e243ae81bd0f09 0xa5c1d18948830b) (w 0x2843c08749030a 0x94c050418580ce 0x258c0c84185830a 0xa7414482be8323))) (q (q (w 0x1e1418b82070bbe 0x101c4e18aa10af2 0x4e42f4859910aa 0x291c05081950e92) (w 0x28412981850142 0xacc29641858eba 0x16407c41bd88d6 0x135c29389ac80b3)) (q (w 0x6143c041e18936 0x142c25a8782830b 0x66432e870b0a7e 0x1e14029820709a2) (w 0x13a424f87890eba 0x15942e1815d111e 0x21e452282971286 0x24c11985ff0866))))) (q (q (q (q (w 0x2840c28067032a 0x2860c280a114ee 0x1f820c2c5131065 0x17f450841958966) (w 0x9fe2bc882283d7 0x28412c8b6100cd 0x19a2033c0a104a2 0x40a050c20303f6)) (q (w 0x50408f41038572 0x126c53187fc8503 0x172448e88188513 0x1b7c397831d0f9a) (w 0x1fac07042fd8ab6 0x30c544823a863b 0x61433343438452 0x30c18e41859646))) (q (q (w 0x9dc0c2431d872a 0x29820c2c19304e2 0x2a341f9437b8bfe 0x12060f584f3118e) (w 0x4e4312894b0a75 0x11bc2408785040e 0x2984439449f877a 0x17f427988c70902)) (q (w 0x25ca240c4d70af6 0xdec3c044b385be 0x15ec033849f0efa 0x127e3a4875d09ae) (w 0x185a25acb8308f9 0x29843c044c58156 0x169c405857b0efa 0x144e3e080e089c7)))) (q (q (q (w 0x170c295859b11c5 0x2d0c21c87650b7e 0x138c4e9877b0c02 0x127c03384d70efa) (w 0x14b61428810893f 0xb6c47f80210775 0xb34108870c8a83 0xb1c113823a8423)) (q (w 0xaf40c982be858f 0x197416341939646 0x78c0d942c78cea 0x64c0c28b5483c7) (w 0x1b7c024868f0682 0x4e41b5847d1312 0x149c2118a70830b 0x15ec2d387990e4a))) (q (q (w 0xab22b3c7890b32 0x21742b38b75086a 0x16fa156c7890b32 0x10e452e43bf877e) (w 0x1db43bd81850f0a 0x30c06282ad088a 0x29ea156c0670efa 0xdac203878514e2)) (q (w 0x166421e847d08f6 0xbf221ac7890ace 0xf0c23e839306d6 0x10d217ec6df088a) (w 0x1b7c17e878910ba 0x38431a863f0faa 0x19c3be84ad055a 0x612156c77b0272))))))) (q (q (q (q (q (q (w 0x4e418e8785018a 0xbf20c2c789088a 0x38431a863f0faa 0x17a42fe8789030a) (w 0x1e043bd8139055a 0x61624f84ad0eda 0xdea156cb9d0c75 0x6143be857b09be)) (q (w 0x127c12a849f00ce 0xbf61018b22830b 0xc7624d816d11fd 0xbf615e82fd0581) (w 0x64c17e81a716d5 0x8e20d3c3410327 0x6145d842fd844e 0x15ec1bd4185893e))) (q (q (w 0x8fc0db82c08787 0x10e41b141b784ee 0x10d61f58a1286c7 0x10d224fc7c111e9) (w 0x10e40ce44358bfe 0x159e16b8316833b 0x26c06f8041034d 0x2e140724041812a)) (q (w 0x1a1431a80410326 0x69a020c0950136 0x25404d80c501b6 0x10c17387ce81bf) (w 0x165e1488a8e834f 0x183c190869305a9 0x17b60628a868b3b 0x1e020d3c0c5034d)))) (q (q (q (w 0x1e122fdc4df0786 0x17ec222883b14ca 0x11f2301c8010faa 0x1a34418861786d6) (w 0x1e1406fc0df088a 0x180c06d877b0f02 0xf0e26f83c304aa 0x1dec3c281390c2d)) (q (w 0xf0c36985fb088a 0x29721e1c255030a 0x1df421c83c30bfa 0x2be40cc43c380ce) (w 0x10d621a878089bf 0x1f5422289e91075 0x36c06f45fb9002 0x2c0c173859c81bf))) (q (q (w 0x14c26889370da2 0x17ea173c6d30d32 0x1d7409c804101be 0xf0c0c2877b0f0a) (w 0xf0c1de8481086a 0x16fc49881d28083 0xadc2568b430872 0x10d440084450c02)) (q (w 0x19c173875c81bf 0x26c21a80df0f0a 0xefc53540df812a 0x136c2718b430872) (w 0x10415b860101be 0x1df41e1818500ce 0x134458c404180ce 0x106020876c81bf))))) (q (q (q (q (w 0x137a0c2c59906c5 0x1e220e9c68f0cba 0x261c07242e78082 0xb9c2f4818486c7) (w 0x1e8c2f48544830b 0x1060208067030a 0x5626880150225 0x1d2020c0410e91)) (q (w 0x13844d2407580ca 0x61650a85de8227 0x18d443087d50fe1 0xa22173c0e10c6e) (w 0x157c1e0428989aa 0xf0e1cc8576877f 0x39a21ac5631181 0x12f407342ad855a))) (q (q (w 0x12f602787368903 0x159a0a6c14d0615 0x273428e83af0fce 0x7ae0f584f313a6) (w 0x27ea1d7c46b13d5 0x142457e44d5855e 0x62417984c689b7 0x15ac51544c78a56)) (q (w 0x13cc3f2884f118e 0x15b452944df89c2 0x15161b987fe89c7 0x1c3a1bdc56506f5) (w 0x138a2cec3eb0856 0x10ac4ef85bf093a 0x138e4e18316893b 0x10ac2df849d06f5)))) (q (q (q (w 0xebc379437b87d6 0x7dc15f43af93f6 0x84c0d941f78542 0xa342ad83448427) (w 0xd161b68742851b 0x1a4a023c04713ad 0xd94187449d8c1e 0x180e28585948bf7)) (q (w 0xc2c182801105a9 0x183c34a88448c1f 0x26c04a861c8c2f 0x18ae17289208c43) (w 0x2312327c14f0925 0xbb41e3465b8732 0xe545564665818a 0x314176869e8d07))) (q (q (w 0x1a762708abe8d27 0x26ba359c4d7097d 0x159c1d946b59006 0x1b3644a83a88d77) (w 0x1dc20f5c5fd03d5 0x2b02367c207099a 0xcec1df46db89a2 0x233425f433d867a)) (q (w 0x2e3c2a143bf8982 0x13ec14785c28a87 0x12940e58626851f 0x13ee1a383168397) (w 0xeb236ec4571741 0x18fc04e80e70022 0x1bce36a882b0dbe 0x2b7232dc4250cb5)))))) (q (q (q (q (q (w 0x9ec448470d8996 0x29ba387c13903fa 0x1aca392c27b04e6 0xa52359c57b0936) (w 0x13745d4429584fa 0x1cf6205830e89bb 0xea401480110d61 0x1d0e07080e7075a)) (q (w 0x1dae3bf80670ef9 0x1a123b8c4450519 0x135c253477392de 0x164c2c88ad68ef3) (w 0xaee13c82ba8b27 0x2c322bac2e50ae9 0x221c1e34799840e 0x14da34fc7d50d3e))) (q (q (w 0x11243dc47c7826a 0x117c18b47cd8726 0x13cc3fe47d188ca 0x105e19284168faf) (w 0xea23f3c0991659 0x10f44d447eb8722 0x1ff64188a488fe3 0x11da3ffcb951581)) (q (w 0x13ac3e54803931e 0x10b41dd47cb85a2 0x130450787349017 0x20462bd84d70e2e) (w 0x1242194c3290921 0x4d41604819883a 0x4d402648238416 0x1e963d282f6809b)))) (q (q (q (w 0xf9e1f380d110d5 0x1f2a41dc40d0b5d 0x2741a047cb882a 0x10b41d9483f812e) (w 0x12fc0f68530908f 0xf841db41ed8986 0x213e0298ad28987 0x1d7a42ac46913b5)) (q (w 0xfac423475f8392 0xfb61f6880a908f 0xf12226c44d1435 0x167c1e1480b8ab6) (w 0xe9c461870c90bb 0x17cc48c43a7871a 0x16c42da888890cb 0x15742b185188b6b))) (q (q (w 0x14da11ec66f047a 0x1f6c5b445198276 0x19640cc453790c2 0x19be209847e8cb3) (w 0x14c1b1486b86ca 0x21ce3048a9086c7 0x55c03e834d00e5 0x23d429b86d4869b)) (q (w 0x138427a84a290f3 0xdb4120851890fb 0xaee10382ba8483 0x446221835d0221) (w 0xe5c01280210985 0x159c21b83b28987 0x221e23385668a33 0xf741fb834f0acd))))) (q (q (q (q (w 0xfde2c18397132e 0x160c25f835507ad 0xd441aa83d89123 0xe601c898c86ab) (w 0x2b2214c4291775 0x50405240ad8736 0xe6e032899c814b 0x98e08b8263023d)) (q (w 0x123218dc31b05a9 0x1de21b9c3730c0e 0x11842b3448d8936 0x225621283b48ef3) (w 0x29a1f6c0b307d9 0x25d2053c49b158a 0xb5c50b4897888a 0x162c1f4825a9143))) (q (q (w 0xdf61be857e918b 0x3542bfc0d30015 0xd4c58748cd932e 0x24dc35084b686a7) (w 0x119c3bc46a1899e 0x23761b5853c8ef3 0x7fe26881ff0a8d 0x1acc260803d0f49)) (q (w 0x1ace2bd84d70936 0x12fc260803d11e5 0x23e04788ce807b 0x21c1ed83fd0aed) (w 0x22c2bb40838106 0xed41db83fb07ee 0x126c2c183970106 0x22e27a8b4a8107)))) (q (q (q (w 0xbe21fbc51308fd 0x247a1fdc9ab1476 0x29321fec0490086 0xb8c0e7451381a2) (w 0x1f8c3e9458385d2 0x264a1a3c34b068e 0x15e4509858b09c2 0x15f41f485128f4b)) (q (w 0xf841cb83d68a27 0x1eec42847e38afa 0x1a5634a860e919f 0x6162f785810309) (w 0x157c1eb82df0961 0x160448044b18716 0x2382471c52108ca 0xd7423b48e185a2))) (q (q (w 0x17e429948f3888e 0x27da299c5510aae 0x184407455185ea 0x22aa480c073025e) (w 0xf741ed82df087a 0x1fce05c87f29217 0x243650f8b7d1409 0xa8a48bca1f0fe5)) (q (w 0x77c5a0885104f6 0x19fc2c785cd1336 0x10944dd42a38d4a 0xc2c18d8308884b) (w 0xc6e2cf87f68613 0x178453881f11159 0x24344bf45cd8b32 0x19fe1cb83e113ca)))))))) (q (q (q (q (q (q (q (w 0x1cca486c3fd1245 0xb7248cc49b09b2 0x1da248ec01f0662 0xc9435246e38dc6) (w 0x16b42d7844b1646 0x1c842ca899b0b96 0x163c33586751002 0xce619c833c8b2b)) (q (w 0x71612f81c503c5 0x50c42b82a71675 0xf042af8b6283c7 0x97e43687d5078e) (w 0xa9e17b834f1309 0x129219ec24b14f9 0xe7446d434f94ea 0x149c42e83168ed3))) (q (q (w 0x1a41ba80768a4f 0x21762b384a286eb 0x289c24648db8a06 0x135c24d856710ba) (w 0xcd419889cc9243 0x76418f88508663 0x241416082bd0b62 0x2a8c3eb492d93c2)) (q (w 0x10ba3ebc4f31696 0x29a498c56b0b42 0xdfc32740a789ae 0x24d60ac89ee8c9f) (w 0x16342ac8a0d0bcd 0x1f140ef899a8bcf 0x4b607e812c927f 0xc7226ac5f909a9)))) (q (q (q (w 0x12b4053431d89b2 0x11862308512814f 0x167214cc1530531 0x17fc1bd44d98bfe) (w 0x11361ce844c86f7 0x13721a3c465068d 0xbbc44844dd8aca 0x1676267862a8a27)) (q (w 0x4422fcc49b1021 0x132c4ee411185c2 0xd0e04a83428c57 0x90201aca030069) (w 0x27c3bb42418276 0x197c25147778eae 0x2d9449585368cbf 0x9e43ed82cf074a))) (q (q (w 0x98c0e4811e9023 0x2b24131489190fe 0x9ec100492b9466 0x16441fa85ae8403) (w 0x10b41f5886487eb 0x2ae0558a309283 0x1c1a4a1c4e11445 0x2aea194c4570652)) (q (w 0x20623fac4970fea 0xd1c24a481988a2 0x252e216867e868f 0x135c24d85411241) (w 0xce01980ce92a7 0xe3455787e9109d 0xe344aa859c8fd3 0xc2624e830892ab))))) (q (q (q (q (w 0x28e224ec4cd1099 0xec1ff484d81fe 0xd4403581f105ee 0x145cc403b8e6a) (w 0x126c0f6898d0622 0x7c617b898c80d7 0xffe2cf84630bc1 0x98a231c1630c39)) (q (w 0x2734252891d02d2 0x2a4adc49b1256 0xe440e7496380aa 0x25be1d683a9071e) (w 0x1f0a4b8c4571199 0x11c07347c380a6 0x21dc337404781c2 0x2c6c221843f061e))) (q (q (w 0x21de222893e8cdf 0x23ba49fc2691555 0xb8449348ef8272 0x1c5c259848c924f) (w 0x65c579817902ba 0x5e602988a5116a 0x1fba109c21d0425 0xe2c1ed44b3828e)) (q (w 0x25c38947ef8182 0x7dc421887692e7 0x5860b0870e9087 0x1c3e36a855b115d) (w 0x1c0a153c2a71319 0x142451e887782f2 0x1344103836b13a6 0x4c0c0819092eb)))) (q (q (q (w 0x4e40238843124a 0x22aa000c0010ca2 0x20ba009c35d05c2 0x11f20c0c43f0726) (w 0x2bc02c419186ba 0x75c0ed84b680b3 0x11dc18f85aa815f 0x13b40ff41d78826)) (q (w 0x7fe209866083b7 0xc3216ac2d5060d 0x2d4c5d343078092 0xc6a18fc49b0b46) (w 0x11645c0431b862a 0xc86190832288b3 0x7ee42881fb1221 0x215c10c880f0259))) (q (q (w 0x8663de86c2825b 0x2a4a191c45f0635 0x13dc54a45a3813e 0xb0e161880f0556) (w 0x29a2a5c54b1081 0xa444a4451b8a36 0x18fc52b88a28ca3 0x1b0e04f8a830d7a)) (q (w 0xa92228c4511099 0x25841fe81d90cf6 0x2a040738a590582 0x200431e86870e42) (w 0x19ac33988610cea 0x4e413c8343047e 0x5dc3b682550ef6 0x57412580210a12)))))) (q (q (q (q (q (w 0x123402e84e9039a 0xec43bf8781139a 0x126c04985e507d6 0x3cc3a4858709ae) (w 0x2fc0048678854b 0x126c53e80210336 0xd0e15280f309ae 0x6b40048a19077d)) (q (w 0x15ec0108177017e 0xd0c53e84d70936 0xa9407984d70936 0x135c24d83bd067a) (w 0x4cc533433d854a 0x128c16782dd05b2 0x5dc4a68053039a 0x2143bd82550eba))) (q (q (w 0x10443b680bf15d6 0x29f43c0824b0042 0x1df419e877f07ca 0x24c0798749054a) (w 0x14c2042c4d70936 0x200a05fc6090bea 0x231c1b687870822 0x17642988a230f02)) (q (w 0x1f44cb8737087a 0x96c07780f101d2 0xc441968327017e 0xefc25182cf05ba) (w 0x5dc0d681c3039a 0x24c53e802110fe 0x284c26b849b0af6 0x29f449540e98efa)))) (q (q (q (w 0x120c24482f70cfe 0x53c1ba807d03da 0x1c8434788230e6e 0x17e44d78187033e) (w 0x15ec3c4860d0b1e 0x1e140d68bb11426 0x71c2748b531466 0x1e1c13c8169094a)) (q (w 0x1db426b849b0e66 0x3be12a877b04a2 0xdac1da840711d1 0x1df41cc89e3048a) (w 0x1e0418b813915d6 0x283c0f089ad0ba6 0x13a4197827901de 0x123425287870f0a))) (q (q (w 0x6bc0b4873316a6 0x284c26b849b0af6 0x1dec128876d1762 0xb5c28340ef84aa) (w 0x135c24d848d094a 0xdc085873681e3 0x19fc04982f712da 0x141c19583330776)) (q (w 0x1df413c87850942 0x3ce3b6878715d6 0x9ac43c84070809 0x1c5c079885d0732) (w 0x5740cd81a30342 0x2bac13c877d01e2 0x17643c087870272 0x784498842f135a))))) (q (q (q (q (w 0x126c2bd8a0f04fe 0x1db45d88a1309ae 0x3bc12a877b04a2 0x16543bf40f38f0a) (w 0x1754390867f120e 0x91411f89e30cea 0x10741cc83b50126 0x6c4284815d0f0a)) (q (w 0x15ec26b84c10e6a 0x18340cd87170936 0x9443b682791426 0x1e1c2c782550ef6) (w 0x8fa085c0f30f12 0x13a404989af104a 0x42c18b885d1142 0x1e1c30682790b1e))) (q (q (w 0x1dec128876d1426 0x574079878904aa 0x66c260871706a2 0x42e24d857b09ae) (w 0x1dfc33e84c50015 0x135c24d810b0082 0x42e18e825104b2 0x25fc00580870aed)) (q (w 0x1043bf867d072e 0x129407885b30b6e 0x126c2bd831d0216 0x94412c8a1309ae) (w 0x4841aa408781de 0x47c0468769062e 0xb74011801f023a 0x16e42db878100ba)))) (q (q (q (w 0xcbc28385ff0ed6 0x126c2bd848d094a 0x21c0778a1309ae 0x1ff4339401f84a2) (w 0x894046823b10e2 0x16cc2db83170aee 0x2622011c76d09fe 0x25b40278b6b12f2)) (q (w 0x247418c80770e6e 0xdac01184a305ba 0x4e40058381073e 0x17fc3b587810cfa) (w 0x9543bd8bb11426 0x9645b087890f0a 0x9443b680870efa 0x6840d1816d02ba))) (q (q (w 0x1cd40f981d506a2 0x66c26080f30e2e 0x126c2bd84d7003e 0x16544b8877e8047) (w 0x8fc33a8721120e 0x1e1c30682790b1e 0x66c26085090046 0x2d8400f815d02da)) (q (w 0x3cc3c480870efa 0x135c24d857b0f0a 0x9443b682591426 0x1dfa00fc2550ef6) (w 0x19ac17a88011502 0x89411782370016 0xc7c1cc87170aee 0x217418e815d0336))))))) (q (q (q (q (q (q (w 0x152428e877d094a 0x9e402e8aeb0a12 0x2e9c3c487870f02 0x7c2f885fd0c0e) (w 0x2ec43b6877b01de 0x126c2bd825104aa 0x3c200fca1309ae 0xd5c05e402382ee)) (q (w 0x21e0d689a70a62 0xccc20889530ef9 0x141c2d583110626 0x1cdc043862709d2) (w 0x1cb43ed88311372 0x163c2228a810e4e 0xb2416587850f12 0x36412d86090bea))) (q (q (w 0x14243c3801f1426 0x3be26b849b00ba 0x16d4199813304c5 0x189c2748a330a0e) (w 0x452078c76d04f2 0x5043e484a503a2 0x1044388809301e2 0x1db413c877d00de)) (q (w 0x1d743bd87850f0e 0x3ce46d831681e3 0x175c1188009054d 0x126c0d780f30732) (w 0x1502085c5db0ba6 0x189c01185070666 0x7842e980f10216 0x7c509857b0c1a)))) (q (q (q (w 0x95c26b849b00ba 0x1dfc3c080ef0e92 0x504212885c8217 0x14dc04984110efa) (w 0x5743938595047e 0x189c2528a81036a 0x152428e87890396 0x1dec13c810b0be2)) (q (w 0x1424077874904ae 0x135c24d878100ba 0x1db43bf801f1426 0x224425240ef8f0e) (w 0x55421680b31256 0xefc39a806a8217 0x181c26b849b0af6 0x46a08aca130be6))) (q (q (w 0x28cc2838333011e 0x4540d6829b0c4e 0x17cc12d81550216 0x15ec07786070c16) (w 0x7c50984d70936 0x3be123811e811f 0xccc197848d0496 0x47a085ca330a0e)) (q (w 0xb7208ac147123a 0x92c12381150862 0x126c25184a5004a 0x2b84200411589ae) (w 0x6b41df85f90a62 0x15ec0a381150216 0x93c00f84d70936 0x42e0478a130be6))))) (q (q (q (q (w 0x1d7408589750f01 0x1dec119888f003e 0x42e3c2808f049e 0x1b422d80390569) (w 0xe6418b82f3098e 0x2c9405583b50016 0x51c05d842d1142 0x15ec4ba87810be6)) (q (w 0x223c50984d70936 0x1d74127877b0466 0x23c3c2810b003e 0xed41cc885c80db) (w 0x1294203877d0496 0x152428e899914d2 0x111402e81390a12 0x181c3c487810b1e))) (q (q (w 0x223c3bd806d0be2 0x1dfc0478233049e 0x1e1c50984d70936 0xbd401c855080db) (w 0x159c05689208073 0x144c0058083062e 0x135c00f83970072 0x23fa01cc57b0936)) (q (w 0x135c24d80390986 0x1e040c585f88073 0x1e142838975035a 0x1294246832f0eba) (w 0x93c3bd84d70936 0x20e00f8233111e 0x181c2a4805d0f01 0x175a047c4d70936)))) (q (q (q (w 0x6bc1df85310462 0x23c2838083035a 0x12941978317073a 0xbbc0038a13091a) (w 0x126c26b8005131a 0x20e036801f0af6 0x104456085370e01 0x1dec3c0820704f2)) (q (w 0x1df43c380bf0bf2 0x1db40ae82ef0072 0x189c047878509a2 0x284c041817502e6) (w 0x634284806d0eba 0x126c26b8005131a 0x14fa056c01f0af6 0x1cdc1048051116e))) (q (q (w 0x2b40f381f300ee 0x7400c815d0a12 0x1d743c284d109d2 0x284c04785070656) (w 0x135c00f81730c4e 0x6604181750936 0xa6c1038a0711f5 0x1e042c7860b0ef6)) (q (w 0x6402e83bf014e 0x23c3c285070666 0x743b6862709d2 0x20c0ba81730042) (w 0x284c26b849b0af6 0x663c3801f0eba 0x62400ec1ef0015 0x1741df84c10f02)))))) (q (q (q (q (q (w 0x1b426b849b0af6 0x2332010c019003e 0x8400c8a130bb2 0xbd400e408380da) (w 0xadc041806b0c1a 0xe450984d70af6 0x7c03685350032 0x1d2443b8ac0803b)) (q (w 0x1dec30582570f02 0x842848a13003a 0x7600f875d09a2 0x1cd448d81ad02ed) (w 0x1ac5b084110b1e 0x93c12b87810f12 0x81c3bd860b0bea 0x126c2bd8535003a))) (q (q (w 0x1e1c3ae8a1309ae 0x1b401c877d003e 0x233200ec0210032 0x92c123806b8246) (w 0x1aa041c0d904b6 0x223c11980e90512 0x247416e832d0106 0x18242a484a3094a)) (q (w 0x64010801d0f0a 0x135c24d806d0072 0xa0200cc01f1426 0xd5418b83310876) (w 0x34423080e9046a 0x25d444787490466 0x126c02e83a30ed6 0x17f43c2801f0eba)))) (q (q (q (w 0x18043bd85ff0f02 0x7626b80191426 0xec4c680b30065 0x13441b584b50266) (w 0x126c02e857b0e92 0x299400f875d040e 0x18043bd85fd0f0a 0x1df401c877f088a)) (q (w 0x284c2ff8781003a 0x135c00c827f0f12 0x1e143bd878112ea 0x642fe86010bfe) (w 0x66509801f0eba 0x94400ec9750eb9 0x1040f587850e92 0x641f783e10efe))) (q (q (w 0x7c127877a803f 0xfbc1f0877f0082 0x8c43b4401f8032 0x185439a83170362) (w 0x1d9c0038005131a 0x189a003c76b0936 0xc4427f8531035a 0x21d2003c49b000e)) (q (w 0x78429682850712 0x8418080068043 0x15ec3008255049e 0x135c24d805d08de) (w 0x6400f876b07d2 0x13743eb87e4800f 0x14ac3b240219232 0xce26b849b00ba))))) (q (q (q (q (w 0x24a443883cd0e2d 0x1da41ce8261011a 0x16fc2dd84ff062e 0x246400c849b0af6) (w 0x9bc4b687368073 0x13fc0d185c300ee 0xc5c0f983311192 0x16642cd853114b6)) (q (w 0x11bc01983810072 0x1dec5b0849b00ba 0x1df400c83e90e92 0x15ec46280210f0a) (w 0x7c003876b09ae 0xe619b83168067 0x20ac3a184270876 0x1b7c36a82d10c7e))) (q (q (w 0xcc20388f510ce 0x2314010878506d6 0x2d8409c84d70af6 0xfa43a480070ef6) (w 0x7c3be80190ed6 0x1e12010c0190b0e 0x1d242fe8251003a 0x6400f876b07d2)) (q (w 0x7601080070ef6 0xce3bd89750f09 0x1d7401987d709bd 0x1c010801d04a2) (w 0x7c3b583e90e92 0xf943b540078032 0x64003878107d6 0x6cc49c86e0800f)))) (q (q (q (w 0x181c0a386b30a3e 0x135c12d89c7010a 0xf9400387870936 0x7600c878107e2) (w 0x2e9200fc03d0aa9 0xcb453a40218666 0x147401084a3094a 0x96c00e8485003e)) (q (w 0xfac1f884d70af6 0x126c3c086070032 0xccc28e8ba4803b 0x126c2428805003e) (w 0x4040ad81188043 0x13d40d983170506 0x945dc403b89ee 0xec25184a50aae))) (q (q (w 0x21428e851f0a96 0x181c24d824f0042 0x64003878707d6 0x7a01dc57b09ae) (w 0x8401d86b30916 0x15ec303801d049e 0x1e041f284d70936 0x5d4313401d8032)) (q (w 0x22cc28382dd094a 0x6b40c482f70622 0x126c1df84c1097e 0x56448e80ee803f) (w 0x13a439b84a3094a 0x5e4381853f146e 0x126c127877b040e 0x1e1426883f10e92))))))))) (q (q (q (q (q (q (q (q (w 0x7400f85090eba 0x135c3c083eb07ca 0x1e1c00c80850af6 0xc41634021800e) (w 0x5741d586bd1056 0xe3425184a5059e 0x100c29485a48063 0x47c037873b0506)) (q (w 0xc4519815b022e 0x843b68b6104b6 0x1df43bf849b095a 0x13441f8874900a6) (w 0x7400f875d0f0a 0x135c3c083eb07ca 0x1e1c00c80850af6 0x1f439b4021800e))) (q (q (w 0xb3c0e3801b1012 0x22cc28382dd129e 0x1fec51983330d72 0x1df43b68b610062) (w 0x1e14268874900a6 0xd3c251401b880e 0x1c0c29f84e90862 0x93c3bd820702f2)) (q (w 0x8424384850036 0xfc43a4849b095a 0x1d743c284d10efe 0xf9400e801f0a12) (w 0x1c00c878107d6 0x6200dc57b09ae 0x5644ad401d8b0e 0x25b43888737080e)))) (q (q (q (w 0x1db45b0877b04f2 0x1e141288255010a 0x1df4003878709ae 0x1e041f8874907d6) (w 0x266a00fc01b0032 0xb842258509113e 0x1bb40a386610d66 0x134c2038415081a)) (q (w 0x1db43bd81291266 0x2a2c12882550f12 0x63c00f85350c0e 0x1d243bf838d0036) (w 0xfac1f883e50efa 0x6424d84ad0f02 0x1dea00dc0070f0e 0x9545d8876d15d6))) (q (q (w 0x6c003878704a2 0x2bac3a4401f8efa 0xc62a182c08043 0x82c39b81431255) (w 0xdac4748031080e 0x1db413c81390f0a 0xc627487870ef6 0x1e242c786b51501)) (q (w 0x1dec27480311516 0x8da018c76d0f0e 0x1ca433a889b086a 0xffa01dca810e5e) (w 0x1e24217852704ca 0xb7c1a883170076 0x5740b4819b0e2e 0xc425184a505ae))))) (q (q (q (q (w 0x944042876d04f2 0x1dfc12a877b003a 0x7c1f783e10e92 0x1c3c380190af6) (w 0x126c00d805d0a12 0x22bc380401f89ae 0x3c436d84110b1a 0x9e412d83830efa)) (q (w 0x14242bd82b7040e 0x1d7426b849b00ba 0x6c3c2876d003e 0x642c380070f0e) (w 0x20542cf80f28063 0x3cc11883c28077 0x240028023035e 0x1c2bd803b03e2))) (q (q (w 0x7842e2851b003e 0x126c00d805d0a52 0xccc08b400989ae 0x210418b80fd1466) (w 0x22fc16683ff10ae 0x1af431f8a570e6e 0x1b0c2d18a8304de 0x1d24004877d16c2)) (q (w 0x1dfc018877b04ae 0x1d7426b849b0af6 0x146c0f0876d003e 0x2142c3801b0b8a) (w 0x2600387870032 0xccc1e4826b0239 0xaa42d086270bc2 0x281c4334023835e)))) (q (q (q (w 0x140c25182cf065a 0x15ec19880230366 0x135c24d805d0a52 0xc646183ac8047) (w 0x8c45982cf01be 0x10445b085a304de 0x23143a4877d06d6 0x21400483e907c2)) (q (w 0x135c24d857b0b0e 0x1db400f875d0032 0x6c2e2851b0f0a 0x1d22004c0070f0e) (w 0x6c00c83e90066 0x228a011c01f0eba 0x72408f8749136a 0x189c0e583ef0762))) (q (q (w 0x13a43be84a3094a 0x16bc2d684070822 0x16a426888dc8077 0x189c4028086807b) (w 0x4dc27487371082 0x26642d5835b0266 0x20c4222858f1602 0x2a0439387db0e5a)) (q (w 0x6ca020c7890a12 0x47c08c806104ce 0x26d439b88a30446 0x101c01e87850a3e) (w 0xec3a4826f0082 0x163c00f875d04ae 0x20c43958705088a 0x2a0439387db0e5a)))))) (q (q (q (q (q (w 0x135c24d805d0a12 0x21400d80090f12 0x1c3c38019003a 0x16bc208877c8077) (w 0x1dec12d82790706 0x1c9c3ed801d0076 0x174284857b1502 0x1db400f84d70936)) (q (w 0x243c4858f0036 0x14c200ec0070f0e 0xc4419380bf0aae 0x189c01281ad05ba) (w 0x198a01dc4a31082 0x1dec0ae803b09d2 0x10445b08aeb1236 0xfa41f087490efa))) (q (q (w 0x1e242c7801d0efe 0x1e1c00c876d0012 0x126c00d805d000e 0x93c004c01f09ae) (w 0xa1c07e87de803b 0x22c16782d90126 0x6cc115846d062e 0x8c28e851f138e)) (q (w 0x14c00e877b0272 0xfa41f087490efa 0x6c02e80190af6 0x7c3ae84d70936) (w 0x94c1f9401d8012 0x2400d846f0032 0x11144cc4023803a 0x4e40198a8b0f12)))) (q (q (q (w 0x1dec01183ef0e92 0x6c02e85090032 0x7c3ae84d70936 0x1d2200ec01d0efe) (w 0x1e1401183ef12ea 0x742c787890a36 0x1e1c00c824f0ef6 0x7c3ae801b000e)) (q (w 0x146c019401d8012 0x1d7400d85c5049e 0xfbc3a48009003e 0x273c36840238032) (w 0x174284836b09a2 0xc3a019c4d70936 0xd7400186a50002 0x1dec09c847d01ce))) (q (q (w 0x14740f88027049e 0x20c434180330f0a 0x197444d88a50e0a 0x1cac396868f0c7e) (w 0x2a04222872f0e52 0x1dfc02980230f12 0x1df41f783e10e92 0x74208840b0826)) (q (w 0x1e1c00c857b095a 0x6c02e8509000e 0x7c3ae84d70936 0x24f2000c0090466) (w 0x2bac3cf40039022 0x26ba003c7550f66 0x25e40c940098aba 0x204c0e986a28033))))) (q (q (q (q (w 0x19a200dc0510276 0x2411c401d84f6 0x7e21c897e8013 0x3041b187f10299) (w 0x1e1a011c0531216 0x258a019c0671506 0xeca01dc0f900b2 0x240a01ec39707c2)) (q (w 0x18dc31e87db0d1a 0xc388404184f6 0x1242001c41104f2 0x225202ec155166e) (w 0x17a42e6406b8732 0x1be21e87e280db 0x1e3203bc1590fe9 0x25ba03ec78f07ca))) (q (q (w 0x9c441a40839056 0x21e21e8a04810b 0x22e072809507f9 0x23652b87c111bd) (w 0x23e3c582550ec1 0xf6a053c42d0155 0x162a056c39f01a6 0x208c39b40bf8bfe)) (q (w 0x15f439140e58f0a 0x3be193855681d3 0xc6a078c4e114c1 0x3ce0008579089e) (w 0x183a07cc8d3163d 0x10dc01e410189d6 0x4563bc867e8217 0x184208cc2db0975)))) (q (q (q (w 0x514157846901a6 0x47e04f8742823b 0x97a090c3f51259 0x2ec3b6412385ca) (w 0x4a622983728177 0x25da078c57901e1 0x2cc504414f88d2 0x5a6553890c82b3)) (q (w 0x6420b6c40b0301 0x76446741738886 0x29641608563044e 0x1a3411c81b70816) (w 0x18f443080d70faa 0x4e413c86370c6a 0x2c6058876c82f3 0x35a0c0c2790e21))) (q (q (w 0x61e31b81790826 0x62618a845f07f5 0x20ba069c0d31101 0x5e4073418b903a) (w 0x229416a41798272 0xc3c1ae81730dae 0x6dc468823882e7 0x63615e82c103b2)) (q (w 0x6462c8840b1171 0x27ea0cdc3f30225 0x714093419f8be2 0x18141474107820e) (w 0x68e149876c8343 0x1db20b7c16f0ed9 0x2dc3b641af849a 0x6c6124876c816f))))))) (q (q (q (q (q (q (w 0x1db20dac22b0ed9 0x5c43b641b7850e 0x5d60ba876c82e3 0x1db20bbc23302ed) (w 0x18b43b641c3852e 0x246048876c838f 0x1db20e4c9c90ed9 0x8cc3ba41cb84da)) (q (w 0x766119877683a3 0x24aa0f0c9c70ed9 0xc9c25541eb8466 0x2a20f6c4f50aae) (w 0x1a3c00c40a98136 0x6d40db81ae83df 0x76139801c836b 0x59e2768af102cd))) (q (q (w 0x6de22784211269 0x2205ac0b5043d 0x2ada004c8610fb6 0x19c3c341f1828e) (w 0x7ce22a834680cf 0x82e430882b0d99 0x13ba10fc15f15e9 0x9e42d789af064a)) (q (w 0x232c0de828a844b 0x6f62cc85bb0b7a 0x153a115c50b1479 0x2de20e2c6f7038a) (w 0x5c4255422f83f2 0x226452b423189ee 0x82610483710a8e 0x1882119c4f10a8d)))) (q (q (q (w 0x19bc023c0470bda 0x21b433683c0846b 0x110c28682eb0faa 0x9162fb89f2846f) (w 0x6ba015c02b0c39 0x6ba0b7c1a302de 0x108c35d417182e2 0x91e1b58a3e835f)) (q (w 0x19d42ca87210291 0x15e403642498b1e 0x91e09c824680db 0xbe2125c09f03b9) (w 0x15f41f280e9089a 0x93644c8a3681d3 0x3a6000831501d1 0x2522127c7e712dd))) (q (q (w 0x9e409041c38386 0x29fc25841218676 0x5da128c50b0ab6 0x652129c0630736) (w 0x656285886d1002 0xaa12dc5911075 0x3e1868305001e 0x1e4a015c98b0ef9)) (q (w 0x654329425f800e 0x12d40f7870a832b 0x18ea130c207147a 0x14ec07384af1452) (w 0x81c26680530c4a 0xffc27142638272 0x17a42bc85990bbe 0x99e41485ca84cb))))) (q (q (q (q (w 0x1d72135c36b0689 0x3344df425584aa 0x1d72066c3e90002 0x7f4334426d89ca) (w 0x2b9c15e82c1053e 0x4e439f41f783ee 0x4ec3a841fd8e62 0x78c4804271826a)) (q (w 0xa64005805500ca 0x78e05281530522 0x212409781050d5d 0x2b8c01b803b00aa) (w 0x1b41ec80590016 0x294068815307d2 0x1aba01bc0d103c6 0x45c1458ae500aa))) (q (q (w 0x18c0a981250236 0x94c25485c0814b 0x1cc00280b1020e 0x1d4193832b00ca) (w 0x1d602a806302a6 0x297c03a83e9019d 0x194039812701fa 0x18c068815300aa)) (q (w 0x224c2338317014a 0x54c1f4805880cb 0x3ec005405981a2 0x194572811700b2) (w 0x119c18b806302a6 0x1dac01bc0371126 0xfbc3b540598166 0x15402c80cf006e)))) (q (q (q (w 0x2cc1f7850480ab 0xde01b80550ed6 0x3c202ac69b0b39 0xfd40c840598bee) (w 0x196302859680c7 0x3ca039c5fd0391 0x119c17840758be6 0x2c613881fc814b)) (q (w 0xc8a067c8d900cd 0x17dc22c40f18b02 0x4162c0818881e7 0x19a083c0011325) (w 0x16040a741179562 0x496266822e8237 0x4a093c1450259 0x9e400440138886))) (q (q (w 0x4b62c788fc8013 0x7120a7c1530075 0x6ec0fd41898bd6 0x6e102801a8377) (w 0x1d720e2c2590eb9 0x8543ae41e389ce 0x7f610b875c83f7 0x1d7210ac2210eb9)) (q (w 0x8343ae420f841e 0x16e02d875c841b 0x1d7202bc0570eb9 0x239c3ae41838306) (w 0x6960d2875c842f 0x90a0bbc18f02ed 0x9e40c3418f831e 0x129c0e68176830f)))))) (q (q (q (q (q (w 0x73644681c50946 0x2de2b780b702dd 0x5be41f87eb0681 0x8862cd82910d01) (w 0x11fc23e84471539 0x1cb43748218845f 0x94e2088b648487 0xc22094c3e50251)) (q (w 0x188c0cc817d002e 0xb9444d88b5154e 0x5e452859d00a6 0x86203cc20d00f1) (w 0x177212cc43d05be 0x11a4068810706aa 0x146418b42718af2 0x40828a0b04ff))) (q (q (w 0x119413f4281872e 0x34c25d427f872e 0x15e413f8a1b122e 0xa041cb8001020a) (w 0x1be16f806e81a7 0x42e4c082d70215 0x9fe1ec8353025d 0x7c26280b90015)) (q (w 0x13340ca8196803f 0xda40054195840e 0x4ac09780fb01fa 0x3f62f385ae81f7) (w 0xc3a095c27505f9 0x2b5c2758b1108c6 0xa8428b88528503 0xbb44ac8b2e8507)))) (q (q (q (w 0x11143324285818a 0x960128176850f 0x1a9a144c429062d 0x1ee42b183930152) (w 0x206422d8316851f 0x286050830e8527 0xf5a0dcc1b91655 0x178c2b68a2d1362)) (q (w 0x1bc214bc5810bc2 0x270214cc1650c8a 0x13e418b429b8abe 0xa6411242a59126) (w 0x9141ff8316844b 0x1a418b42458bee 0xa9e27b8ace8533 0x96c49184eb0b61))) (q (q (w 0x21b407e42a9968e 0x3c427140fd8fb6 0x3c62f78599030a 0x3d2010c0210f01) (w 0x68c0b840f585d2 0x28740f9831682e3 0x68e59c8676830b 0x221215ac27511f1)) (q (w 0x249c14742c784f2 0x7ec05e42c980a6 0x1774034834b0562 0x2a05ec7f70bc2) (w 0x2c7202bc05700b6 0x1ea02dc1a91222 0x1ee0a18a430532 0x290c03d8377062d))))) (q (q (q (q (w 0xdc39b407b842a 0x40c2e740378f0e 0xdac11541038b92 0x11c40fb8a9c8353) (w 0x7dc18741fb888e 0x7de220836508e6 0x85618289830615 0x8ea115c2950ddd)) (q (w 0x21212ec23904ba 0x270c3e84085844e 0x89e03685e90b32 0x1e1c14ac4070f12) (w 0x144412342998822 0x20c41214247888e 0x19a422382e3045e 0x80e1b582030142))) (q (q (w 0x80c2e381ef0969 0xa8414f836b0a16 0x39c17f80ae83df 0x1ca4428863f0dca) (w 0x20cc2e7835d0e5e 0x3ac13b8763147e 0x1d62057c139010a 0xac407d40eb838a)) (q (w 0x1ffa07dc05f00c2 0x43c180a10a16 0x21609c8247010a 0x7bc050c0010f05) (w 0x21604f8139010a 0x2140f7c1c50e91 0x1e1414c8409081e 0x238c15287f8810b)))) (q (q (q (w 0x21b401780c88407 0x25ac34285610452 0x2dac31882bd106a 0x4e4057897912f6) (w 0x218c01c8850815f 0x12f201cc26f04ee 0xd7418b898906fa 0x1ea064c337088e)) (q (w 0x39c39b803f0286 0x1a340c6403f83ba 0xfc31b863d10c2 0xa7c44980390192) (w 0x2d7c09c8789015e 0x80c1de87830e92 0xfa41fc81d5041e 0x40f18abf0bfa))) (q (q (w 0x2142078409080e 0x1ee44583168073 0x155c2a7856b0a4a 0x13cc3f28893010b) (w 0x17f41fc80af841e 0x89c3da40c98992 0x7560e28752831b 0x43c284cb0f05)) (q (w 0xe620380390192 0x1d32064c2270f45 0xe43be41dd838a 0x19fc44988868073) (w 0xe62038039007a 0x2afa101c4cb0ea5 0x22c4b5422f83c6 0x45608a803c8117)))))))) (q (q (q (q (q (q (w 0x45201ec7790079 0x91e0158243880e 0xadc0c740398072 0xaa152c0d904ef) (w 0x45620385a7022a 0x8ca165c1d30dbd 0x1a2c4308705167e 0x28f2119c2070d0e)) (q (w 0x1a2c11987050a1a 0x34401d4233899a 0x94251403b82a6 0x13cc3f2856b144a) (w 0x90c3be402589c2 0x6c01d874482a7 0x13341f48093019a 0x7661d281d90f66))) (q (q (w 0x33400d803b0e8d 0x1d641f484cd0126 0xe9404f8407044e 0x764203818d03b2) (w 0x3c1718a9c8037 0x21b440088a50432 0x98437f870308e2 0x264207836b0352)) (q (w 0x6c28584cd074a 0x2004081400f8f0a 0x1bfc13081fb0cea 0xdac0d482330e16) (w 0x1024207850b099a 0x54c3c28299001e 0x3e05081150072 0x6e15b818f0071)))) (q (q (q (w 0xfa4520869d0f41 0x3c08a84070036 0xee1f4869c8037 0x9da012c5fd0049) (w 0x3c00d898b0076 0x250c3c0400f8072 0xe6126824a8037 0x1b72007c00f0f01)) (q (w 0x3c01dc3e50bfe 0x1344af87c6819b 0x40e1698224809b 0x1cda08ac7730579) (w 0x2aec3a48b5f009a 0xf94247827901d2 0x1e1c203814708ae 0x1360078153019a))) (q (q (w 0x1419385850399 0x15c41e882f909f6 0xf9c2308491091e 0x15f400084571072) (w 0x101c026815507ca 0xde4259404d801e 0x4a430380e9062e 0xe439b40cd87ca)) (q (w 0x1d240748abb0996 0x123c06687850a16 0x1e0c0a383e508ae 0x21943c440398002) (w 0x1340e2803907ca 0x3e2038153001e 0x3cc2fb81f1062d 0x101c01e4039828e))))) (q (q (q (q (w 0xf4439878a807b 0x1e5201ec57d001e 0xf4439878f0822 0xf62be800f0d3a) (w 0x16ec2ab856b1115 0x78c107898109f2 0x101c1fc81ad004a 0x3360d08024809b)) (q (w 0xaa026c5fd0099 0xf4026878107c2 0x1f942798084807b 0x940f180ae809b) (w 0x17f420383f9035a 0x2160158780804b 0x101c01e867f004a 0x8c238884a804b))) (q (q (w 0x844104836b0e82 0xaac2b6858d09d2 0x1d940a285bf0b86 0x132400084070522) (w 0x1e142be86010b16 0xf3c1ac4023813e 0x79c1c38467025e 0xb34108831703ca)) (q (w 0x5142e182ab09fe 0xf614882210eca 0x1df40118601080e 0x3c01282430ef6) (w 0x8e007877b04aa 0x1d22012c50b04cd 0x212011c7810046 0x1e22011c0230486)))) (q (q (q (w 0x9543cb408593ce 0x8c14a8246815f 0x166c02640238f02 0xd744108b12809b) (w 0x54e16983068253 0x3c0c6c2550ef5 0x182c1f281508343 0x8c22b8023080e)) (q (w 0x1dea011c1a1031e 0x3c011815184ae 0xe441c78582801f 0x9d413e861e8047) (w 0x1bcc41580808343 0x48423f40818daa 0x1f6c34686df08f6 0x48631b863d0c7e))) (q (q (w 0x213c49b894708ed 0xdac31b869b0daa 0x7662c08826839b 0x1c841ae868f03ed) (w 0x163c47288bb1172 0xb4448841e584f2 0xea41d685ab071e 0x54a0f3c82b0fb6)) (q (w 0x6ba018c2d30062 0x54e1cb8a031496 0x6be589881f11e5 0xd601a839f029d) (w 0xba417181d30105 0x2a1445486df0daa 0x1441b682050276 0x1f2c4284083899e)))))) (q (q (q (q (q (w 0x53e41587db056a 0x1e3a0e9c27515ad 0x644ea41fb84aa 0x2ae200cc3a90e86) (w 0x1d4c101850b1382 0xea42af838f0032 0x20ac43688010e0a 0x1b4c36c868f0c7e)) (q (w 0x11fc16886df0daa 0x1df200cc36b10ce 0x4e400c420387c2 0x43a48019813e) (w 0x10c04042098b4e 0x11fc36f863f01ce 0x1e12040c13907ee 0x80e00782030412))) (q (q (w 0x80c104c3e50f01 0xea414d811e8407 0x18fc415886d05a2 0x1b7c36a86d310ce) (w 0x1aac04f813906d6 0x1ec43d587b50f46 0x3c0c682030eb2 0x47e1f283e10002)) (q (w 0xdac13c858f1175 0x80e3a687a10272 0x1d5a00cc9330031 0x400c82118042) (w 0x3c0c680070406 0x1e08f83e507c2 0x1e6c3d4893303f5 0xf8400780070ea2)))) (q (q (q (w 0x2ba003c11f07ca 0x1eac3d187b715d6 0xf8408f80070eb2 0x5ec25c400787ca) (w 0x128a057c12503f2 0x18442d834d0c32 0x49c166880f0a02 0x232c21d846700d2)) (q (w 0xa4401ec03d0b12 0x43c887410c02 0x1cda030c3e507c2 0x18041f283e1007a) (w 0x1104278403d8522 0x11dc590853d05a2 0x1b543808b1911e6 0x92034c36b0d36))) (q (q (w 0x6bc0af84f104ba 0x158c2ad838f11ae 0x20ac1d683a905a2 0x142c057806910c2) (w 0xdac20d85a700c2 0x4cc04680010032 0x1df404f80530112 0x11040e9401987c2)) (q (w 0x3e44db8711035e 0x28405787870b1e 0x106c04f80530032 0x41b583e10efa) (w 0x4dc01e40198e92 0x18602983cb0266 0xdb413581570079 0x7da01ec79300c2))))) (q (q (q (q (w 0x1f0c073835d12be 0xef401e81390102 0xba4576403d80a6 0xea448a84790722) (w 0x18fc415894f0dbe 0x39c16886370c76 0x186018805305b2 0xea44b7855f12d1)) (q (w 0x18d41ae882b10da 0x39c03082fb0c6e 0x23c2030c05305b2 0xba422086b11222) (w 0x2c6448a847705a2 0x1a62c781af0062 0xe3c0ef86ef11e1 0x11cc15187c51336))) (q (q (w 0x1b54393806906ca 0x9d413e81e70d36 0x1ecc2c785a3035e 0x1eb40e88061007a) (w 0xf843be80190eaa 0xeb200cc0010836 0x19b41d4403d8e32 0x18dc31a882b10da)) (q (w 0x1a616c80e705f6 0x245200cc0190411 0x20ac4a783a90046 0x14c01e86370c76) (w 0x1c00c87888047 0x59446b4007801e 0x5bc0dc85630c8e 0x20ac10587050752)))) (q (q (q (w 0x1b6402183030cea 0xf2c16986df0daa 0x661b5886711ea 0x22f405180bd0e71) (w 0x409981370272 0x17a42cc85c50afa 0x6f428082b08103 0x2362f4857d1162)) (q (w 0x4e40c640a3800e 0x3c1f0877d0032 0x2f412a825e817b 0x3c2051c3e10146) (w 0x9bc47540bd8002 0xa7445682bd0a12 0x1a3c38285df08ca 0x32436f86d91196))) (q (q (w 0x20405e878b0d56 0x132c2e2857d0bd2 0x1e7c1b580010f3a 0x27040dd82c08103) (w 0x1f7445d80630ab2 0x9543c5827916ca 0x1a3c3ed886d056a 0x23d436f86d50da6)) (w 0xdac04f80010f3a 0xc7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,126039076547078578135113781),(3,9372026972666462404661),(4,15385147566805177770004),(7,14429167669),(9,3837359664329499344904),(10,4169401036213244305413),(11,1042376948950021310358063751193),(12,2292152473388690158021144098316308),(13,16174997600),(14,1842040971433844782),(15,1139529467410686086),(16,8264825960890420961333),(17,5699614621287525187062571978661908),(18,314473646385435442613838282814),(21,138552692973661),(23,13208337187768711176199),(24,31435465893739871569346565),(25,1531277205459083284),(26,4990042280206309279019211041177745),(27,120956547727376),(28,9408924968812025708762),(29,16980386007),(30,31435465893739874455027720),(31,693319267823517907456809443348),(32,10367633169960086642720),(35,123622995624119417853706265),(38,633901773933556346114157183151),(42,15348154987921285652505),(43,80274080735272),(44,140203907621077),(45,940872212921228005448501125173),(46,9445746397715736674457),(48,21103604058729287194569757055810478100),(49,35227077469304495814815099723716960277),(50,139104395894977),(51,8322211925),(52,18278994567684829549102212387531030536),(53,120411020501140),(54,140204712902876),(55,118211794952263),(56,67102983767830900373586054),(57,139104395894836),(58,140203840512219),(59,9445746396616225120401),(60,7674633752568625463336),(61,1044959372995338446),(62,977386678698819648),(64,42374274409550123763069313970608603161),(65,255044967938497742655275212817),(66,139102986444926),(67,118211795402847),(68,34155733486812333420478472),(69,8052809878719045206508983191543830),(70,17114833111),(71,116553870213160),(72,14429610036),(80,102),(81,4868315635838821808149675970338836),(82,118761685901447),(83,123709555384467),(84,11363433067675876794373),(85,120960776315027),(86,1108007568621101203),(87,34155991790795351010910216),(88,1008889889078911009),(90,990910679572750469),(91,138000320208948),(93,14295408692),(95,1139545961226051800),(101,1148553161084747969),(102,9335137989766460907561),(103,4685909891720541683777),(105,140202229817557),(107,15385147558008749203476),(111,12101573063096387575833),(114,11806997150253881720857),(116,15101288663),(117,139646432772120),(119,77380144848956864352264368),(121,9408924968811891384480),(122,12101573075742717452295),(125,9408839364680145313933),(126,4650267562737920703461336545726788086002139196),(128,6653432572926306143540192748372038),(129,517249969381991899681366852440904293482533),(130,1148544363515281623),(131,9445881521099331322062),(132,1445724208050700348),(133,14967038165),(135,10330415389651463372805),(136,436896997912608790),(137,17114734808),(138,38387896201692564689485856),(139,1878068120661958733),(140,972895731307413637),(141,1153061708514386092),(142,140202162528403),(144,84931650950845872663339040),(145,124832438029156795909070888),(148,38387896242242555669504032),(149,1387177408666705940),(150,115464222261430136812830767),(152,13023964316573926596628),(164,14020088513050473570349),(166,31435023104301719850500104),(167,69288544861291453827057797142300442668),(168,1253440),(169,9335160505567052210326),(172,972894631594926233),(176,2535558721303479567159450054754309),(179,309519165997400627436425879556),(180,846782120031860974053604139017),(181,108312969494662),(182,4612122917624860950560),(184,97868145918004),(185,555394658516417448523599335021576781365252),(186,11074052148),(187,774709854475821097),(188,20771276762515151198313905717109751816),(191,2140029502325107515398),(192,4612100396326712680468),(193,96218475716648),(194,633902377437149885506078302368),(195,5699666614769359649473808560234516),(196,631425893670518148126872502461),(197,309514329740872988338835390496),(198,524328),(199,105563317248041),(200,4612122919274396745760),(201,122113314269304000203890720),(202,314470925933212750346121953288),(205,9408924968261732958360),(206,1153060609606721710),(207,140203907473598),(208,1783494176009527342),(209,841888691062047214720103292933),(210,8560081975006121230376),(211,423386195876323335),(212,911162256478245238453016469545),(213,567488191557648428),(216,12684795956),(218,102815344263220),(219,1148550411231912081),(224,1639371844329504829),(225,139104395886644),(226,1253416),(227,1139529467276443700),(228,140754468642868),(229,140199410892852),(230,69124237313638386778009899419836948505),(231,3320796782121629925382),(234,126450682626072),(235,114860939934234693262360653),(236,1153061709118365889),(237,13577366650331427348521),(238,116553870016536),(240,1085495068713132084),(241,16175145000),(242,314474552489432264189143228448),(244,4685981958660562739248),(245,623994324093756124719844851765),(246,9445818460806594298020),(247,327704),(248,1153054010859307213),(249,77380661308242536896782496),(250,140754468741294),(254,132503030833192),(255,14499703845221684691022),(256,11806479192864682352657),(261,15384998935372755279892),(262,97318524297256),(263,132503030849576),(264,76170591461660536852619288),(265,132503634845841),(266,6652887868729886506304420335394834),(267,426024),(271,89464532510094128935411720),(273,9445818439365111021713),(275,140204712886487),(277,51177813416251232398275582572271878185),(278,9445746397715736690721),(279,1139543211373158440),(280,1085495066699866164),(282,58491711198744486430295590488705859609),(283,124825760307802113252712527),(286,37782326446705681499455508),(288,3579082717203525869585),(290,9408947495606456778942),(292,6267579042081445970151137222295605),(295,119998431797099968281878534),(296,63477898510499629484506816447320481875),(297,114852565035850290759737397),(298,1581096),(300,945894397103030182360946376807),(301,1711436583985127484),(303,623994323171292798251346698293),(305,34155954870277359087591444),(306,17114833086),(308,34156250045217882449068076),(310,1908776),(312,77380661420845721787752601),(315,83567246221353),(319,69521425955105634350530710),(320,419248647526212509642303481267949611925510),(321,14093884498193162969135),(322,31133049957863237821300743),(323,103367843513969610435272711),(324,633898146196763218805744320672),(325,16980091054),(326,572019281996005463),(327,56830744057007139340762399376601849881),(329,77379554494590914934702240),(331,77380661330763833635692734),(338,35737685008409),(339,72846340875906891807752324),(340,119697676230356389088313404),(342,31435023104301719850483720),(344,17114325164),(346,1711436584052023349),(349,96718677764131257546350633),(353,77380624486820780615147711),(355,37783433282878050243330084),(356,3813873930591524291829680664922214829025206297),(357,7159948101264211158555420273057800),(371,232759023736076107084845989908),(391,224306412503116),(400,1711436586065436741),(404,9445746394417134674080),(412,108211478896886720404004943),(415,115465033918169381509677135),(416,222652312633348),(420,9445746396616225054880),(445,139103322153148),(464,1148555360443572417),(467,34155954847771458531885124),(471,1153061708514320556),(476,1130524467044843668),(489,1711498158918287452),(490,34155954870293305429254226),(495,3121521),(497,140202162692249),(499,123709488152729),(502,123709353918617),(508,1153060609002799278),(510,218254735982601),(511,1153061708849963198),(523,4021822604766240997454),(524,4685981958660562739208),(525,131956831232041),(527,279807698323500492044639010848),(529,139103053717710),(532,77380144799408472895103136),(552,137454054760658),(560,14698602649),(576,18135842811238431282331656),(590,111225861386506744732450857),(591,1265573624208392224),(610,139102718173331),(618,140203907473601),(620,139103322153108),(621,108211479504873220928684119),(637,119860794851527),(663,131957436235919),(665,4888645092304779248445423617441966),(668,8195039380925048233427537897201717),(674,9445818456959310561487),(678,12101573076292473503812),(691,119861063303365),(698,34155954870293305093259286),(703,118207634522244),(713,4612240023311276949550),(718,12101528030948404568089),(744,314465485176818754946649440262),(753,1153061708313116862),(754,140753059373269),(765,1837521980321570894),(769,14093884491596093415511),(777,216055242866692),(779,6652887870845875657039992180015174),(781,288265014660677676),(782,224851335888900),(783,217707194990636),(784,1842001386330562566),(785,10920940892388331929625),(788,279807093712908628154984661040),(789,38387564200843730399445000),(793,387322213545590788),(796,2941225),(798,3514649),(799,3547417),(801,3318049),(802,3252517),(804,3350821),(806,3252519),(807,9445818456959444811921),(808,139104395886785),(811,13023869716791220813832),(812,257506036793989633953746829320),(813,17114554581),(814,3547433),(815,633895426150463482199790690464),(819,222105241501740),(826,3547445),(833,1540282755445891091),(839,3547457),(840,38386900045998382567800838),(841,124825649627337670323806215),(842,119997989129284845159678022),(847,68626588210679803741823939762308300822),(848,279807698139001511263187812377),(850,222657145061452),(852,12101573076290661195793),(853,12987016787981905698841),(854,6493974569610130817105),(859,31435650392705808942235656),(863,2810153),(867,3514711),(869,108099036648620036),(871,279807698323495988993156718633),(881,138546786926616),(883,3481959),(887,4132561606655657492524),(891,9445881522749001547966),(892,33854018585810625662386222),(893,15384967400829514850324),(894,2576175538829796645145559643267089),(898,3481969),(899,9445746394417134698656),(902,12101573075742046683204),(903,1589839394113216572),(904,4612100396326377136148),(905,31131979875570177766735876),(914,314474552415622775944287592494),(926,15053106167432971141196),(935,119302783664152),(941,1581108),(943,990887036851585172),(946,140754468700334),(949,16980295892),(951,15237479035876493942822),(952,572019281996030039),(956,122609976647877),(972,314474553079777614144354091049),(978,9445881521098123313358),(988,1540287703718486098),(989,12618036870511105556559),(991,9445746394413442785361),(994,1720444885033271358),(997,14021056788619625930829),(998,1540300898462031959),(999,28412966809682178847457288),(1001,9408812373322977894598),(1002,3383639),(1004,31133308234813112372609032),(1005,3416445),(1006,4612194978516762591264),(1008,14093884496544566927422),(1010,1153060609606951132),(1011,1787975784867209222),(1012,31133049971380634846961686),(1014,123710025089228),(1015,9076798002144060530711),(1017,14295408774),(1020,140204713017564),(1021,1531274456680013844),(1024,3383679),(1027,309521886228302930912586989648),(1029,1540298698364862486),(1030,1153060609405583580),(1035,13208364209916567281702),(1037,140204712886460),(1045,3416405),(1046,29319919527918515348176916),(1048,3514721),(1051,3449173),(1054,1148541612990840974),(1055,1824004580007124998),(1058,1783478785128718412),(1059,123709354033348),(1063,10330559516385485201430),(1064,3320765255823988736044),(1066,140204511518913),(1068,1441256888481480736),(1071,14832804046),(1072,3416373),(1074,140202833838296),(1076,3514709),(1077,1585335794821341216),(1078,3383655),(1079,1720444883154198590),(1085,178676679950412),(1086,132506319429828),(1089,9445881518899099713708),(1092,11806425149670160670752),(1094,1253428),(1095,426008),(1097,16980336855),(1099,38388006895682650913603616),(1102,8264704341708907126809),(1103,1724930340168548422),(1106,3449161),(1107,2892105),(1108,31435650392705809076453384),(1109,31435650401713008331194376),(1116,37783433305411993916112928),(1119,12953575550),(1120,12618144956902162448454),(1130,3121495),(1136,1531277205324841037),(1138,1711437685778513980),(1142,1261030437799796758),(1143,106390084249001693230407705),(1145,1585336894333091919),(1147,102762089251004092925550615),(1154,1711436584052072507),(1155,14020088513050473668653),(1156,3514697),(1159,34155733387751284634075144),(1160,4132561614353581309996),(1161,1261037034869563397),(1162,12101532530699875459097),(1167,218254266122244),(1169,217709342736460),(1175,1148539963320828054),(1177,4612100396326712680473),(1179,12101573072442370629657),(1181,4612194975767178092576),(1183,59485244981182859578384656114599280684),(1184,17114603733),(1185,16175079639),(1186,999917878962077719),(1188,139104395886780),(1189,123709958054101),(1191,3481929),(1192,106114751266832),(1194,31133049971388881184170004),(1195,1720444884026400827),(1198,3449113),(1202,31435650401719606072344584),(1203,1878070871991222332),(1206,4169256927621164466193),(1209,2089298656513848450872936084185092),(1213,1783495277937418316),(1214,1004420928631717972),(1215,120960709206164),(1229,1720444885033402462),(1231,633902378211998715990989471889),(1232,8892267488468502978700),(1233,9445881521099734130863),(1239,14020088513050138124341),(1241,1585329197751713884),(1249,140754468946125),(1250,279807698175895011507852148768),(1256,9076770979996407218326),(1259,1842020078028251140),(1269,1153061708514443439),(1272,1581080),(1274,31435650392699209456427016),(1276,1153061708313141438),(1278,128453054316015210472013865),(1279,524312),(1280,26297162157915840696205332),(1281,9076770979996205965462),(1282,122060220833942),(1287,140203303641304),(1295,122060220833927),(1302,1130525566757953671),(1303,9445881507354093682848),(1306,1153061706366836926),(1307,13577312605488242237457),(1310,111225344864159681416273961),(1322,9445881522749001154671),(1324,96718677692073663508422681),(1328,1153056760108163285),(1330,69826572574817),(1334,1842018980395655174),(1335,38386900045993434027507756),(1337,27203708975691422484283398),(1346,1585320401322909713),(1363,1540287703248216083),(1367,1540287703248683030),(1369,732948758678933967724783665156),(1371,9445818456959444689056),(1373,123709689569425),(1374,1153061709319733421),(1375,1139543212446908631),(1384,14093884498193834369086),(1386,1544748417559986184),(1387,37783101318059662709833774),(1388,13208364209916567281715),(1389,1148555359906439358),(1391,116561924366485),(1396,15237582618667923464254),(1397,4612122914324849532953),(1399,37782252628212986168188974),(1401,10920940892388331913241),(1407,38388006954236044213231703),(1411,314473646385412919117069566022),(1413,6973432260398871388180),(1414,314474553079777614144354091056),(1422,1711436585125765173),(1423,14093884498193834369118),(1424,13577312605488242360365),(1425,1819524072808636460),(1426,120960776315013),(1427,972861642084851847),(1432,1012738319093439253095324467204),(1435,15101305038),(1438,1148550411231920273),(1439,11363487112520941248532),(1441,16980090944),(1443,1783494178157273166),(1444,1711436585126035507),(1447,111225344855152482161532969),(1455,83568588398613),(1457,886453928013460644046087454743),(1458,14020088505352482988085),(1463,77380661375799826956157078),(1471,12953329760),(1489,139103322226904),(1497,37782363340203724858834988),(1499,13208945174268498165847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e840318139011d 0x28c04f879f0102 0x1d2400383e1001e 0x954499807c80c7) (w 0x1d443cd808d0f52 0xf8400783bd00c6 0xb2a031c00707ca 0x22203ec263040e)) (q (w 0x2063c887ad0272 0x142434788590ded 0x22623f89c50dbe 0x354251816b0949) (w 0x14bc403812f09d2 0x15ac2c685e30a12 0xabc08e81450b12 0x1e841b5897d03b2))) (q (q (w 0x17141f080010f3e 0x127c3c2408f8bea 0x197a051c05301ce 0xabc5b7856b0b12) (w 0x2f62fa81d908d2 0x8c05e80c1109d 0x14c1b5803d059e 0x43c180a30266)) (q (w 0x1d243c2808f013e 0x23e04680010836 0x1e2c355813900f9 0x1dea03ec0530f3a) (w 0x1f404f808104c6 0xaa203ec25f00a6 0xb8c32a87e70fb6 0x9e4487819705d2)))) (q (q (q (w 0x8443a54081840e 0x234047807d0e9e 0x106c1f283e1077a 0x1c03187810002) (w 0x162a003c00f07ca 0x1f6306806384da 0x1df400f80d502a5 0x1dea00fc0070afa)) (q (w 0x7c04f80190272 0x1f43c2800f04aa 0x95423780070afa 0x17a403140198e92) (w 0x7e00c80070afa 0x287c05681190015 0x1e1c13c80d680fb 0x1f4a046c6ab0daa))) (q (q (w 0xb3c2b3854d05be 0x22940468093076e 0xe5c3bd86ab0dae 0x412a87830996) (w 0x27c046877a811f 0x3c12a808f0efa 0x40038019020a 0x2e408c408d803e)) (q (w 0x23e0568a1f0016 0x15f412a825f08d2 0x304043847a8147 0x21e06b80e10daa) (w 0x6400f808d0145 0x11da00cc749000e 0x253c36f893700de 0x7e1b5863b0c7e))))) (q (q (q (q (w 0x2a037c57d02a5 0x108c3bc80ad014a 0x24c08c83b712fe 0x7c03780c101c6) (w 0x1be1cb80530afa 0x20ac42787ef0751 0xdac3be81cd0046 0xe2c416877c811b)) (q (w 0x24dc06082df07ba 0x1b5c31f88a501c6 0x23421e84770dbe 0x41b580530f06) (w 0x1bc3be809f0afa 0x1be3c280010836 0x10f449b88a708ed 0x15f44e88a0505be))) (q (q (w 0x287c2bf408d86d6 0xedc1678965087a 0x30407180930232 0xdac029801f011a) (w 0x7e000841b072e 0x1c4c13482e30d41 0xe441c7812b029e 0xea42b1823b02be)) (q (w 0x1e1c04f88611056 0xf416880a1015e 0x1df40e6809f0062 0x1bc02980010836) (w 0x1d243c2801f06d6 0x66003800f0032 0x15f413680bf0f01 0x252a00fc0070032)))) (q (q (q (w 0x18c12a860d08ae 0x9b450740318afa 0x7c0698030807b 0x24cc3bd4031800e) (w 0x1e1c12a806f8efa 0xc400f800f0e92 0x15f4085808e803f 0x1a2046c0070063)) (q (w 0x1e02034c35b045a 0x1bf201dc0190076 0x125c21e873706b6 0x213a03bc49100ee) (w 0x125401184fb128a 0x2cdc218845300d2 0x1df404f815b00ee 0x1e24029841b0a16))) (q (q (w 0x3a4000860b0f06 0xec3c3878500de 0x64003800f0f02 0x8e3a4808d003e) (w 0x61200cc0190f01 0x17cc14b818f058a 0x64000810508aa 0x1e003801f0046)) (q (w 0x9645024019838a 0x344436880113a2 0x1e243c181a90dfe 0x106c1f4857d0002) (w 0x25ea00fc1510002 0x11dc47988e1049e 0x2294418825101ea 0x1c24415886d1002)))))) (q (q (q (q (q (w 0x6a438086ff0e06 0x1df4050878906d6 0xfa42be8151003e 0x7e3c080010836) (w 0xf9c383832909f5 0x3a41f485ff0296 0x4f43218b228047 0x222424e8a3709da)) (q (w 0x1c8438e868f0e0a 0x1e1c13c8b0d11ca 0x106c06c850b0046 0x1e24103846f0002) (w 0x6400f81510142 0x7e3c2800f000e 0xfa42cc85e904e1 0x50406880348047))) (q (q (w 0x60412080930e82 0x1e9c3d7879d04f2 0x60404980348077 0x3440a087870e6e) (w 0xf8c01d877d0106 0x15f41f481510046 0x172011c7810002 0x17cc22a815503e6)) (q (w 0x3c00f83e90046 0x1384003c019000e 0x88c58587868033 0x4dc39b82c30ca2) (w 0x1df42678b5f00c2 0x43a487830f12 0x3c00c85e50c12 0x6c0038609031a)))) (q (q (q (w 0x63c0c64019800e 0x1ec29940198032 0x86c27b856b0b3e 0x46c26a8855035a) (w 0x6427085f10002 0x660c6818f000e 0x21c21e809300f9 0x9e42c781211172)) (q (w 0xf842be87890f0e 0xf8411787810272 0x18dc01f401f9286 0x27c10588930047) (w 0x4e44a4826f0efa 0x2bac3be403b803e 0x1e0400f803b0f0e 0x7e13b87491286))) (q (q (w 0x863be80210f0d 0x64003800f003d 0xee1f08112803f 0x13cc0c485230515) (w 0x78c01d857d1292 0x9dc01d846f0042 0x6c0038019003e 0x56418b4019800e)) (q (w 0xfa42be83971406 0xd200fc46101a2 0xd439b40218282 0x60404181330126) (w 0x1e0c3c3877d03ca 0x24c0108746806b 0x1e8c13c87110106 0x2afc01a87b10f6e))))) (q (q (q (q (w 0xfa42be800109c2 0x7c0688151038a 0x641f481130036 0x2c1a003c00f000e) (w 0x1c0a007c2eb0896 0x5e1038a3d002e 0x186c56b83670049 0xb9a00cc58f10a2)) (q (w 0x69c088830f0c42 0x7e0c380e08037 0x53418780430c42 0xb9409c816d0222) (w 0xff431081788043 0x5b42218845061e 0xb22012c2e50272 0x1f544a786df03ae))) (q (q (w 0x18ec31f88610fb6 0xd626786370c6a 0x43a01dc86b1089 0x275c3108049030e) (w 0x69c209830f0036 0x163c22288970252 0x7a021c2790272 0x105c2d6401f8272)) (q (w 0x40a024c58f11ca 0x2437d823f037e 0x2613c88610fb6 0x1ee419f86f91335) (w 0x1a1c3608727025a 0x5241ef81da80bb 0x16b40eb822a80d3 0x1be38a866b0da6)))) (q (q (q (w 0xf5203bc1cf074d 0x1ee1b584770e1e 0x22aa03ec89f0b91 0x1dba041c2e5099e) (w 0xdb40414087899e 0xa9a046c13b00a2 0x96c352408f83da 0x1ae439585390f96)) (q (w 0x28e13c868b0e3a 0x2b5a05cc29d04c9 0x27f405140bd8896 0xa7c0f4844915ae) (w 0x9e414687990542 0x28ba05fc4cd040e 0x1dc404240c99576 0x1dfc3c384390f02))) (q (q (w 0x2163bd80a1000e 0x214068c76b0f41 0x1e14003877f00ce 0x1a0c4898340810b) (w 0x1a3c31f87d50326 0x69c23e86df0da6 0x34e1b58139088a 0x1b7c34780b90579)) (q (w 0x1b4137843d08fa 0xdac06987b11036 0x10e40ea81390002 0x2e600087a70f5e) (w 0x34e05c87710f01 0x9b43b2820d0349 0xacc52a841e81af 0x1fe40ce843d09d2))))))) (q (q (q (q (q (q (w 0x15e42cc85e900da 0x2e4265836b0f12 0x1c3bf80d30872 0x992070c0850272) (w 0x1eac2f48abd0562 0x21421c80d301c2 0x34e3c380070efe 0x38621c806d01d5)) (q (w 0xac437b40e9887a 0x13a437f853d0a12 0x17a43fc869f157a 0xdac07585790b32) (w 0x10e417284cb0ee2 0x1e40e280b081e3 0x11ac18b832b066a 0x10e43fc81330cb6))) (q (q (w 0x3ac2cc85e9033a 0xe54008861280f3 0x22943dc864b0e1a 0x1b4c36b87d50246) (w 0xb94455847d0052 0x382008c36b0996 0x3c4074801100f2 0x1e043bf80b90ee2)) (q (w 0x1b8c042800701a6 0x136c37b407981a6 0x1bfc14e87d510da 0x10f427485470c52) (w 0x206c03687f904de 0xdac3c485790bd2 0x10e405084cd0ee2 0x1e0403c82070efe)))) (q (q (q (w 0x3443c38085000e 0x1e14003877f00ce 0x1e1c5a1837a80db 0x15c06b407980da) (w 0x270c42383850942 0x15a44068349092e 0x18c08681830aca 0x17fc219837b03ea)) (q (w 0x13643f983eb098a 0x36413b807880af 0x1df4036878700ae 0x18e003877f00ce) (w 0x15c4f880b3031d 0x18c3be878709b2 0x1c3bf806700da 0x18e003877e80af))) (q (q (w 0x14f4080832110f5 0xb94285858f0e1a 0xa3422584490996 0x1b637f86990e2a) (w 0x92008c0110ae9 0x1f7401080c3018a 0x15c13c84cb06d6 0x63403180a10272)) (q (w 0x8400880a08043 0x1e040c6813900c6 0x31448f40118f0a 0x16ac5a4880b0152) (w 0x11c415a861f15ae 0xa3a010c43f046a 0x76c01089b30826 0x8dc38486d9154e))))) (q (q (q (q (w 0x18fc33a87db0faa 0x1a6c34c8909129e 0x14c49b80af0d46 0x420d82e506d6) (w 0x18c02b80a10043 0x22a2008c7810022 0x17ea03cc41306ca 0x14c041816d008e)) (q (w 0x20e0088784808f 0x7ba042c00103a9 0x229434a40b18106 0x1f7434480b9908a) (w 0x1a62068c36b1112 0x2d92069c69b01fa 0x185c2758b4f07be 0x10f4068847101a6))) (q (q (w 0x34613c82e506d6 0x34e04183ef0e91 0x35e0a880830e91 0x18a434484eb0171) (w 0xdac10382790576 0xa742bc80d08173 0x1dc43c482e50172 0x2c59387368173)) (q (w 0x1ec20380ab016a 0x2cc13c80b9011a 0x106c06980a10e92 0x35c02b877f0002) (w 0x20c00387810162 0x5fa03dc7850746 0x12dc14189571642 0x21b440086930e0a)))) (q (q (q (w 0xb94024806d0e3a 0x112c224850b0996 0x10f4247835b051a 0x126237828d028e) (w 0x284024803d0f11 0x10b40c6827900c6 0x15c03d83eb0746 0xa0458e403d83de)) (q (w 0x1a6c00c86750fb6 0x2bc01380c30d46 0x2c315891500d2 0x51c2478b2506b6) (w 0xa3420c843d0892 0xfac053842d0b1e 0x6605082e500a6 0x1dfc00c89410f11))) (q (q (w 0x106c03d8057000e 0x5a00cc001007a 0xa3421e848f06b6 0xa9400c40178a16) (w 0x1d7c0bb4019807a 0x159c1a48585094a 0xed42b8806b164a 0xfb40f583eb085a)) (q (w 0x1d2421680b302aa 0xf400c89ff056e 0x1e1403d80570b4e 0x28401087808033) (w 0x27fc0c6805700c6 0xf600880848043 0x59438f84ed04a5 0x9e4019823d10d2)))))) (q (q (q (q (q (w 0x156449f40338822 0x94c2d782b509da 0x1b0436287db0dce 0xe9c16884cb04f2) (w 0xe341ea843f06d6 0x15645b140498822 0x1a643ed886d0b5e 0x2abc014830b0d36)) (q (w 0x19340198a6d0092 0x110c422830f0c8a 0xf5416882d3087e 0x7741c68411074e) (w 0x9e426582e506d6 0x1e0402b80210032 0xf400380110efe 0xce00c877c8023))) (q (q (w 0x1dc014802d0101 0x1eec5578099087e 0x1044024818107aa 0x1dfc1b58033071a) (w 0x15c000841b000e 0x843c080110142 0x3c2e840118f0a 0x861c6858f051a)) (q (w 0x22fc41e852f13f1 0x182c4aa80210f12 0x1fa43bd80c10186 0xe3414280570002) (w 0xcc04f818d0022 0x864ff80630142 0x132c11c86e715b1 0x142c00782490146)))) (q (q (q (w 0x3e1c682790b1e 0x1d40a380c90e6d 0x3c3c4896d0be6 0x24cc203809f04f2) (w 0x8400880330142 0x7bc007c06300ae 0x28405f877c8053 0xa401080570032)) (q (w 0x1d2200cc0070efe 0x1634084402d87e2 0xd2c14e85dd0576 0x12542038b37146a) (w 0x51c22e802d10ca 0x9e43c485790be6 0xa4008800f0032 0x1272007c02100ae))) (q (q (w 0x1c1458f8603017a 0x4638a871d1002 0x4a2007c00f0f09 0x10a41494019888e) (w 0x51c010c42d0922 0x1343f2402987d6 0x78c21c83f9041e 0xb63be8787001e)) (q (w 0x18c22281910085 0x9e409c80010f06 0x4c44354033831a 0x30c06280250826) (w 0x7e13c8139003e 0x2574418808b0075 0x4e452c86890d1a 0x13f4077403b84f2))))) (q (q (q (q (w 0x178442f83170772 0x15e44f58883033e 0x21ac012403d8cb6 0xec34680c51062) (w 0x25401e829d14b2 0x220c0fe801f0126 0x78c031843d13d6 0x63409c80010f06)) (q (w 0x3c01987890af2 0x4e40c3803e803f 0x37434b8172804b 0x196c012809b0c42) (w 0x62c0d384130036 0x1e24172816d003e 0x4e401682790066 0x3c3c0877d0f06))) (q (q (w 0x6e0008063031a 0xa2200fc521062d 0x10b40a384510a8a 0xfac53085650ad2) (w 0x3c0f1801b0efa 0x63444e80668037 0xcfc0b4402580c6 0x18dc360872701ce)) (q (w 0x163c04f838d0012 0x19c499840d082a 0x10f43278736805b 0x24016805d026a) (w 0x101c20a840d0f06 0x14d4000858f1266 0x9e404f838d001e 0x940c6806300ce)))) (q (q (q (w 0x57404740098036 0x13c0388481000a 0xe4079873701fe 0x117404f83a3167a) (w 0x82c0114005828e 0x7f400284070842 0x27c22e89eb1106 0x2804060806704f2)) (q (w 0xe3400781e305ca 0x15e43c18025013e 0x63400d80010f12 0x7a002c00900c6) (w 0xdfc0db899f156e 0x4cc09a873708ba 0x243c48579000a 0x63400781e3004a))) (q (q (w 0x5b402140058036 0x181c3c3878105ca 0x18c00780050bfa 0x1e02004c0a1031a) (w 0x181c0c680090272 0x17c43c4800f000a 0x1df2002c00f000a 0x19c3c3877b00ca)) (q (w 0x11a004c063001e 0x2841728019006a 0x111400280090b1e 0x1943b5400980c6) (w 0xf4c2a9401b8ef6 0x253c48a835b08ea 0x7e36086c50fb6 0x1c8448a84750b5d)))))))) (q (q (q (q (q (q (q (w 0x8e43388675129e 0x2ba433580a88047 0x9f40d0861b123e 0x158c06d802304ea) (w 0xa1c3dc8aa7078e 0x142428b8609003e 0xb9457f877b12a2 0x1e1c2c780a1099e)) (q (w 0x1c00481370036 0x1114002800f0a6a 0x10ac066400980c6 0x1c3bd87810ed6) (w 0x125200dc005001e 0x10f41ad83eb16fe 0x1fa43e7814d0efa 0x1e0417284cf00a6))) (q (q (w 0x861f58020803f 0x21b43fd8339168d 0x18d448f882b0faa 0x39c15682d30c6e) (w 0x843be809f12aa 0x7c06180c516fe 0x1e0417284cf00a6 0x3c3048063000a)) (q (w 0x860998020803f 0x1fec48a8361168d 0x1b04362882b129e 0x190409f86910f72) (w 0xa1406182d3123e 0xe3404f87e912aa 0x182400f80210efa 0x133c172877b0f02)))) (q (q (q (w 0x3c00d87870142 0x9dc0048063000a 0x32a004c0d9000a 0x1b1c164401b887a) (w 0x1bac37486751212 0x2edc56d401f899e 0x21f2010c56b0932 0x84011c3170ace)) (q (w 0xc64267801b003e 0x18242bc83ff062e 0x243c484d5117e 0x66c0078063000a) (w 0x11bc050877b0f12 0x2406c800f000e 0x1e2402c87808037 0x9142b5887c803f))) (q (q (w 0x255416788bf0742 0x15e400f877d013e 0x2843bd87810f12 0x24031800f0036) (w 0x3640028277000a 0x87c14f86ee800b 0x26bc190812d0f8a 0x1a3c32e87db0e5a)) (q (w 0xf1c36486c10d8e 0x9e417284cf0fb2 0xbac03e40098b1e 0xa200dc44b0a2a) (w 0x140f7401f8c0e 0x9600287488043 0x1fc59f402982a2 0x16c488891f00de))))) (q (q (q (q (w 0x16b40eb840b1246 0x19d43ed86d30b5e 0x12c36486c10faa 0x14d400483c7008a) (w 0x163c13c8445001e 0xb9457f85150a2e 0x2626780070efe 0x58c31781ff058d)) (q (w 0x16a016c6cb018e 0x1c54369806f03ae 0xe54016817d010e 0x3c29a87cd1182) (w 0x145c2c78279088a 0x1dfc1728aff0a2a 0x242678007000a 0x1cb414f87c4805b))) (q (q (w 0xb43ea86c700de 0x9e4222800f0a6a 0x1dfc57f85170b1e 0xda016c4cf000e) (w 0x111404687870872 0x29ca019c0070efe 0x23940eb802f0816 0x1f543ed86e70da6)) (q (w 0x145446086c10d8a 0x2bfc2b085630452 0x9e42c78009005a 0x28426782e50066) (w 0x1dfc22280290042 0x1df40128007000a 0x15ac01140058f12 0x941f781128013)))) (q (q (q (w 0x163be8005001e 0x143c0801f001d 0x33c3c440058efa 0x1401480a105ca) (w 0x66a011c0070efe 0xb61d1800f000e 0x3ec10a82130d59 0x1ee421e843f125e)) (q (w 0x3dc07687370f76 0xc089869b0d82 0x133c04c800f09c2 0x604011802d0282) (w 0xe3405082e508de 0xa420882790482 0x1c3bf80670042 0xde43f64003800a))) (q (q (w 0x50424884970692 0xfc40078607080e 0x8e0018781004a 0x1f343dc87bf0429) (w 0x1c6c04c87d5114a 0x23940c081410e2a 0x181c1c6858f0036 0x19c0148279001e)) (q (w 0x1e0401283f1000a 0x1c3bf82e50006 0x1e2401080a1099e 0xfc400781130046) (w 0xe0018781004a 0x2232002c4130e79 0xc10b40078006 0xe5c1f081c6801f)))))) (q (q (q (q (q (w 0x223a010c0030f0e 0x6c41bd40238006 0x722012c00309b2 0xc03940298bd2) (w 0x11141468784805b 0xb43c080010f06 0x1e1c01280210efe 0x8401487888043)) (q (w 0x6ca010c0030f0e 0x15cc0f04025836a 0xaf44358aee8053 0x1a3436f828310de) (w 0x18d431e863f1002 0x5c2016c58f0032 0xc2017c0030176 0xa4017403187c2))) (q (q (w 0x268a014c00309c2 0xa40e583af0012 0x2600185f10cb6 0xb3c2ab835b0d6d) (w 0xc27b8231043a 0xbe018877e8053 0x2c8a004c5790011 0x275c00e811502c2)) (q (w 0x1f3c28b86a5061e 0x2bfc00c816d00f2 0xb940298139088a 0x1e0200cc58f099e) (w 0x43c18019003e 0x740048788803b 0x8c007802f0042 0x5344eb80048013)))) (q (q (q (w 0xdac00988a9002a 0x81c02982e504c6 0xbc0108139099a 0x8c0008783001e) (w 0x1e22002c0090f0a 0x10b44a08147002e 0x1334002878107d6 0x1e0c01180090f0a)) (q (w 0xbc00083a3001e 0x26001875a800b 0x14009c75b0ef5 0x195c54240058006) (w 0x5c200ac051040a 0x5e00181e10ae6 0x762d581c10b5d 0xc00281c30f0d))) (q (q (w 0x104591802c803f 0x64319883f11da 0x133c0308097013a 0x5d401240218272) (w 0x1cdc0a1805f1342 0x2c454801506b6 0x8401382e902fa 0x1dfc0498091002e)) (q (w 0xac270801900c2 0x133c02981390b4e 0x143be80010f06 0x27d439b40158006) (w 0x46c1188029059e 0x1e2408985f107e6 0x3c02984cf002a 0x1e0c015877b0272))))) (q (q (q (q (w 0x138400f85a70012 0x364000846f000a 0x563c280030046 0x17a411384070111) (w 0x29451681068033 0x19c3bf401f88d2 0xafc48281aa8043 0x1b54287868f0fb6)) (q (w 0x81c47789c50dbe 0x4e4208893b099a 0xe9445280de804b 0x29940d489c50e06) (w 0xdac002877d0272 0x3c13182070996 0x5401180010f06 0x842be8018804f))) (q (q (w 0x143be81390f0e 0x43c184cb06d6 0x5400782070046 0x9c01280270f12) (w 0x1df43c1836b001e 0x8c00a8001000a 0x2aca009c0030026 0xc0e540158006)) (q (w 0x9600181668033 0x2da013c0030461 0x27ac00c40038006 0x9c56f80168033) (w 0x117400281f10032 0x660a381f2802f 0x192430e817d0029 0xc3c206801c802b)))) (q (q (q (w 0x25c00a401d8dea 0x250c3c24015813a 0x2a9a013c0130f02 0xa630e89d715aa) (w 0xc3c00e88d50f99 0x255416982d10052 0xe342c7801b050a 0xc8402a402980a6)) (q (w 0x1afc598402b822e 0x25c04e838d002a 0x76015801c802b 0x1f342ce80c5039d) (w 0x1c6c3ea88a5078a 0x25c00a801d0e2a 0xb9402984cf0052 0x1e0c2c7838d0036))) (q (q (w 0x1c00787490002 0x9c3b5877f0f0e 0x5a003c0050efa 0x1c3c485f709c2) (w 0x1e00987850f02 0x13441af85111479 0x5e5d18786802b 0x196432a82b912cd)) (q (w 0x13b40128bb315e6 0x14c2688015093a 0x241c4b94015840e 0x19743ed80e30c46) (w 0x5438587010c7e 0x30406a800b001a 0x2b44141829d04fe 0x12b402984d112ae))))))) (q (q (q (q (w 0x362c782070a16 0x101c0d189050049 0x12740bd835b091e 0x1c143118199147a) (w 0x1cac32e882b0fb6 0x1344006872f0e4e 0x81c285845700a6 0x2b43bd8017028e)) (q (w 0x1c2be83e50012 0x8c002877d001e 0x36009878108ae 0x2c00180190f49) (w 0x2b414b801f0562 0x1e242c083e50be6 0x14d42568457001a 0x2840098781000e))) (q (q (w 0x5ec08b8a6e8007 0x654393827b04e6 0x2e2c787e10f32 0x442d6802b0e49) (w 0x2c150829f15ae 0x163c14681e90892 0x2e0298207099a 0x80415f82730355)) (q (w 0x2bc351868f01ca 0x1cdc09a836f0d52 0x14c10384cd0a6a 0x177428486ce801b) (w 0x462c685590b26 0x20fc1a082d312a9 0xe345578aa7018a 0x68c01285aa802b)))) (q (q (q (w 0x197441587db15e6 0x4400a86c90d82 0xb9410384cd0cce 0x205a00ac27304f6) (w 0x5ec28786230c72 0x2aba00bc207099a 0x1f5441b888911ee 0x1c8438a871b0d1e)) (q (w 0xcdc00880150b5e 0x51c2498407166e 0x5c22e82e5071a 0x1d42bc800d1576) (w 0xb9400587890be6 0x1e0c01080070a6a 0x4c3c0800f0002 0x1df4001877f0046))) (q (w 0x243bd4001800a 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h91 h92 h100 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s2598891 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1196,(R u101 Z2320 101),(R u124 Z3303 124)⟩,⟨(R u1 Z421 1),(R Z1524 u14 14),Z2466,Z3612⟩,⟨(R u78 Z654 78),(R u36 Z1831 36),(R u114 Z2797 114),Z3827⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2058 u100 100),(R u121 Z3037 121),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R u78 Z2359 78),Z3331⟩,⟨Z479,Z1562,(R u114 Z2586 114),Z3658⟩,⟨(R u79 Z751 79),(R u37 Z1910 37),Z2840,Z3879⟩,⟨(R u92 Z1026 92),(R Z2112 u97 97),(R u121 Z3144 121),Z4122⟩⟩,⟨⟨Z149,(R u92 Z1315 92),Z2385,Z3471⟩,⟨Z512,(R (R Z1632 u28 28) u64 64),Z2642,Z3718⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1971 37),Z2882,Z3911⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1478 85),(R u79 Z2421 79),Z3519⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1770 36),(R u124 (R u114 Z2684 114) 124),Z3784⟩,⟨Z895,(R u36 Z2018 36),(R u57 Z2927 57),Z4023⟩,⟨(R u85 Z1156 85),(R u124 Z2252 124),Z3260,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1201,Z2330,(R u124 Z3308 124)⟩,⟨(R u65 Z443 65),Z1533,Z2475,Z3616⟩,⟨(R u78 Z707 78),(R (R u36 Z1842 36) u44 44),Z2806,Z3831⟩,⟨Z981,(R Z2063 u100 100),(R u124 (R u92 Z3098 92) 124),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),Z2366,Z3339⟩,⟨(R u78 Z491 78),Z1583,(R (R u114 Z2592 114) u122 122),Z3665⟩,⟨(R u79 Z772 79),(R u101 Z1933 101),Z2850,Z3883⟩,⟨(R u21 Z1046 21),(R (R Z2140 u44 44) u58 58),Z3178,Z4139⟩⟩,⟨⟨(R u36 Z156 36),(R u92 Z1326 92),Z2394,Z3496⟩,⟨(R (R Z538 u15 15) u27 27),(R u92 Z1650 92),Z2647,Z3724⟩,⟨(R u79 Z808 79),(R u101 Z1986 101),Z2887,(R (R Z3924 u27 27) u91 91)⟩,⟨(R u85 Z1107 85),Z2197,(R (R Z3232 u59 59) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1490 85),(R u79 Z2427 79),Z3525⟩,⟨(R u92 Z594 92),(R u36 Z1775 36),Z2753,Z3791⟩,⟨(R u114 Z922 114),Z2025,(R u121 Z2937 121),Z4032⟩,⟨(R u85 Z1166 85),(R u124 Z2259 124),(R u124 Z3291 124),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1216,Z2341,Z3318⟩,⟨Z455,(R u78 Z1542 78),Z2484,Z3620⟩,⟨(R u78 Z713 78),(R u101 Z1889 101),Z2814,Z3866⟩,⟨(R Z1010 u28 28),(R u57 Z2074 57),(R u57 Z3111 57),Z4072⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1282 u81 81) u91 91),(R u78 Z2370 78),Z3425⟩,⟨(R u78 Z497 78),(R u79 Z1595 79),(R Z2615 u59 59),Z3680⟩,⟨(R u79 Z776 79),(R u101 Z1938 101),(R Z2856 u117 117),Z3895⟩,⟨(R u85 Z1066 85),Z2158,(R (R Z3184 u58 58) u64 64),Z4153⟩⟩,⟨⟨(R u36 Z160 36),(R u124 (R u92 Z1435 92) 124),(R u79 Z2412 79),Z3506⟩,⟨(R u79 Z545 79),(R u36 Z1723 36),(R u36 Z2666 36),Z3756⟩,⟨(R u79 Z813 79),(R u101 Z1996 101),Z2908,Z3931⟩,⟨(R u85 Z1111 85),Z2207,(R Z3237 u59 59),(R u85 Z1111 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1501,Z2439,Z3568⟩,⟨(R u92 Z605 92),Z1809,(R (R Z2778 u50 50) u53 53),Z3813⟩,⟨(R u114 Z927 114),Z2031,(R u121 Z2942 121),Z4039⟩,⟨(R u85 Z1170 85),(R u124 Z2268 124),(R u124 Z3295 124),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,(R Z2353 u14 14),Z3323⟩,⟨Z469,(R u78 Z1546 78),Z2488,Z3652⟩,⟨(R u78 Z720 78),Z1905,(R Z2829 u53 53),Z3875⟩,⟨(R Z1015 u28 28),(R u121 Z2096 121),(R u121 Z3132 121),Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),(R u78 Z2374 78),Z3434⟩,⟨(R u78 Z503 78),Z1609,Z2630,Z3712⟩,⟨Z796,(R u37 Z1959 37),Z2863,Z3903⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),Z3199,(R u21 Z1078 21)⟩⟩,⟨⟨Z178,(R u124 (R u92 Z1440 92) 124),Z2416,Z3512⟩,⟨Z565,(R u114 Z1757 114),(R u114 Z2677 114),Z3761⟩,⟨(R u78 Z818 78),Z2009,(R u57 Z2923 57),Z3939⟩,⟨(R u21 Z1131 21),Z2218,Z3245,(R u21 Z1131 21)⟩⟩,⟨⟨Z403,Z1513,(R Z2457 u44 44),Z3608⟩,⟨Z613,(R (R Z1814 u97 97) u100 100),Z2793,Z3820⟩,⟨Z936,Z2051,(R u124 (R u121 Z3026 121) 124),Z4049⟩,⟨Z1189,(R u101 Z2307 101),Z3299,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1197,(R u101 Z2322 101),Z3304⟩,⟨(R u65 Z434 65),(R u78 Z1529 78),Z2469,Z3613⟩,⟨(R u78 Z698 78),(R u36 Z1834 36),(R u114 Z2798 114),Z3828⟩,⟨Z968,(R Z2059 u100 100),(R u121 Z3039 121),(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1228,Z2361,Z3333⟩,⟨(R Z484 u14 14),(R (R Z1574 u15 15) u27 27),(R (R u114 Z2588 114) u122 122),Z3660⟩,⟨(R u79 Z754 79),(R u37 Z1911 37),Z2841,Z3880⟩,⟨(R u92 Z1029 92),Z2117,(R u121 Z3150 121),Z4123⟩⟩,⟨⟨(R u36 Z150 36),(R u92 Z1316 92),Z2387,Z3473⟩,⟨Z516,(R u92 Z1637 92),Z2644,Z3719⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1974 37),(R Z2883 u64 64),Z3914⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),(R u79 Z2424 79),Z3521⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1771 36),(R u114 Z2686 114),Z3786⟩,⟨Z897,Z2019,(R u57 Z2928 57),Z4024⟩,⟨(R u85 Z1157 85),Z2253,Z3261,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1202,Z2332,(R u124 Z3309 124)⟩,⟨(R u65 Z446 65),(R u78 Z1536 78),Z2479,Z3617⟩,⟨(R u78 Z708 78),(R (R u36 Z1843 36) u44 44),Z2811,Z3832⟩,⟨(R (R Z983 u81 81) u91 91),Z2064,(R u124 (R Z3099 u122 122) 124),Z4068⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2367,Z3341⟩,⟨(R u78 Z492 78),(R u79 Z1587 79),(R (R u114 Z2593 114) u122 122),Z3666⟩,⟨(R u79 Z773 79),(R u101 Z1934 101),Z2851,Z3884⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4140⟩⟩,⟨⟨(R u36 Z157 36),(R u92 Z1328 92),Z2399,Z3500⟩,⟨(R u79 Z539 79),(R u92 Z1651 92),(R u36 Z2653 36),Z3742⟩,⟨(R u79 Z810 79),(R u101 Z1987 101),Z2889,Z3925⟩,⟨(R u85 Z1108 85),Z2198,(R (R Z3233 u59 59) u64 64),(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1493 85),(R u79 Z2428 79),Z3563⟩,⟨(R u92 Z597 92),Z1782,Z2767,Z3792⟩,⟨(R u114 Z924 114),(R u36 Z2028 36),(R u121 Z2939 121),Z4033⟩,⟨(R u85 Z1167 85),(R u124 Z2261 124),Z3292,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1218,Z2343,Z3319⟩,⟨Z459,(R u78 Z1543 78),Z2485,Z3632⟩,⟨(R u78 Z717 78),(R u101 Z1891 101),Z2815,Z3868⟩,⟨(R Z1011 u28 28),(R u57 Z2076 57),(R u57 Z3112 57),Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u78 Z2371 78),Z3427⟩,⟨(R u78 Z498 78),(R u79 Z1599 79),(R Z2616 u59 59),Z3707⟩,⟨Z777,(R u101 Z1939 101),(R Z2858 u117 117),Z3900⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2164 u122 122),Z3186,Z4163⟩⟩,⟨⟨(R u36 Z161 36),(R u124 (R u92 Z1436 92) 124),Z2413,Z3508⟩,⟨(R u79 Z551 79),(R u36 Z1727 36),(R (R Z2669 u50 50) u60 60),Z3758⟩,⟨(R u78 Z814 78),(R u101 Z1997 101),Z2909,Z3933⟩,⟨(R u85 Z1112 85),Z2211,Z3239,(R u85 Z1112 85)⟩⟩,⟨⟨Z400,Z1504,Z2444,Z3569⟩,⟨(R u92 Z607 92),Z1810,(R u114 Z2790 114),Z3816⟩,⟨(R u114 Z928 114),Z2045,(R u121 Z2943 121),Z4040⟩,⟨(R u85 Z1171 85),(R Z2271 u100 100),(R u124 Z3296 124),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1223,(R Z2354 u14 14),Z3325⟩,⟨Z473,Z1548,(R u121 (R u114 Z2516 114) 121),Z3653⟩,⟨(R u78 Z721 78),(R u37 Z1906 37),Z2837,Z3876⟩,⟨(R u92 Z1017 92),(R u121 Z2100 121),(R u121 Z3137 121),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),(R u78 Z2375 78),Z3436⟩,⟨(R u78 Z504 78),(R (R Z1628 u28 28) u64 64),Z2636,Z3713⟩,⟨Z797,(R u37 Z1960 37),Z2871,Z3907⟩,⟨(R u21 Z1080 21),(R Z2169 u122 122),(R Z3205 u122 122),(R u21 Z1080 21)⟩⟩,⟨⟨Z179,(R u92 (R Z1441 u91 91) 92),(R u79 Z2417 79),Z3514⟩,⟨Z566,(R u114 Z1758 114),(R u124 Z2678 124),Z3762⟩,⟨(R u78 Z819 78),Z2011,(R u57 Z2924 57),Z4017⟩,⟨(R u21 Z1133 21),Z2219,Z3246,(R u21 Z1133 21)⟩⟩,⟨⟨Z404,Z1515,(R (R Z2458 u44 44) u64 64),Z3609⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1819 36),Z2794,Z3823⟩,⟨Z943,Z2052,(R u124 (R u121 Z3027 121) 124),(R (R Z4050 u27 27) u91 91)⟩,⟨Z1191,(R u101 Z2310 101),Z3300,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1199,Z2325,Z3305⟩,⟨(R u65 Z437 65),Z1530,Z2472,Z3614⟩,⟨(R u78 Z702 78),(R (R u36 Z1839 36) u44 44),Z2799,Z3829⟩,⟨Z969,(R Z2060 u100 100),(R u124 (R u92 Z3096 92) 124),(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R u78 Z2362 78),Z3335⟩,⟨(R u78 Z486 78),(R (R Z1579 u15 15) u27 27),(R (R u114 Z2589 114) u122 122),Z3661⟩,⟨(R u79 Z766 79),(R u37 Z1913 37),Z2842,Z3881⟩,⟨Z1038,Z2135,(R Z3155 u117 117),Z4129⟩⟩,⟨⟨(R u36 Z151 36),(R u92 Z1317 92),Z2388,Z3491⟩,⟨Z521,(R u92 Z1638 92),Z2645,Z3721⟩,⟨(R u79 (R u78 Z806 78) 79),Z1983,(R Z2884 u64 64),Z3916⟩,⟨(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),Z3211,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1484 85),Z2425,Z3522⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1773 36),(R u124 (R u114 Z2688 114) 124),Z3787⟩,⟨(R (R Z906 u17 17) u50 50),(R u36 Z2022 36),(R u121 Z2935 121),Z4027⟩,⟨(R u85 Z1158 85),(R u124 Z2255 124),Z3262,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨Z35,Z1214,Z2335,Z3314⟩,⟨(R u65 Z449 65),(R u78 Z1540 78),Z2482,Z3618⟩,⟨(R u78 Z709 78),(R (R u36 Z1844 36) u44 44),Z2812,Z3854⟩,⟨(R Z985 u81 81),(R u57 Z2067 57),Z3105,Z4069⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R u78 Z2368 78),Z3417⟩,⟨Z495,Z1588,Z2594,Z3668⟩,⟨(R u79 Z774 79),(R u101 Z1936 101),Z2852,Z3885⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4150⟩⟩,⟨⟨Z158,(R Z1339 u122 122),Z2409,Z3501⟩,⟨Z542,Z1656,Z2654,Z3745⟩,⟨(R u79 Z811 79),(R u101 Z1988 101),Z2899,Z3929⟩,⟨(R u85 Z1109 85),Z2201,(R (R Z3234 u59 59) u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1496,Z2429,Z3564⟩,⟨(R u92 Z601 92),Z1785,Z2768,Z3794⟩,⟨(R u114 Z925 114),(R u36 Z2029 36),(R u121 Z2940 121),(R (R Z4034 u27 27) u91 91)⟩,⟨(R u85 Z1168 85),Z2262,Z3293,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1220,Z2346,Z3321⟩,⟨Z462,Z1544,Z2486,Z3635⟩,⟨(R u78 Z718 78),(R u101 Z1895 101),Z2823,Z3873⟩,⟨(R Z1013 u28 28),(R u57 Z2080 57),(R u57 Z3117 57),Z4077⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2372,Z3432⟩,⟨Z500,(R Z1601 u91 91),(R Z2618 u59 59),Z3708⟩,⟨Z794,(R u101 Z1941 101),Z2859,Z3901⟩,⟨Z1076,(R Z2166 u122 122),Z3187,Z4164⟩⟩,⟨⟨Z172,(R u124 (R u92 Z1438 92) 124),Z2414,Z3509⟩,⟨(R u79 Z556 79),(R (R Z1737 u33 33) u50 50),(R u114 Z2674 114),Z3759⟩,⟨(R u78 Z816 78),(R u101 Z1998 101),Z2910,Z3936⟩,⟨Z1129,Z2214,Z3240,Z1129⟩⟩,⟨⟨Z401,Z1507,Z2450,Z3570⟩,⟨(R u92 Z610 92),Z1811,(R u114 Z2791 114),Z3817⟩,⟨(R u114 Z929 114),Z2046,(R u121 Z2944 121),Z4046⟩,⟨Z1182,(R u37 Z2278 37),(R u124 Z3297 124),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1224,Z2356,Z3327⟩,⟨Z474,Z1553,(R u114 Z2579 114),Z3654⟩,⟨(R u78 Z722 78),(R u37 Z1907 37),Z2838,Z3877⟩,⟨(R u92 Z1020 92),(R u121 Z2102 121),(R u121 Z3138 121),Z4117⟩⟩,⟨⟨(R u65 Z130 65),(R Z1313 u58 58),Z2382,Z3437⟩,⟨Z505,(R (R Z1629 u28 28) u64 64),Z2639,Z3715⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1961 37),(R Z2880 u64 64),Z3908⟩,⟨(R u21 Z1081 21),Z2170,(R Z3206 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1449 21),(R u79 Z2418 79),Z3515⟩,⟨Z567,(R (R Z1760 u97 97) u100 100),Z2680,Z3763⟩,⟨Z883,(R u36 Z2016 36),(R u57 Z2925 57),(R (R Z4018 u27 27) u91 91)⟩,⟨(R u21 Z1142 21),Z2220,Z3258,(R u21 Z1142 21)⟩⟩,⟨⟨Z405,Z1518,(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1822 36),Z2795,Z3825⟩,⟨Z946,Z2053,(R u124 (R u121 Z3028 121) 124),(R (R Z4054 u27 27) u91 91)⟩,⟨Z1193,(R u101 Z2316 101),(R u124 Z3301 124),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1200,Z2329,(R u124 Z3307 124)⟩,⟨(R u65 Z440 65),(R u78 Z1532 78),Z2474,Z3615⟩,⟨(R u78 Z703 78),(R (R u36 Z1840 36) u44 44),(R Z2803 u117 117),Z3830⟩,⟨Z972,(R Z2062 u100 100),(R u124 (R u92 Z3097 92) 124),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R u78 Z2365 78),Z3337⟩,⟨Z489,(R u79 Z1582 79),(R (R u114 Z2591 114) u122 122),Z3663⟩,⟨(R u79 Z771 79),(R u101 Z1932 101),Z2849,Z3882⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),Z3158,Z4134⟩⟩,⟨⟨Z155,(R u92 Z1325 92),Z2390,Z3495⟩,⟨(R (R Z533 u15 15) u27 27),(R u92 Z1639 92),Z2646,Z3722⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1985 101),(R Z2885 u64 64),Z3917⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3231,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1487 85),(R u79 Z2426 79),Z3524⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1774 36),(R u124 Z2691 124),Z3789⟩,⟨(R (R Z908 u17 17) u50 50),(R u36 Z2023 36),(R u121 Z2936 121),Z4030⟩,⟨(R u85 Z1159 85),Z2256,Z3263,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1215,Z2340,Z3317⟩,⟨(R u65 Z450 65),Z1541,Z2483,Z3619⟩,⟨(R u78 Z712 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2813,Z3861⟩,⟨Z989,(R u57 Z2070 57),(R u57 Z3106 57),Z4070⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),Z2369,Z3424⟩,⟨(R u78 Z496 78),(R u79 Z1589 79),Z2613,Z3670⟩,⟨(R u79 Z775 79),(R u101 Z1937 101),(R Z2855 u117 117),Z3886⟩,⟨(R u85 Z1062 85),Z2154,(R (R Z3181 u58 58) u64 64),Z4152⟩⟩,⟨⟨(R u36 Z159 36),(R u124 (R u92 Z1433 92) 124),Z2411,Z3505⟩,⟨(R u79 Z543 79),Z1712,(R u36 Z2657 36),Z3746⟩,⟨(R u79 Z812 79),(R u101 Z1995 101),Z2907,Z3930⟩,⟨(R u85 Z1110 85),Z2205,(R (R Z3236 u59 59) u64 64),(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1500,Z2435,Z3566⟩,⟨(R u92 Z603 92),Z1808,(R (R Z2776 u50 50) u53 53),Z3810⟩,⟨Z926,(R u36 Z2030 36),(R u121 Z2941 121),Z4035⟩,⟨(R u85 Z1169 85),(R u124 Z2265 124),Z3294,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,(R Z2351 u14 14),Z3322⟩,⟨Z463,(R u78 Z1545 78),Z2487,Z3641⟩,⟨(R u78 Z719 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z3874⟩,⟨(R Z1014 u28 28),(R u121 Z2093 121),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1310 u28 28) u58 58),(R u78 Z2373 78),Z3433⟩,⟨(R u78 Z502 78),Z1606,(R Z2619 u59 59),Z3710⟩,⟨Z795,Z1958,Z2862,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u21 Z1077 21),(R Z2167 u122 122),Z3198,Z4167⟩⟩,⟨⟨Z173,(R u124 (R u92 Z1439 92) 124),(R u79 Z2415 79),Z3510⟩,⟨(R Z562 u91 91),(R u114 Z1755 114),(R u124 (R u114 Z2675 114) 124),Z3760⟩,⟨(R u78 Z817 78),(R u101 Z2000 101),Z2911,Z3938⟩,⟨(R u21 Z1130 21),Z2217,Z3242,(R u21 Z1130 21)⟩⟩,⟨⟨Z402,Z1511,(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨(R u92 Z611 92),(R (R Z1813 u97 97) u100 100),(R u114 Z2792 114),Z3818⟩,⟨(R Z930 u81 81),Z2047,(R (R u121 Z2945 121) u122 122),Z4048⟩,⟨Z1187,(R u101 Z2304 101),Z3298,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1225,Z2358,Z3328⟩,⟨Z475,Z1557,(R u114 Z2580 114),Z3656⟩,⟨(R u78 Z723 78),(R u37 Z1908 37),Z2839,Z3878⟩,⟨(R u92 Z1023 92),(R u121 Z2106 121),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),Z2383,Z3439⟩,⟨Z509,(R (R Z1631 u28 28) u64 64),Z2641,Z3716⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1970 37),(R Z2881 u64 64),Z3909⟩,⟨(R u21 Z1083 21),Z2188,(R Z3207 u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1475 85),Z2420,Z3517⟩,⟨Z576,Z1765,(R u124 Z2682 124),Z3764⟩,⟨Z894,(R u36 Z2017 36),(R u57 Z2926 57),Z4019⟩,⟨(R u21 Z1144 21),Z2221,Z3259,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1521 u14 14),(R (R Z2461 u44 44) u64 64),Z3611⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1825 36),(R u114 Z2796 114),Z3826⟩,⟨(R (R Z957 u17 17) u27 27),Z2057,(R u121 Z3036 121),(R (R Z4055 u27 27) u91 91)⟩,⟨Z1195,(R u101 Z2317 101),(R u124 Z3302 124),Z1195⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
