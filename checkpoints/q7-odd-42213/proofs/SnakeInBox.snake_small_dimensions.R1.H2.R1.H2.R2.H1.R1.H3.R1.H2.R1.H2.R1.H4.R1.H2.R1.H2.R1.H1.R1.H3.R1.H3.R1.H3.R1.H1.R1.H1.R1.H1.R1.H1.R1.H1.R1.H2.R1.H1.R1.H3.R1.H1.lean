import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 132504104607919) (lf 53331750412361) (lf 69826572574799)) (node (node (lf 44531361882121) (lf 139654620758136) (lf 44531361882121) (lf 44531361882121)) (lf 12550824091) (lf 990910679573102740) (lf 16712130743)) (node (lf 1476558856) (lf 869299194305052832) (lf 123709890978005) (lf 3318163)) (node (lf 11879620745) (lf 57729796874309) (lf 486445941139456036) (lf 3277139))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 123709085573321) (lf 140203773255855)) (node (lf 14161191059) (lf 68723570810925) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 414364152811913228) (lf 11953940561512800755716) (lf 69825364451415) (lf 3195173)) (node (lf 3288703013) (lf 972888033719779464) (lf 468430992672604198) (lf 3309933))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 103366241173668) (lf 5839167571) (lf 508967238012370992)) (node (lf 5704425477) (lf 35738356244535) (lf 1117015867454554312) (lf 68727664771132)) (node (lf 1351717) (lf 1630279) (lf 1144036915530088654) (lf 3178801)) (node (lf 1433647) (lf 7315497029) (lf 62129454227529) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 131956428636256) (lf 110510650499207) (lf 110510650499207)) (lf 1107989974220161190) (lf 50583239802948) (lf 679987)) (node (lf 5838659591) (lf 140200551833775) (lf 68725987057755) (lf 69827176415294)) (node (lf 56628540203047) (lf 118210990497927) (lf 1013431976714764448) (lf 3211591)) (node (lf 12819226767) (lf 6375989319) (lf 132507057823949) (lf 1867876)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 106114751766673) (lf 62127843434513) (lf 13503521126143398363182)) (node (lf 7674638247921714299016) (lf 4362575931) (lf 52232641372183) (lf 16577781975)) (node (lf 12483518610) (lf 106115489988768) (lf 139103322218709) (lf 3211529)) (node (lf 11141415048) (lf 468418346611163144) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 12282388627) (lf 123709085573265) (lf 1144046262788145326)) (node (lf 12013756563) (lf 139101174472891) (lf 119311441764553) (lf 13946306041455445753914)) (node (lf 532513) (lf 112713432342661) (lf 12913288357382577635406) (lf 3162407)) (node (lf 4094009381) (lf 745549) (lf 1108016365720846502) (lf 3244399))) (node (node (node (lf 13355835527) (lf 136353669906516) (lf 13355835527) (lf 13355835527)) (lf 103366241058964) (lf 5839151123) (lf 132507057660081)) (node (lf 5704687637) (lf 69823350956079) (lf 8255152219) (lf 139104127525053)) (node (lf 1315106069726666756) (lf 47833655336967) (lf 53332555735073) (lf 3227955)) (node (lf 4228243495) (lf 3984911095072614285324) (lf 68727060930661) (lf 125353990062096))) (node (node (node (lf 13490069641) (lf 131956697071716) (lf 13490069641) (lf 13490069641)) (lf 9076653868811560468630) (lf 121510599237843) (lf 2023635)) (node (lf 10256777044238822162438) (lf 1581121) (lf 8389369947) (lf 1148555360443678910)) (node (lf 1324114368627269638) (lf 127007486173319) (lf 1859683) (lf 3162443)) (node (lf 1450033) (lf 7449731087) (lf 132507057627309) (lf 2064508)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 16174686353) (lf 53331750395921) (lf 132507192058063)) (node (lf 1204243) (lf 8389107771) (lf 51682885550102) (lf 2039929)) (node (lf 4093911061) (lf 42336097181701) (lf 1135030266232520908) (lf 3162383)) (node (lf 483373) (lf 110514274869385) (lf 1062975421309026468) (lf 3342687))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (lf 33538661834789) (lf 123709085556881) (lf 62129856946257)) (node (lf 3556941843) (lf 139101174472877) (lf 136903762043081) (lf 17114816731)) (node (lf 6510092321) (lf 125908377247941) (lf 140202833862871) (lf 3309863)) (node (lf 11879686309) (lf 1794253) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 34088551858214) (lf 14698586323) (lf 1085498367919390896)) (node (lf 98966046916740) (lf 11732696719620923932718) (lf 14967087323) (lf 1139548160517701820)) (node (lf 12148056197) (lf 12027736550504854519879) (lf 53332488618016) (lf 3309887)) (node (lf 7449600047) (lf 14832738501) (lf 68727060930605) (lf 139647641436176))) (node (node (node (lf 112709673787525) (lf 131956831289446) (lf 112709673787525) (lf 112709673787525)) (lf 4228341811) (lf 121510599237829) (lf 2056371)) (node (lf 117657878806662) (lf 35738289143840) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 12282290311) (lf 1035945575462789254) (lf 15436906723) (lf 3293515)) (node (lf 35737416605713) (lf 16040730831) (lf 139104127393965) (lf 109963242962996)))) (node (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 3557187603) (lf 62128917192721) (lf 132507191861423)) (node (lf 3025491222364862709779) (lf 4362575917) (lf 135804653068439) (lf 16712122584)) (node (lf 6241624085) (lf 55531042086981) (lf 69825498701915) (lf 3293463)) (node (lf 1532077) (lf 119311039013001) (lf 56631493189671) (lf 3309923))) (node (node (node (lf 4764917767) (lf 136352864600136) (lf 4764917767) (lf 4764917767)) (lf 32988906012692) (lf 132506252353681) (lf 62129722499121)) (node (lf 172037) (lf 1135012671898730668) (lf 136904298930377) (lf 68727732019293)) (node (lf 53330676293649) (lf 1026937276964864197) (lf 1008928926708973774) (lf 3244331)) (node (lf 15906218149) (lf 5436448837) (lf 66528037642343) (lf 1179664))) (node (node (node (lf 4899020805) (lf 138552827412566) (lf 4899020805) (lf 4899020805)) (lf 105015642841239) (lf 14698569875) (lf 1007699)) (node (lf 1237015) (lf 106115691372719) (lf 16846151899) (lf 69827243532351)) (node (lf 125906229436549) (lf 118211393167559) (lf 123709890961569) (lf 3227973)) (node (lf 11879702671) (lf 1695823) (lf 13429734148748914294828) (lf 1638472))) (node (node (node (lf 113811198713999) (lf 136355548954736) (lf 113811198713999) (lf 113811198713999)) (lf 12685107355) (lf 990910679573217476) (lf 1126035161941164210)) (node (lf 2214764553) (lf 106115691421873) (lf 6241820749) (lf 3227907)) (node (lf 127005338427527) (lf 57729259987013) (lf 55531981545509) (lf 3293521)) (node (lf 11216124826914795126800) (lf 16040845519) (lf 1957999) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 12953460909) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 44533509398537) (lf 139654889193596) (lf 44533509398537) (lf 44533509398537)) (lf 9224227824150620029082) (lf 1761367) (lf 17114783975)) (node (lf 2147663880) (lf 106115624304816) (lf 139103322218715) (lf 3326211)) (node (lf 96768164659336) (lf 57729259970569) (lf 468429893160960036) (lf 3293523))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 132505178595529) (lf 1144046262788341966)) (node (lf 10403111059) (lf 8389107765) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 414364153214566412) (lf 11953940565911115702276) (lf 69825364418639) (lf 3227941)) (node (lf 4094042157) (lf 972891882211819656) (lf 495453140528185382) (lf 3342701))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 103366241173652) (lf 6107603027) (lf 508966138500743216)) (node (lf 5704687637) (lf 69823350956091) (lf 1794139) (lf 68726725247036)) (node (lf 55528894341157) (lf 47834058006599) (lf 1843297) (lf 3211569)) (node (lf 3288719399) (lf 5167947789) (lf 66527500738633) (lf 116557896908816))) (node (node (node (lf 13490004103) (lf 138553498501216) (lf 13490004103) (lf 13490004103)) (lf 1107989974220161174) (lf 50583239802900) (lf 67076786634802)) (node (lf 5838921751) (lf 864796144299327662) (lf 6510321755) (lf 69826371108926)) (node (lf 56628540137479) (lf 127007083520135) (lf 1013431976714698912) (lf 3227975)) (node (lf 16040583343) (lf 7449731143) (lf 132507057823917) (lf 1884262)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 132504104607917) (lf 53331750395977) (lf 13503584177088541343790)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 51682885648454) (lf 16577781943)) (node (lf 14631002258) (lf 1613893) (lf 139103322218701) (lf 3326217)) (node (lf 11812520072) (lf 468418346611146760) (lf 129757741859012) (lf 3277151))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 123709085556937) (lf 1144045712428351662)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 136903762043093) (lf 17114833147)) (node (lf 794657) (lf 125908377215173) (lf 123710025195735) (lf 3211559)) (node (lf 3020201997) (lf 745551) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 6107586579) (lf 132507124990160)) (node (lf 46732801122309) (lf 69823216705591) (lf 6376087635) (lf 139105000063196)) (node (lf 12148121765) (lf 56629748359175) (lf 53332622934096) (lf 3309875)) (node (lf 3154436111) (lf 14027432133) (lf 62129722662989) (lf 126453501706256))) (node (node (node (lf 900799099506311300) (lf 136354743648356) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228358203) (lf 121510330785989) (lf 2023603)) (node (lf 118209782145171) (lf 35738356260913) (lf 53332555767885) (lf 1148555360443547838)) (node (lf 12282355879) (lf 127008023044231) (lf 6913040483) (lf 3195211)) (node (lf 35737416622097) (lf 4058707078566841466894) (lf 139104127590605) (lf 2080894)))) (node (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 1466419) (lf 62128917192777) (lf 132507192058031)) (node (lf 1543675923) (lf 35738221977645) (lf 122610110881991) (lf 16712122584)) (node (lf 6241394709) (lf 55531042054213) (lf 1135028616763703500) (lf 3162391)) (node (lf 483375) (lf 114912455614601) (lf 129757741613220) (lf 3162467))) (node (node (node (lf 2617319431) (lf 125357748158536) (lf 2617319431) (lf 2617319431)) (lf 29140480991253) (lf 132506252353737) (lf 62129856946225)) (node (lf 5704425491) (lf 139100905971885) (lf 123709622493385) (lf 17114816699)) (node (lf 4362346513) (lf 117111747289221) (lf 140202833862863) (lf 3326247)) (node (lf 12685025453) (lf 1794255) (lf 62129454243941) (lf 3187075))) (node (node (node (lf 1140924423) (lf 126458199326806) (lf 1140924423) (lf 1140924423)) (lf 34088551858198) (lf 14295916691) (lf 132507124760752)) (node (lf 116558232961156) (lf 11732696719070832541742) (lf 16846135515) (lf 139104060407996)) (node (lf 15369412773) (lf 12027664488512367419398) (lf 123710025212065) (lf 3326271)) (node (lf 4058562945784431820814) (lf 15906480325) (lf 62129722466349) (lf 1474612))) (node (node (node (lf 112161729912964) (lf 136354877866086) (lf 112161729912964) (lf 112161729912964)) (lf 4228341787) (lf 121510599237781) (lf 1859795)) (node (lf 2214780949) (lf 292768064666468384) (lf 6510321741) (lf 3162371)) (node (lf 15503646887) (lf 1035945575865442438) (lf 1876069) (lf 3342667)) (node (lf 62126769446957) (lf 14966972615) (lf 1080994217999302828) (lf 116560312827956)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 3959873587) (lf 101553310987325458780586000) (lf 140203773452495)) (node (lf 10134659219) (lf 68723839311917) (lf 9076798002144061571270) (lf 2040024)) (node (lf 270233571573268492) (lf 46734412128261) (lf 53332690001999) (lf 3326231)) (node (lf 1532079) (lf 972891882211819716) (lf 61029808136231) (lf 3342691))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (lf 29140413874196) (lf 8855446076609906933904) (lf 62129454063665)) (node (lf 434197) (lf 1135011022429913260) (lf 1008925627905638600) (lf 68726792364093)) (node (lf 123708011454609) (lf 954875284611965060) (lf 1144037465621479638) (lf 3260715)) (node (lf 12684992653) (lf 6241787981) (lf 62129454243913) (lf 98965710602256))) (node (node (node (lf 4899086345) (lf 139652339056726) (lf 4899086345) (lf 4899086345)) (lf 100617327796375) (lf 981902380739747986) (lf 1007667)) (node (lf 3691175955) (lf 140200686117047) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 1026919682631049348) (lf 127007486189767) (lf 123709890896033) (lf 3293509)) (node (lf 16040468655) (lf 5436465223) (lf 13429788193594314162220) (lf 1736788))) (node (node (node (lf 113259362508934) (lf 138554572243056) (lf 113259362508934) (lf 113259362508934)) (lf 16845873339) (lf 990910679573217428) (lf 17114800375)) (node (lf 17593662603272) (lf 106115691421857) (lf 8389369941) (lf 3252619)) (node (lf 127005875298439) (lf 40136939708425) (lf 57731139018789) (lf 3342673)) (node (lf 12953460911) (lf 16040714383) (lf 69826572574823) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 109963377180726) (lf 155655) (lf 155655)) (lf 11879686289) (lf 62128917192783) (lf 69826438291535)) (node (lf 114909770817673) (lf 1548349) (lf 52232641470535) (lf 17114783959)) (node (lf 2147647496) (lf 106115624304800) (lf 139103053766869) (lf 3350935)) (node (lf 11812520100) (lf 468418346611163204) (lf 486445941139210276) (lf 3342675))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 114912858284177) (lf 1144046262788341934)) (node (lf 12013723795) (lf 8389107757) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 1318945) (lf 117111747322053) (lf 12913153249393756520526) (lf 3309861)) (node (lf 3288702989) (lf 972891882211803272) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 99517749035156) (lf 5704933395) (lf 132507192107217)) (node (lf 3556941829) (lf 35738356211759) (lf 6376104027) (lf 139105067180253)) (node (lf 55528894275589) (lf 56630151028807) (lf 53332690051153) (lf 3244337)) (node (lf 4228259887) (lf 7315628109) (lf 66528037642313) (lf 117657408552976))) (node (node (node (lf 9731907717) (lf 139653010145376) (lf 9731907717) (lf 9731907717)) (lf 1107986125593821334) (lf 46734747664404) (lf 2056439)) (node (lf 47832446984211) (lf 1144019871287689390) (lf 68725718605909) (lf 140204578824383)) (node (lf 1324087980348203014) (lf 127008023109831) (lf 1013431976446263456) (lf 3293511)) (node (lf 16040452239) (lf 5302181903) (lf 139104396091597) (lf 1966192)))) (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 12953460881) (lf 62127843418185) (lf 13503584176538181550126)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 51682885648406) (lf 16577650871)) (node (lf 14631256219) (lf 46734412161093) (lf 139103053717709) (lf 3244301)) (node (lf 11812503688) (lf 114912455614661) (lf 129757741858980) (lf 3293535))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (lf 837769598330101906) (lf 132505178579145) (lf 1974385)) (node (lf 1220629) (lf 106115557138605) (lf 123709622509769) (lf 16980599003)) (node (lf 4362346513) (lf 117111478853765) (lf 140202833862875) (lf 3227943)) (node (lf 7315234853) (lf 181425459019852) (lf 1108012517094375590) (lf 3309935))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (lf 34638307680295) (lf 12470404365078758055954) (lf 132507124990128)) (node (lf 117110136283283) (lf 69823216672815) (lf 8255168603) (lf 139105000063164)) (node (lf 11611185285) (lf 56630687948871) (lf 53332622934048) (lf 3211583)) (node (lf 7449468967) (lf 14832771277) (lf 62129722662957) (lf 131951059927056))) (node (node (node (lf 5167521805) (lf 138553766936676) (lf 5167521805) (lf 5167521805)) (lf 4094124083) (lf 121510330785941) (lf 2056419)) (node (lf 118209782145159) (lf 35738356260897) (lf 68725987057749) (lf 1148555359906676926)) (node (lf 11745419399) (lf 963883583378350214) (lf 194620404039779) (lf 3244363)) (node (lf 62126769446959) (lf 14027448519) (lf 139104127590573) (lf 100067638165556)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 3691421747) (lf 53331750363153) (lf 140203907735759)) (node (lf 1812127763) (lf 4362575925) (lf 122610110881943) (lf 2040054)) (node (lf 6241624097) (lf 46734143692805) (lf 1826911) (lf 3227927)) (node (lf 163831125229612) (lf 119310502125705) (lf 1892455) (lf 3195235))) (node (node (node (lf 4764803079) (lf 126457259802696) (lf 4764803079) (lf 4764803079)) (lf 33538661720085) (lf 123709085524113) (lf 62129856716849)) (node (lf 5704425491) (lf 864795044787683500) (lf 136904298930389) (lf 16846119099)) (node (lf 6509830161) (lf 125907840311429) (lf 140202699612375) (lf 3162411)) (node (lf 15906250925) (lf 14631420108) (lf 66527500755045) (lf 3219847))) (node (node (node (lf 4899020807) (lf 131955757547606) (lf 4899020807) (lf 4899020807)) (lf 30239925518358) (lf 14698602707) (lf 132506990543024)) (node (lf 116560313360530) (lf 106115691405495) (lf 14832853147) (lf 2089087)) (node (lf 15369281669) (lf 12027736546106405347334) (lf 123710025179297) (lf 3350935)) (node (lf 11879702695) (lf 15906611405) (lf 68726792429645) (lf 1490998))) (node (node (node (lf 1216014783430656015) (lf 138553901154406) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 8254906427) (lf 119311307415701) (lf 1859763)) (node (lf 1543675913) (lf 35738289045536) (lf 8389402717) (lf 3187075)) (node (lf 15503515783) (lf 1646665) (lf 59930162520133) (lf 3178833)) (node (lf 62126769446929) (lf 16040714439) (lf 1135039063399170220) (lf 117659824472116)))) (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 3691405331) (lf 101553901283135817486237712) (lf 140203773452463)) (node (lf 10403094675) (lf 8389140541) (lf 8191327264458147414166) (lf 2056315)) (node (lf 414348759649124364) (lf 55531042021381) (lf 69825498701911) (lf 3244315)) (node (lf 12483674284) (lf 7969930299079227113608) (lf 495453140528414790) (lf 3178861))) (node (node (node (lf 2582715319200744800263) (lf 139651399532616) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 32988905898004) (lf 8855446076609772716176) (lf 508967238281003088)) (node (lf 696341) (lf 1135012671898681516) (lf 1117015867454570708) (lf 68727664902236)) (node (lf 12886220944) (lf 1026932878649892996) (lf 1144037465621479630) (lf 3309867)) (node (lf 15906349229) (lf 7315529805) (lf 66527500755017) (lf 100065222246416))) (node (node (node (lf 9740205138888510980100) (lf 125359358771296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015642742935) (lf 1744981) (lf 811091)) (node (lf 5838659603) (lf 140200686117039) (lf 1810525) (lf 69827176546398)) (node (lf 1368103) (lf 113812943986823) (lf 1013431976714764496) (lf 3342661)) (node (lf 12819226791) (lf 6376005711) (lf 13429788191944442740780) (lf 1753174))) (node (node (node (lf 113261375774854) (lf 139654083887216) (lf 113261375774854) (lf 113261375774854)) (lf 12819325083) (lf 972894631594852500) (lf 16712130791)) (node (lf 17593662603272) (lf 106115691323553) (lf 8389369933) (lf 3260675)) (node (lf 1035927981531652230) (lf 44535120453641) (lf 59930162274341) (lf 3162451)) (node (lf 16174686383) (lf 8781650092566125265038) (lf 62129856897103) (lf 131953475846196))))) (node (node (node (node (node (lf 141838207991812) (lf 116560447045686) (lf 141838207991812) (lf 141838207991812)) (lf 16174686381) (lf 53331750412305) (lf 69826438291503)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 47834326425623) (lf 17114783927)) (node (lf 1270064576834265106) (lf 106115624206496) (lf 123709890928845) (lf 3178761)) (node (lf 96768164659336) (lf 468414498119122952) (lf 130307497681061) (lf 3342685))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (lf 12550856883) (lf 132506252353743) (lf 1080995317645164718)) (node (lf 14161207443) (lf 106115557187765) (lf 123709622509781) (lf 8523833403)) (node (lf 270353) (lf 125907840344261) (lf 12913288357932669026382) (lf 3326245)) (node (lf 7315267629) (lf 647245) (lf 1108016365720846534) (lf 3211631))) (node (node (node (lf 10134610055) (lf 131955623329876) (lf 10134610055) (lf 10134610055)) (lf 846776247694688404) (lf 6107619411) (lf 132507192107185)) (node (lf 5704425477) (lf 69823350956087) (lf 6241869907) (lf 139105067180221)) (node (lf 1315079681447600132) (lf 56630687899719) (lf 53332690051105) (lf 3326257)) (node (lf 7449485359) (lf 7315496973) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 13490004101) (lf 126459138850916) (lf 13490004101) (lf 13490004101)) (lf 1107989974220062870) (lf 50583239688212) (lf 2023651)) (node (lf 47832446984199) (lf 1144019321196298414) (lf 6241869909) (lf 1148555360443678942)) (node (lf 1324114369164197927) (lf 118211393151111) (lf 1013430876934635680) (lf 3342663)) (node (lf 8781505959783715618958) (lf 7449862223) (lf 139104396091565) (lf 2031736)))) (node (node (node (node (lf 9798992004) (lf 126456051843126) (lf 9798992004) (lf 9798992004)) (lf 16174817457) (lf 62128917192781) (lf 140203907735783)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 47834259308566) (lf 9372063017957162926262)) (node (lf 6241624091) (lf 55530505183301) (lf 1008927827197329612) (lf 3293453)) (node (lf 385069) (lf 119310502125765) (lf 125909249589412) (lf 3318163))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 132506252353741) (lf 62129856946281)) (node (lf 172051) (lf 139101174472885) (lf 136904298930391) (lf 16980598971)) (node (lf 6509830161) (lf 125907571875973) (lf 123710025162959) (lf 3260711)) (node (lf 7315365933) (lf 1695949) (lf 1108016365720617126) (lf 3342703))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 34638307581975) (lf 14430150867) (lf 1085498367919390896)) (node (lf 117110136283269) (lf 11732417495893935570990) (lf 6376087579) (lf 139104999932092)) (node (lf 15369347237) (lf 56630687883271) (lf 53332622835744) (lf 3277119)) (node (lf 4228243471) (lf 15906513101) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254890043) (lf 117112149942421) (lf 2056403)) (node (lf 100065692762246) (lf 35738289143856) (lf 6510321749) (lf 1148553160883421374)) (node (lf 15503581351) (lf 1035941177416278150) (lf 15504023779) (lf 3260747)) (node (lf 62125695688721) (lf 14966989007) (lf 130307497500845) (lf 105565196386356)))) (node (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 62127843385361) (lf 140203907735727)) (node (lf 5570224147) (lf 68723839311925) (lf 122609976533143) (lf 16712122584)) (node (lf 4093812749) (lf 55530236715013) (lf 53332690034775) (lf 3277079)) (node (lf 1433773) (lf 119311039013061) (lf 61029808365639) (lf 3228003))) (node (node (node (lf 2617434119) (lf 131954818023496) (lf 2617434119) (lf 2617434119)) (lf 32988906012708) (lf 132505178546321) (lf 62129722695729)) (node (lf 46732801122323) (lf 1135012671898730676) (lf 136903762026697) (lf 2072701)) (node (lf 6510092321) (lf 125908377182341) (lf 140202699579599) (lf 3195179)) (node (lf 12684992677) (lf 1679437) (lf 57731273498697) (lf 3342715))) (node (node (node (lf 1140924421) (lf 136353804124246) (lf 1140924421) (lf 1140924421)) (lf 34088551759894) (lf 14430134419) (lf 1007715)) (node (lf 116560313360516) (lf 140200686117051) (lf 14967070931) (lf 69827243663423)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 123710025113761) (lf 3178821)) (node (lf 12819243183) (lf 15906480269) (lf 68726792429613) (lf 1572928))) (node (node (node (lf 113809185431687) (lf 139653412798566) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 121510330671253) (lf 1728691)) (node (lf 2214780937) (lf 35738154827808) (lf 68725718556749) (lf 3195139)) (node (lf 127005875364007) (lf 44535120453701) (lf 59930162520101) (lf 3211601)) (node (lf 11215908654132681342992) (lf 13893165199) (lf 1135037413527748780) (lf 123157382692916)))) (node (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 11289668611578937106450) (lf 101553901350691461298487312) (lf 131407143362735)) (node (lf 12013707411) (lf 4094074925) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 414364153214615572) (lf 11953868503918762827780) (lf 69825498701903) (lf 3178789)) (node (lf 1417261) (lf 936859236700815496) (lf 495453140528414758) (lf 3244397))) (node (node (node (lf 9597689991) (lf 117661971955796) (lf 9597689991) (lf 9597689991)) (lf 103915996881045) (lf 1728595) (lf 508967238281003056)) (node (lf 3556941829) (lf 1564735) (lf 1117015867454570696) (lf 68727664902204)) (node (lf 15033704592) (lf 1026937276964839556) (lf 1144037465621446862) (lf 3326251)) (node (lf 8707709976289488437388) (lf 6241755205) (lf 66528037642341) (lf 105562780467216))) (node (node (node (lf 9731907719) (lf 126458870415456) (lf 9731907719) (lf 9731907719)) (lf 855784546461073558) (lf 51132995510293) (lf 811059)) (node (lf 3691175943) (lf 140200551866551) (lf 53332555817045) (lf 69827176546366)) (node (lf 30239724199943) (lf 127008023060679) (lf 8302034753247350751392) (lf 3162439)) (node (lf 16040452263) (lf 7449747535) (lf 139104396091621) (lf 1835104))) (node (node (node (lf 26939175837705) (lf 138555109113976) (lf 26939175837705) (lf 26939175837705)) (lf 16845889723) (lf 990909030104334484) (lf 16712130775)) (node (lf 2147663892) (lf 106115557105825) (lf 105181121531399715726983244) (lf 3293443)) (node (lf 11879637157) (lf 57729259986953) (lf 486445941139456068) (lf 3227987)) (node (lf 106114751783057) (lf 1712209) (lf 62129856897071) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2042442c3470915 0x99a443c80f0b72 0x98a12fc25f0cd6 0x1a7c37042678442) (w 0x222e220848c9113 0x223635e865908c1 0x223e16b82dd0339 0x8e2448c6590dc1)) (q (w 0x225610a88938186 0x225e34285370935 0x22662d0865f04a9 0x52244dc0c301fd) (w 0x1bcc37a889d8e3e 0x19d42d4489f800e 0x38c07f48a18cd6 0x22962fd86de9147))) (q (q (w 0x91c0a9814b0be5 0x229e33b846f07a6 0xed403980770111 0x19a433786e680ef) (w 0x177c015833c8113 0x1ab4365847908f6 0x27408448a988a2 0x22b632d82529157)) (q (w 0x11ea457c6610919 0x94a458c6cb0cde 0x1aac36548b3842a 0x22de2208462916b) (w 0x128a45cc685093d 0xd6424ec49d0cd2 0xcb423e44a38a5e 0x2ec11c48bb819e)))) (q (q (q (w 0x22fe3308295117b 0x1fe2397c7ab0e5d 0x23063fe87ff0bbe 0x1672461c6650d95) (w 0x1aac36748c58ad6 0x23262ef88b4918f 0x231a465c7b50ed5 0xacc36748cd855e)) (q (w 0x197424548cf8d56 0x234e34d881291a3 0x16b246ac65d0b05 0x235e1af868902e6) (w 0x128246cc35f0b59 0x1a7c36e48db86be 0x237e32c86dc91bb 0xc9423c48e18916))) (q (q (w 0x2396220846491c7 0x1b32473c69f0dbd 0xb1c37048e98d56 0x2172476c69f11d7) (w 0x52c0ce48ef8b6a 0x23ce101819c91e3 0x94247ac2150475 0x12020e5c1cf0396)) (q (w 0x83c18441cf864a 0x13742e386d091ef 0x85c36e82d291f3 0x19fc42d48fb8cb6) (w 0x1a0434c48fd8cf6 0x24062ef86d291ff 0x902380c7010e31 0x1e3c3b8471982a6))))) (q (q (q (q (w 0x240e0ca83ad0e7a 0x1a5a482c6170339 0x20e441789078cfe 0x242e0b882649213) (w 0x243606682250485 0x2382487c0cd001d 0xc0a1f2c3e507d2 0xd8400743e9841e)) (q (w 0x244615786ce91c3 0x1cfe0ca87050e7d 0xc0a489c68704c5 0x2456157814b111e) (w 0x67248bc65f0b05 0x1ec438a49198d5e 0x246e2fd86e28e2b 0x1c6a48ec2210485))) (q (q (w 0x6c40ce471b8e0a 0x24862f286d2923f 0x97a491c229001d 0xb7c0ce492582d6) (w 0x249e33d869485bf 0x1b4a494c20f0319 0x1a94370492b8b8e 0x19a433b8264925b)) (q (w 0x24c635684da925f 0x1192499c50b0ab9 0x1cf40ca49358cc2 0x24de33d86968e7b) (w 0x62a49cc509118d 0xfd4315493b82ea 0xd8c4918264927b 0x63249fc1730d16)))) (q (q (q (w 0x83c1834941840e 0x251610386549287 0x199436749478bce 0x48e27a81229293) (w 0x153a4a5c68d04c9 0x83c0c5494d8a3a 0x13d415186c0929f 0x243e067890e92a3)) (q (w 0xe92269c4d30cf1 0x25561ff895380a2 0x1b024abc4dd0d81 0xb1c12849598d3e) (w 0x2576195858e92b7 0x1a6235ac6b50cf1 0x198411c495f896e 0xeb446587a692c3))) (q (q (w 0x196c47549638c12 0x1b9a4b3c95b12cb 0x1ec437c49698d56 0x163c0dc85f492d7) (w 0xacc0ce496d8b16 0x25ac3b6496f8556 0x8da4b5c3ad000e 0x1ec43b64971842a)) (q (w 0x25d632b858092e7 0x122a4bbc2210489 0x1940c649798a3a 0x25f616382f492f7) (w 0x67411586af0cf1 0x260632f825092ff 0x1c0a4c1c21504a1 0x2b423347038e0a)))))) (q (q (q (q (q (w 0x261632e857e8e0b 0x89c33c498788c2 0x262e113819c9313 0x260a4c6c69f0d79) (w 0x1974232498f858e 0x264e35686789323 0x13bc4cac0c908c5 0x266633e8694932f)) (q (w 0x266e41083131031 0x20424cec1370a99 0x15424cfc80d0b92 0x17a41da49a18826) (w 0x268e329864d07da 0x269632981b50c95 0x17da349c4ab0d25 0x6724d3c64b134a))) (q (q (w 0x38c24849a98d66 0x174435f49ab8a3a 0x26be31986be935b 0x15424d8c4190a9d) (w 0x1ce40ca49b387fe 0x1c37c86fb0e73 0x1bec37c8006936b 0x1af432c84628df3)) (q (w 0x15424dbc4ed0df7 0xc0a4dcc1350832 0x118a4ddc1dd03aa 0x17da4dec23b0cc2) (w 0x26fe3268653079e 0x1ad24e0c2850d81 0x1cfc3d749c388aa 0x271e06c80fe938b)))) (q (q (q (w 0x272640683131009 0x98a4e5c3c10d79 0x9024e6c1771316 0x5bc0ce49cf8442) (w 0x274e06188f493a3 0xcea4eac5c90d79 0xc2c2c749d787a6 0x196c11c49d98282)) (q (w 0x277610a823893b7 0xc2c23349df852e 0x278e189846693c3 0x15fa4f2c1731009) (w 0x1db41d649e78cae 0x27a6153819c8edb 0x1b024f5c4150fa1 0x27be23089ed8cb2))) (q (q (w 0x26824f8c1370fad 0x17041c249f3826e 0x17bc2c649f58626 0x27de0db82428bdf) (w 0x6324fcc0c30475 0x8b24fdc05103d2 0x17b42c640a98152 0x27fe185846493fb)) (q (w 0x1a500c65b0dc1 0x632379c6f50de6 0x13bc23146f58282 0x2816071848e9407) (w 0x1532503c4ef0a99 0x3642484a098256 0x283634f89d49417 0x13b4507c0c3116d))))) (q (q (q (q (w 0x284e05e84629423 0xa0a50ac5150a99 0x2b407f4a17844e 0x286e35586e89433) (w 0x41250ec1bd0569 0x85412a4a1f80b2 0x143428283b49443 0x2896229800e9447)) (q (w 0x289e247866104a9 0x289a514c3370b1d 0x2fc0824a2b81c6 0x28be32d86c0945b) (w 0xa8c11c4a318472 0x85451ac0bb1467 0x28e61098262946f 0x28ee22982290cf1))) (q (q (w 0x200a51ec51d0a99 0x13bc45b4a3f82e6 0xa8c4494a418192 0x29164e286089487) (w 0x1afa523c44f093d 0x1e22524c5d10542 0x14a4465c3ad1196 0x292e05684628a53)) (q (w 0x1faa526c4130a95 0xab44f44a4f8a3a 0x29460db82b893d3 0xade15b81990579) (w 0xbda15ec5c70c7d 0x113c23e4a53852e 0xa7409482f694ab 0x296627d88b694af)))) (q (q (q (w 0xf3c3264a5b8192 0x19742ce4a5d8ca6 0x27a2530c48f14bf 0x298e183830503fe) (w 0x34a52cc0bd14b1 0x8244474a658136 0x241a533c3050612 0x6c412044af895e)) (q (w 0x6c60da86cd0ce2 0x1b72483c4170711 0x13ec2314a698bf6 0x1a5e25a869694d7) (w 0x29b60cb819905c9 0x29be005800901e1 0x126a538c61d0339 0x14ac24d4a738a5e))) (q (q (w 0x115c2504a7588aa 0x29e634680eb14ef 0x1baa53dc0eb001d 0x29f634682db0a62) (w 0x29fe25285550941 0x992540c56b0b3d 0x922541c04d009e 0x144c2ae4a858282)) (q (w 0x2a261fa8628950f 0x2a2e30286071205 0x16a2546c65d0b41 0x17ec5404a8f8ade) (w 0x2a4e10083069523 0x159a54ac6570b39 0x2a662858a978856 0x2a6e213852f0ac9))))))) (q (q (q (q (q (q (w 0x16c254ec5c90d7d 0x17242c24a9f8682 0x90c13b8a509543 0x19c41214a51848a) (w 0xb64105819c9547 0x2a96182830905aa 0x1242553ca8d091d 0xb540ce4aa9868e)) (q (w 0x1a1c16d82609557 0x2abe2ac849e955b 0x922523c4a7148d 0x1b32558c0210046) (w 0xd1c41b4ab38bbe 0xd1c2474ab590aa 0x247e0eb891e956f 0x247a55cc0450b59))) (q (q (w 0xc2412182490446 0x2aee33a8240923f 0x91255ec4170715 0xf3c2b34abf8cea) (w 0x2b0e21986529583 0x1272381c703000d 0x14c424e4ac58a56 0x2b2610089e8958f)) (q (w 0xc2418382d913d1 0xb9613b82e49597 0xae216fc2e105bd 0x5641224acd8336) (w 0x2b460ef8260959f 0x1a1c35582e10dd2 0x99c0ee826495a7 0x1abc0ce8ad58442)))) (q (q (q (w 0x1a2c1334ad78cca 0x99c56a82e495b3 0x2b6e1b183a285cb 0x22e24fbc9f70489) (w 0xafc12f4add8a62 0x17ec31f4adf82ba 0x2a161428a8495c3 0x190a571c1d504bd)) (q (w 0xb7c1334ae5882e 0x2ba62b585a095cf 0x1a743664aeb868e 0x884172824295db) (w 0x2b9e3438ae685cb 0x2bbe16d868704cd 0x2bc61108ad312dd 0xe8a579c9a90dd1))) (q (q (w 0x240694af58866 0x12c1304af7801a 0x2bee284847a95f3 0x2bf615882a90339) (w 0xaea57fc0c914d5 0x286a15dc1970336 0x1ba2580cafd03b6 0x15bc2d34b038ce2)) (q (w 0xb645718306960b 0x2c1e25c869a95c7 0x26a2584c29d1029 0x2c2e37786eb0c2e) (w 0x1baa586c29d10e9 0x196c34e8253057e 0xeb44b98758961f 0x2b2455249738642))))) (q (q (q (q (w 0x82c1844ac99596 0x19b42c84acb855a 0x247c18245918d96 0x1994377491f855e) (w 0xc4c43646ed8dda 0x12b425146ef9076 0x2c4634082668947 0x2a2349c67f0d25)) (q (w 0x1a0434a40a98502 0x2c4e33582428503 0x2baa49dc0631275 0xacc0d84aeb8b6e) (w 0x273634589cc8363 0xf92548c5b31521 0x85447d43e58a46 0x1bfe37f800691f7))) (q (q (w 0x1a37bc6f7000d 0x1cd40ca40078dfa 0x1cd639b81948dfb 0x87a0cac73b0329) (w 0x1d2c10f47378e92 0x1cee3b483ac843f 0xeb23a4c76b0759 0x1dc41d6474b8ede)) (q (w 0xeb63b983ac8ed3 0x11323b5c7830899 0x1e04226476f8efe 0x1dce3c2844c8ee3) (w 0x15b2226c77d0899 0x1e6c2b6477d8f2e 0x1e063ca856c8eff 0x15b23c1c7990ad9)))) (q (q (q (w 0x1edc354456d8f26 0x1c463d987108d53 0x1ca2389c7b30e25 0x1ecc3af47298f66) (w 0x1e163d987a48ebf 0x1cea37ec7b30df9 0x1ecc226473b8f66 0x15b63d9856c889b)) (q (w 0x1bda390c7b50e41 0x1ed439a46f78f6a 0x1d263da87488e6b 0x1c8a3c0c7b50f01) (w 0x1ec439647238f62 0x1d663d887588e5b 0x1cda3b1c7b10ec5 0x1ec43b747378f62))) (q (q (w 0x1df63d8877c8edf 0x652003c7ab000d 0x1eac3a541958f56 0x1c3e3c7870e8e97) (w 0x1d923adc78f0eb5 0x1e3c3bc47658f1e 0x1e363c7878c8ef3 0x1da237fc78f0dfd)) (q (w 0x1e3c3b547698f1e 0x1d4e3aa87528ed7 0x1cca393c7550e4d 0x1d5438547338eaa) (w 0x1d1e3aa87468e17 0x22a23aac9cd04bd 0xbe4580478f8762 0x1de004807685f3)))))) (q (q (q (q (q (w 0xed23c9c65f0475 0xcb400747958a66 0x142423d848108a6 0x86410b89b48f2f) (w 0x10cc19583a48f33 0x1e9634585ac8f37 0x10bc32547ab82e6 0x14b43ca47b18bc2)) (q (w 0x1ece0de86ce8f2b 0xf4c33787b58be6 0x1424458847b0902 0x27dc15c82428f6f) (w 0x912454c6710d66 0x244a458c153044a 0xa5417b49cd85be 0x2c5606484649603))) (q (q (w 0x160c0d383c11205 0xd1c3fd4b178b02 0x183c3264b198fe2 0x1bac0f182e29637) (w 0x1be2171c6ab12d2 0x123424884490692 0x2c7e0fa82f4963b 0x884590c1510489)) (q (w 0x1ff42df87f89647 0x21bc2df887c964b 0x20342df8810964f 0x20f42e1886e9653) (w 0x1f842e187d89657 0x16fc2e28832965b 0x20342e18804965f 0x210c2df88469663)))) (q (q (q (w 0x16d42df88709667 0x2cde0b8800e966b 0x1ed43654b39925e 0x2cee213855c8f6b) (w 0x2cf623c83d30f69 0x2cfe28488b50d56 0x2d063f885c30ff1 0x16a2572c5c515c9)) (q (w 0xb741834b4382e6 0x2aaa17ccafd05f2 0xc2418281ff0412 0x2aae16c83068413) (w 0x7fe1048afd03fe 0xc125a2c30b08fd 0x17e436f42f985f2 0x19b434e85b1168f))) (q (q (w 0x2d2e10982529693 0xc7a5a6c0290481 0x195c35e4b4f8eae 0x110c4b54b518b02) (w 0x2f42334b53888a 0x2d5e209838a96ab 0x160a5acc4ef16a9 0x2b432e82490282)) (q (w 0x17ca5adc46708c2 0x2d7e1ea8b5d8372 0x19ac36686cf0482 0x24d411c4b618cca) (w 0x1b3c0da891896c7 0x1aac37549198da6 0x2d9e06d86f896cb 0xeb2496c5191259))))) (q (q (q (q (w 0x18f25b4c405081e 0x19bc2504b6b8b96 0x154447c864296db 0x3a4003871691f3) (w 0x1da43d085dc800f 0x2dbe10e82528e2f 0x4944e34b7181b6 0x2dd626f846096e7)) (q (w 0x137c5bbc5190a99 0x2dee3428b6496f3 0x2df63ea82db0fd5 0xed25bfc3d50be5) (w 0x19841294b818a6a 0x15d62ba86629707 0x2dda5c2c6af0d9d 0xd741ce4b7789c6))) (q (q (w 0x2e261ea86ce970f 0x238a5c5c359112d 0x33c23d4b8d8a1a 0x2e4605786fe971f) (w 0x2e4e2b585fb0b39 0x18f25cac65b04a1 0x37c5b34b978b8e 0x2e66276855096cf)) (q (w 0x2d425cdc69f1539 0x1d3a5cec5c909da 0x9ac5cfc2d1032a 0x2e8e056847a9743) (w 0x1b025d2c4a908f5 0x2ea61488ba78d46 0x29ea5d5c6850de1 0x71c36f4bad81da)))) (q (q (q (w 0x71c3714baf838a 0x1e742ed4bb1838a 0x2e545d74bb38e76 0x1dd25cac1c50386) (w 0x2ed620e87758e76 0x2ede344835f0935 0x1d722edc1a70bb5 0x6c5dcc31f0e06)) (q (w 0x113c254849e9777 0x2efe0ef896e977b 0xb6c18182ad1615 0x1d1e3a383ac9783) (w 0x2f0e0e281c304ad 0x261a5e2c1a30d85 0x2e9a5e3c5d50632 0xe42d04bc98516))) (q (q (w 0x71c0e18a809797 0x2f3e2b58580979b 0x118c233831916a5 0x2f4e1f3859c97a3) (w 0x2f2a5eac2af1239 0x1be43a24bcb806e 0x2f66307865297af 0x1db25edc56b0afd)) (q (w 0xabc4e74bdd8802 0xefc1e2858497bf 0x1db405786f897c3 0x2f9616786de97c7) (w 0x1b3a5d2c44f1749 0xabc5f3c2470ce2 0x2fae39f87a297d3 0x1a9c37045db8bb6)))))))) (q (q (q (q (q (q (q (w 0xf142bf4bed8586 0x2fc61af85a697df 0x15ac5e54bf38c1e 0x2fde21b839e97eb) (w 0x1b725fcc28505e1 0x2fee28f854f07be 0x2ff62eb81a30d7d 0x198a5ffc2c305e1)) (q (w 0x300635c85778aee 0x3a601c9e70d7d 0x1aec2c24c05805a 0x175c4ba8bfc980f) (w 0x2cc04b846297fb 0x2f160d38bc49813 0x302e22784a911b5 0x1b82133c68d04cd))) (q (q (w 0x13c2524c0d857e 0x304628a849c981f 0x3042609c1410b09 0x1a9c36f4c118682) (w 0x11f41e88510982b 0x306630a8968982f 0x306e15985e711d1 0x30761dc83bd1119)) (q (w 0x307e3b487a10bb1 0x1952610c3ff0745 0x183c2d44c238b8e 0x2ffe1458bfe984b) (w 0x16a2613c2c905e9 0x2c2a614c61302ee 0x1a1c16d8bc10416 0xb4e3a782d29783)))) (q (q (q (w 0x1bc2615c28512b1 0x2eb424f4c2d8cda 0x3b42504c2f8d1a 0xe72618c68d06c2) (w 0xb7c3754c33864a 0x30de3558c1b186b 0x94a61cc44308c1 0x223c585496592ca)) (q (w 0x8044478af29877 0xc5c1c34af38416 0x30fe10d8252987b 0x2eda620c5d50d79) (w 0x1b325dbc4a9089e 0xafc1814c438c8e 0x311e1af83a2988b 0x11ec23e83d10679))) (q (q (w 0x312e00580cd1893 0x1532626c6af0d99 0x184c2d74c4f87ba 0x126c02680ee98a3) (w 0x14643b44c53893e 0x14643b64c558a3e 0x110c5ba4c578a3e 0x113c255847a96eb)) (q (w 0x316e306863e98b3 0x153262ec4dd0a99 0x10442a84c5f89da 0x318e27a854c98c3) (w 0x319610582010339 0x912633cc1b111d 0xd042524c698ce2 0x19cc2d64c6b81b2))))) (q (q (q (q (w 0x13b440a4c6d894a 0x2d6c14289ee98df 0x13b42e4898696b7 0x31c61ac83b4930f) (w 0x22ea639c3b90afd 0xca41d24c75889e 0x31e635086bc98ef 0xe6a4b2c2c712c9)) (q (w 0xe6a63dc3a3004a 0x33423e4c7d867e 0x2d365a6824298ff 0x25a4640c1e30c4d) (w 0x2e244744c8396f6 0xd84076849c9713 0x269e30a89a6990b 0x321e2f2850d1169))) (q (q (w 0x10041c283e10a9d 0x322e02a81029913 0x40a535c0bd14d5 0x2f3417a4c8d86fa) (w 0x2f4e1a28bd2991f 0x324618785d50afd 0xd4a649c3d30679 0x1d6c3d04c958076)) (q (w 0x223264bc5d90642 0x154218cc5d50632 0x1440c34c4f989e 0xb140b082509933) (w 0x32760b182549937 0x1cf439c86ff16ce 0xf7c1ed859c993f 0x17c032800e9943)))) (q (q (q (w 0x32963d3860a9947 0x9820f8c1f105ed 0x171c3614ca782d6 0x32ae29a849a9953) (w 0x2fca656c1ad028d 0x3042334bf38d0a 0xa5c35f4caf863a 0x32ce1fa836e9963)) (q (w 0x141c65ac5010769 0x1a6a65cc479196f 0x10542a74cbb896e 0x7c0394cbd826a) (w 0x281a039c08b011a 0xb1c178408d8262 0x33062108564997f 0x18fa661c5fb11b9))) (q (q (w 0x1a1c50d4cc58b92 0x33262a986ce998f 0x1b2a665c5090901 0x1a1c17c4ccd8bbe) (w 0x319455542f985b6 0x333e55282a915fa 0x2bca5adc31316b5 0x255a579c6830c1e)) (q (w 0x1141b74957850a 0x334624f84a10a5e 0x195255cc0431571 0x191c4744cd38bc2) (w 0x286c30b8afd0606 0x3356209854e8c8f 0x335e24f83f306dd 0x33662fe83450b39)))))) (q (q (q (q (q (w 0x336e565888f0609 0x337637987570641 0x97c0ae8a8d1109 0x222455482bf01b2) (w 0x1632546c3470b7a 0x163266fc5e302ae 0x170c5ad4ce18ade 0x338e2b7858a96b7)) (q (w 0x1282568c1e315a1 0x2be45884ce5889e 0x191a673c2210d02 0xc4c5aa4ce998ce) (w 0x18745818aac96ab 0x180436e4b0382ee 0x2ece0d68bb299d7 0x33b606e80e10e05))) (q (q (w 0x33be3b683ad163a 0xfaa678c1b50605 0x18041a183e587ca 0x177c461869487d7) (w 0x33ce391876c9187 0x1a6267ac44f08f1 0x2b444d446998962 0x33de16f86ed0dd6)) (q (w 0x11e267cc3130b05 0x2af267dc4b30656 0x14243694abd80b6 0x33fe219865499fb) (w 0x7fa483c05b120d 0x16cc2c041ff8276 0x145c2a64d018ad6 0x2f1417b4d0389c2)))) (q (q (q (w 0x10cc2b24bc58536 0x132c2314d05895a 0x15bc33c4d07898a 0x342e077849e9a13) (w 0x343623c802b08f5 0x3fa687c12b0aa1 0x344e0958d118176 0x228a68ac13701fd)) (q (w 0x26bc36f4d17817a 0x13ec14e8958935f 0x346e28e808c9a33 0x347621984ad0ab9) (w 0x186c1adc35b0b4d 0x54c1244d1f8d06 0x1a0c30786e69a43 0x14bc210855e9a47))) (q (q (w 0x349e29986ec9a4b 0x1a242504d298c2a 0x236e34488da9a57 0x31f2696c32b08f9) (w 0x12b42f28c7d98f6 0x1b32697ccff0866 0x34c62f686ab0562 0x2572699c7230291)) (q (w 0x10a42b24d358ade 0x127c1f984a09a6f 0x19fc255849e9a73 0x11ec1e8847c9a77) (w 0x305e60b847a9a7b 0x127a69fc29705e1 0x17ca6a0c49b009a 0x12ac6a04d4387a6))))) (q (q (q (q (w 0x16326a2c67f089e 0x179419e4d478bbe 0x16c0814d498bbe 0x1b9c64086ea9a97) (w 0x353610886529903 0x2e326a7c51d11d9 0x26c25c6c44f0952 0x19bc3674d51826a)) (q (w 0x19943378d409aa7 0x2b0656086d29aab 0x28ca6abc12905e1 0x17ec4734a33842a) (w 0x356e10786549ab3 0x31326aec32b0901 0x75c3284c4d8bbe 0x35862298d2c9abf))) (q (q (w 0x24c26b1c56f0b1d 0xb1c17749318a56 0x14b435884da9acb 0x35a633786ca9acf) (w 0x35ae1e583cf08f2 0x94a4d6c29b1359 0x35be10a8d6d858e 0x6f42fa4d7181c6)) (q (w 0x35d622a8d409ae7 0x194a34cc67f0d31 0x85445e4d778846 0x108c195839a9af3) (w 0x5042c94d7b86b2 0x35fe30c864c9afb 0x126a6c0c3ef0739 0x19240c64d8386de)))) (q (q (q (w 0x33d61958cf49b0b 0x162a6c3c455093d 0x1aac53e4d898ce6 0x363621983a49b17) (w 0x9a26c7c1730311 0x7343054d918d1a 0x365628484789b27 0x9926cbc5091169)) (q (w 0x84c11c4d9982e6 0x33c667888e89b37 0x25da60cc5331831 0x11d42c7497782a6) (w 0x31ec1e9833e9b3b 0x109c4d34d9f8736 0x22bc12a49a7875e 0x368e0ed86289b43))) (q (q (w 0x36960a982230481 0x62a479c1fb11e5 0x9826d3c16f03fa 0x11042474da98d16) (w 0xfd402283729b57 0xcfa6d6c39b074a 0x169a6d7c02b08ee 0x13141d64db18d06)) (q (w 0x1a246054db3878a 0x262634589889817 0x36d630786830b5d 0x36de16582cd1205) (w 0x16742d081cd02c9 0x36ee2b787aa9b73 0xe126dec5c90afd 0x173c20686bd077e))))))) (q (q (q (q (q (q (w 0xe2407b854e9b7f 0x33662dd8cd89b83 0x370e05b80cb0e05 0x24c26e2c4ed13dd) (w 0xed2498c50308aa 0x21c26e3c4210856 0x331a6e4c5bd0b8a 0x22bc1294cc785be)) (q (w 0x9dc0ce4dcb81c6 0x373636786cb037a 0x7e013801f0305 0x32aa013c7990471) (w 0x25423ccc68508aa 0xa8436049518d3e 0x373e28388e29957 0x1b0a699cd330e71))) (q (q (w 0xfec3134dd1835a 0x374411b4dd383ca 0xec2474dd18542 0xd526eac0e704aa) (w 0x110455b4dd787b6 0x24de25c89369bb3 0x2c826edc2d9194d 0x3b44854b21819e)) (q (w 0x31d62548c749217 0x3776094829d05e1 0x6326efc2d91249 0x75c0c24de180a2) (w 0x5c405180f09bc7 0x2a3a6f2c2610506 0x237c2464a8f82ee 0x379e33b824491bf)))) (q (q (q (w 0x37a628585f30d99 0x37ae22784a91a59 0x183c6f6c6831435 0x2fc62b78bf09bdf) (w 0x6126f8c3c10709 0x147436e4df38296 0x13d42a84df58d3e 0x31460b78c509bef)) (q (w 0x36926fcc0d90949 0x49c0824da5854e 0x27a44478a929bf7 0x250a549ccdb1596) (w 0xfd41b6494385b6 0xcac23f4cdb8b52 0x336e66d87aa9bfb 0x35da6ffc4b50d35))) (q (q (w 0xd8c2d64d778c2a 0x5340c64e0182ea 0x38161e7858a9c07 0xc0a703c22704c1) (w 0x185c57e4e09850a 0x38361f785669c17 0x2672707c6a50cc5 0x12cc2b3499d8a3a)) (q (w 0x19644bc4e118866 0x2a3a709cbfb07b6 0xffc2a74a8f8d16 0x15bc46b4e158a2a) (w 0x385e016833a91af 0x38662f2842f0ca9 0x2bea560c50b1581 0x1baa70dc44f094e))))) (q (q (q (q (w 0xf446d74e1d8d3a 0x34ee2278d3a9b5f 0x1e6a67ac4a919e9 0x16d4574479b8966) (w 0x387e2da8a8095d3 0x35aa5fac5b517e9 0x12b46924d6b879a 0x242e346890a9a4b)) (q (w 0x1e3a6bdc4a91af5 0x12cc3cb478f8a0a 0x2e4e2d98b928f2f 0x2f3a454c6ab1151) (w 0x13dc18c4bcf8b6a 0x2e263558b888633 0x310261bc687186d 0x1a146414c418776))) (q (q (w 0x2c0e3458b029907 0x2d226dec5bf1b79 0x6845fe4b498cca 0xfae29183ea97fb) (w 0x1baa67bc68719ed 0xebc21d4e218d06 0x2c06b443b887a 0xecc29f40d581aa)) (q (w 0x199c2d740d78a76 0x114c625443d8b56 0x14fe27b8bc68a77 0x30722d5c2e11605) (w 0x100c1f545af89ee 0x1f242da87ca87d7 0x2f1e031800e9607 0x2f7a53bc09b14ed)))) (q (q (q (w 0x2e45c84c1d8296 0xf5e1eb85f29723 0x118a625c1450475 0x1de43d04e2389ba) (w 0x1e861e986d28ef3 0x1634712c3d11c2d 0x389e2ef88c30b16 0x38a622480dd091d)) (q (w 0x2f5c0fc4e2b868e 0x9ac13682509c5b 0x7144c0859e84db 0xd1c2ce4981838e) (w 0x402718c56b1c5f 0x1a1c33c4e3381c6 0xacc3694e358d56 0x142c1da4e378bce))) (q (q (w 0x157271dc5031c73 0x118a71ec4330966 0xcc0b24e3f8cba 0x390e06e848c9c83) (w 0x149a722c34d12d5 0x15fa723c7490f12 0x392632e830f0b96 0x243c23f838f08f5)) (q (w 0x1a1422a84a4871f 0x39410e82549c97 0x13dc4e584609c9b 0x39461a383849c9f) (w 0x11fa729c1df0305 0x293c3ee4e55867a 0x21a42e188369caf 0x33543f24e59965e)))))) (q (q (q (q (q (w 0x397672b854c9cb7 0x1ee24bac9751539 0x29c42d84e5f825e 0x38342b04e618d06) (w 0x119c18a8b529c1b 0x398e35d85cf08c6 0x399626384cb0a95 0x399e0e181cd0c81)) (q (w 0x3652675c65919d5 0x14b41da4e69894e 0x39b60b98aac9cd7 0x7c23b8c4cb0ee1) (w 0x22c429d41f18266 0x11424e453b819a 0xd7c53a48b18082 0x148436e4e6f8d12))) (q (q (w 0x22b436f4e718d4a 0x39d63b383549ce7 0x39de29085231205 0x224a73cc5c30709) (w 0x10a41da4e7b842e 0x19cc23f44318862 0x153c1dd854c9cfb 0x3a0626885389cff)) (q (w 0x5a2741c67d101d 0x203a742c6ff0e62 0x214a743c80d0b6a 0x3a2641788511a6a) (w 0x3a2e37f873102c9 0x6725a1c56f1685 0x19c4357826502d6 0x1bcc3834e8d8cca)))) (q (q (q (w 0x1bfc3924e8f80ba 0x1ce439681649d23 0x3a5620986409d27 0x21da67cc56b19f1) (w 0x192a33dc67b0cfa 0x318a74bc5e5085a 0xfe41da4e998262 0xabc63383e89d37)) (q (w 0x3a7626883b498cf 0x3a7e0b082cd1305 0x115c34680eb093d 0x1e861e887a09d43) (w 0x3a705ce0b1435 0x8c0c24ea380ce 0x19c436540238316 0x3a9e4e8843c9d4b))) (q (q (w 0x8dc11c8019113d 0x1b741ee863c9d53 0xd0c2454eab8c02 0x50c11b4ead8a46) (w 0x5d41b585ac9d5f 0x146c28b876c9d63 0x27340b5898a9d67 0x3245184eb584be)) (q (w 0xb7c3784eb789f6 0x224e14a88929d73 0x366275dc30d12d5 0x841ce4d998d16) (w 0x94a75ec32d0902 0x2d0a75fc21501c6 0x395c4444ec18d16 0x3b16022836c9d87))))) (q (q (q (q (w 0x3b1e3b6876306a9 0x402662c5fb1989 0x17444814ec98186 0x3b3632f8e2e9d97) (w 0x159a767c6db04ad 0x1a0c3744ed18276 0x3b561a0843c9da7 0x39d276bc0e31b41)) (q (w 0xd045054e758e06 0x11243314a0b84d2 0x3b6e26e85509db3 0x276015809d001d) (w 0x3b7628e80e312c9 0x3b4a76fc3dd12d5 0x28041284ee1857e 0x3b965c18a049dc7))) (q (q (w 0x113c7344ee781c6 0x14242278d0c9cd3 0x3bae11a84669dd3 0x1602776c22104c1) (w 0x2212777c1a9035e 0x16cc6624ef19122 0xafc06c8268998b 0xd3c0738aa69de7)) (q (w 0x3bd609b82f4954f 0x3bde0a387230e71 0x3be635084e50d79 0xdba77dc66b0481) (w 0x5fc2c94efd809e 0x3c062ff89029dff 0x2392781c69f0d7d 0x37042484f058626)))) (q (q (q (w 0x370620983470b76 0x1cc2783c2c71ab1 0x3c2e6dc8f098dfe 0x38ba786c1410479) (w 0x152a787c8850cba 0x2d8a788c4130a3a 0x172c4814f138186 0xc4c2324f158b9a)) (q (w 0x327a78cc0c31e2f 0x2d9c39c4f1b8162 0x3c7e14282389e3b 0x2d6a790c0db01fd) (w 0x14745464f2389da 0x3c9604b8662951b 0x32b62c18cad0afd 0x1b72793c217046d))) (q (q (w 0x2d8a794c51f0c0a 0x25aa795c0c30626 0x139461c4f2d8a42 0x122a797c3131873) (w 0x3cc61a384470a42 0x107a799c219000d 0x148c1d6441f8eea 0xe2c1df85508eeb)) (q (w 0x1545eb4f358816 0x30525ebc1f900b2 0x30240034f378586 0x157e256855e9813) (w 0x3ce635084c50d79 0x15342a784e116d1 0x1a8c14786be9e77 0x3cfe14286d29e7b))))))))) (q (q (q (q (q (q (q (q (w 0x36f27a0c1a31205 0xbba7a1c56b0626 0x69c31e4f4583e6 0x23927a4c6411e8f) (w 0x4dc69f4f4b8616 0x3d3627585509a7f 0x38c01a8033144d 0x3d4639a872a9e9f)) (q (w 0x18f27a9c1f100b9 0x3d562e786bd0776 0x1cf27a8cf5102d1 0x22927abc2c90586) (w 0x11047274f59952a 0x3d6e1f183ac9c9f 0x167a7aec15d04ad 0x17ec5348f5f8cae))) (q (q (w 0x31862788c609ec3 0x2a9a7b1c1d10c81 0x7442cf4aa782c6 0x6bc3214f658392) (w 0x235618988d49ecf 0x265e4498661132d 0x61a7b4c15d1305 0x32c37c4f6b82b6)) (q (w 0xf9c1ee86409edb 0x2c7e0998b1e9edf 0x123a7b8c2991ead 0x3dce6768703069e) (w 0x23727bac4c90cc5 0x148c2458f7787c6 0x3dee099805c9ef3 0xe841cf84330979)))) (q (q (q (w 0x3df60948104897b 0x120c1a084bd00a2 0x3e066eb848a9eff 0x3e0e27286a10d81) (w 0x34a7c2c5d70d7d 0x34e5ea8bdf0052 0x1727c3c74d05a1 0xeb43858f89824e)) (q (w 0xefc189831d1e9e 0x11944518e331a0e 0x110450283e108c6 0x1afa7c5c0e31116) (w 0xb1c36f4f8d8d46 0x5c1bd8cdc9f1f 0x5c1bd89729f23 0x25ce247810107c2))) (q (q (w 0x25ca7c9c0170209 0x11941df888b1a0e 0x95a7cac44108c6 0x8f27cbce730b36) (w 0x1a1c43b4f998d76 0x8f27cdc2650d16 0x1bfc10f4f9d822a 0x33741a183ac843f)) (q (w 0x3e7e07080dd19da 0x8f27d0c1370aa1 0x3d6a7d1c2930286 0x3d5c37086e30992) (w 0x3e8c6768f5b8dfe 0x3741df80c3063a 0xd47bd4fa581c2 0x33b4247810101fe))))) (q (q (q (q (w 0xd47c44f7b8e16 0x33b4247810101fe 0xefc29183ad0e16 0xc4c18e8d0708c6) (w 0x3e2622080c308ca 0xe6a7c2c29b1f09 0x177c32a4fa78866 0x3eae1458f8c9f53)) (q (w 0x3eb618a834312d5 0x3d6a7d7c2af0611 0x9bc3314f5b8e06 0x3d8456f891a9f63) (w 0x3ece0bd85ac95bf 0x199434e8c0d04c5 0xb5416c819c981b 0x304a7dbc2631f6b))) (q (q (w 0x2f9e3698be70b8e 0x31c27384f912d5 0xf6c1f1863c818f 0x3ee635283ac9827) (w 0x1b827ddc6130b61 0x36c27dec6a704d6 0x9a27dfc60f0ade 0xf142ee4fc18d0e)) (q (w 0x13dc272876c9f87 0x3f1e2ef85929f8b 0x3372793c28f1e4d 0x3f262318465077e) (w 0x9be264826f0d51 0x205a264c65b0d79 0x3f2e441880117aa 0x17b434382df16c9)))) (q (q (q (w 0x1aac66686cb1022 0xa1478685909f9b 0x3eb22c8c5df1202 0xed27d6c30d0692) (w 0xf043214fcf8d5a 0x1c5a7e8cb69075a 0xb6c5b24fd38782 0x20344108fd58d0e)) (q (w 0x26607280989faf 0x30923bac5210ee9 0x1baa612c6830ade 0x1c927ecc68705b6) (w 0x1fba7edc3210eb6 0x3f7640087ed1faa 0x31a7efc66d0b15 0x18744b440b5816a))) (q (q (w 0x3945b74fe18d06 0x3f8e009838a96df 0x3ec27f2c61b0769 0x9343314fb18436) (w 0x3f9e162873c849b 0x2d44542ca850d85 0x15d635c85749fd3 0x119235ccdb71c8d)) (q (w 0x1a1c61a40b5816a 0x284a61ac6ab119e 0x30c3e94feb8882 0x3fa62e48fe89fdb) (w 0x223a6eac2151ba9 0x5ac4f44fef855a 0x53c2f1858c9fe3 0x53c2f185929fe7)))))) (q (q (q (q (q (w 0x1a1c16f8b0a9feb 0x245411188f29fef 0x245615782490486 0x24646d286af1bd1) (w 0x23dc0fd81b111e6 0x23ca0d8c2af1f5e 0x37a6184830505aa 0xaa457e88f31555)) (q (w 0x2bc448e4aab9bd2 0x19ac11182e29f5f 0x3fee06187ec9ff3 0x3ad40ce82271bc9) (w 0x24743ea4de58d0e 0x3ffe5e58db89ffb 0x1b0a800c57d0291 0x196c11b5003852e))) (q (q (w 0x11041f08a04a00b 0xa1c149873ca00f 0x1ffe06487fea013 0x1b02805c0c30fed) (w 0x2ba443a500da00a 0x17ac1da500f82ba 0x404e2b58582a023 0x1bb280ac0c30ff1)) (q (w 0x13bc7f550178bf2 0x13e48038e46a033 0x40647f584c50faa 0x406e108818aa00f) (w 0x358a80ec28b05e1 0x40643ef501f82a6 0x5742d187e2a043 0x36ac06c82651b32)))) (q (q (q (w 0x131472383e107ce 0x8843438feb09ee 0x409606c8daaa047 0x406680390192045) (w 0x137480c8c350fd1 0x1f4c80385151fd6 0x401e1708dcc986b 0x40660fe82070339)) (q (w 0x3e52811c22f1fd9 0x22727c5cf8b01c6 0x1afc379857d035a 0x8e411e865b003a) (w 0x30c07080dd1e26 0x1f5c7ec87d4a04f 0x40ae3f490298d56 0x9c03781eb1601))) (q (q (w 0x1c74083811b0356 0x8f400e86f90e1a 0x40ac14a81291cf6 0xf8424780e101ba) (w 0x145422084651c8e 0x3248108543098a 0x3fac27c84fb186a 0x198c2bc81488237)) (q (w 0x1c0c37986a90e3e 0xa34087829f0132 0x23d411c8465003a 0x375410a80c909f6) (w 0x13142208c350236 0x54c4e740999fd6 0x26604c87ea821f 0x379208dc56b1b71))))) (q (q (q (q (w 0xb6c18181fb0406 0x1aa6071888a8357 0x191e34382db0c8d 0x1b9a08dc72b0235) (w 0x1c361b983f307ea 0x2d9450d83f90a71 0x36e616f8eb4986b 0x1c0c2bc826f0cc5)) (q (w 0x19540ed896e84df 0x17942168e970d9a 0x406430b86509bab 0xf346f2c2ab12de) (w 0x1aac2f286cb0d9a 0x8e4625826e9d2f 0x273a137c4650476 0x13b43f44eb58296))) (q (q (w 0x26c609c89b0a043 0x1fa2179cbcd05e5 0x13ec3ea8db9119e 0x3fac26e888b01b2) (w 0x26435487d30132 0x3fae1a0848a919f 0x11041a18fad0169 0xa5c81340b589ce)) (q (w 0x40ae00e8fc8a04f 0x1194231823b04de 0x3abe1498eae84df 0x3643eb8b7d1225) (w 0x296e52d88cea05b 0x40b405a821304dd 0x1104231803901ba 0x222c52d80c90faa)))) (q (q (q (w 0x110424588cf0132 0x2d604c86a90132 0x1f8a52dc0c3119d 0x17e40ae81730b3e) (w 0x1a1c16f8cc704d2 0x18fa817c65f0426 0x1bfc39e81ed0bfe 0x1f84609831d1cea)) (q (w 0x179c2f6819f0fca 0x11941378217205e 0x36ec3f0426f8b8e 0xd1c18987e3205f) (w 0x3643f488b504de 0x122c81380390682 0x110423184dd08ca 0x296c3ea888b01ba))) (q (q (w 0x1aa404c88cf016a 0x142c7f240998132 0x183c103864c816b 0x26604c87ea84df) (w 0x233e6f48ae315f9 0xbd252dc2211b31 0x1eaa571c2c503da 0x3f966cc8de98cea)) (q (w 0x2dbc813c1c902d1 0xf6c1d64e4d9c9a 0x153c5bc8e7f19da 0x40c628e80f30182) (w 0x2644bc851d1116 0x18c1d050338882 0x40de2e38580a06b 0x40ce22090331405))))))) (q (q (q (q (q (q (w 0x3a81cc1731b51 0x228c3ea503b8136 0x4943f48bd5207b 0x40fc48f87e8a07f) (w 0x83c6d68ac2923f 0x15646d787d9207f 0x244467c8b610ab6 0x3a343ef87e10fc6)) (q (w 0x50404d8a5b1f6e 0x2f7c60e80d3021e 0xabc241845d0442 0x33e609287e9207a) (w 0x33e43ef81b10fd1 0x40cc52c80bd123e 0x1e0a48fc7d30fae 0x9c42ba86630b2e))) (q (q (w 0x1a7c36e8fbd1f1a 0xabc551891084e3 0x165e18a8eba8aeb 0x1824232840d1fc5) (w 0x1d943d7831b06aa 0x1cc439987490dee 0x166c0e681690e56 0x1b8c77186a507c6)) (q (w 0xe416388eb01ca 0x26444584410916 0x117c18e8f7a81cb 0x304381431b8882) (w 0xc6c4b947838166 0x23ae1898f948637 0x22dc1df831b0759 0x264291852108ca)))) (q (q (q (w 0x2f423288eb0882 0x3e4a18dc91f0882 0xeb47bd88eb8252 0x22dc2328597077e) (w 0xc6c06e80e1017a 0x148c290891f0882 0x180c36f431b8132 0x25bc0eb818292e7)) (q (w 0x118404980c69547 0x122c445803908ca 0x31e04c84411d5a 0x33b410f877f1c1d) (w 0x37418a83131f5a 0xe45f68347018e 0xc6c44584410916 0x1192063c099123e))) (q (q (w 0x25ba10fc441017a 0x3d4c7be4cf9924a 0x1bdc7ad87090532 0x23ac220848b0072) (w 0x31c05e88b7077e 0x26448f831b1116 0xc6c44580dd043e 0x31e48f831b01ca)) (q (w 0x1a2c6dd8a891685 0xc6e2208b1481cb 0x6b411b48eb818e 0x1b7c31982ee923f) (w 0xa5c35f8a491eae 0x2ebc1774b158d3e 0x6b400e90009c1f 0x3a3614b86bf047a))))) (q (q (q (q (w 0x28b275dc6030c7d 0x33b400b801d1f3a 0x117c0638f891f2a 0x148c29083bf075a) (w 0x283c771c8eb0132 0x1be47e24f53818e 0x119423080b70196 0x9c474682ce9eb7)) (q (w 0x1d243b487230e9a 0x393c22f84e51f8a 0xf8c7ad81d10d3e 0x1104245803911ba) (w 0x2dc06589b484e3 0x25642318cab1f7a 0x237401c81d104e2 0x1a7c444888b0916))) (q (q (w 0x3d4c06380990882 0x32ae6288dcc84e3 0x393e66685df1fbd 0xc541df84e71f3d) (w 0x222c220848b0626 0xbb411e4e8d9ea6 0x3e447e48105003a 0x117c2208fa501ba)) (q (w 0x224c5008039077e 0x122c06380991d1a 0x3a367a9888b0882 0xc5475684e719dd) (w 0x1efa756c441077e 0x1440348105024e 0x11744128819097a 0xd0418586910906)))) (q (q (q (w 0x12f27adc4410916 0x1f94092810500a2 0x3d6c3f488cf0fb2 0xc2c348848308ba) (w 0x1104245834101b2 0x1cd43a682ce897b 0x2ec40d386a7119f 0x304c32086dd0dc6)) (q (w 0x2b7c76383db07c6 0x3a3475684e7097a 0x222c06c848b0072 0x9c47a980990882) (w 0x26647583bf08be 0x9c6011815b0309 0x8ea25ec93f1fc9 0x2643ea48eb8292))) (q (q (w 0x18aa04cc0c7141e 0x6a40a4493f8846 0xe12609c239141f 0x8544494e8d8776) (w 0x26477186a89127 0x2660638441132a 0x1f8a4caca890b51 0x2a0c2d64ead9332)) (q (w 0x3b8e72b88649507 0x1bfa7a9c0990fcd 0x78c5444f5b81c2 0x3f946cc88a104be) (w 0x40c42454f7b82e6 0x27a27bec4411116 0x8fc5514ddb9bb6 0x3e26020818a9547)))))) (q (q (q (q (q (w 0x62a6edc2211bb5 0x13b42314f919d8a 0x3e761b9839e9f2b 0x406a4fec14f13f9) (w 0x14744454f9f80d2 0x3eb630985a89f4b 0x4dc5028c8d0aa1 0x18643284c8d81c6)) (q (w 0x25bc3648fc583fa 0x2a562fd8a949fc7 0x2e4a800c12901fd 0x279c4ea501b868e) (w 0x40ce37c8eb2a063 0x119281ec2c71235 0x15042ae50419392 0x411678b8834a087))) (q (q (w 0x411e028815d0311 0x2aa2824c5fb1be9 0x38c7d2504b81c6 0x41365d78eba9f4b) (w 0x95c502803b1ce9 0x4146493883ca09f 0x228a829c4bb0d35 0xac4eb50558252)) (q (w 0x9144ebc58f0b1a 0x1a5482bc6670cd6 0x244007505982a6 0x41760a08d00a0b7) (w 0x314282fc33f073d 0x23c21cacda7072a 0x23c612182490446 0x2812830cf4f0205)))) (q (q (q (w 0x14747be50638682 0x419e0948d16a0cb 0x41a668d90551015 0x41ae48886650d29) (w 0x167a836c51d1111 0x3b2a837c5ff02c2 0x17e45cb4ecb8b9e 0x41c60e686de972f)) (q (w 0x18fa839ce671d09 0xcea83ac64307be 0x109c7f1507782aa 0x186c34189689fc7) (w 0x185c0fe8ac2a0f3 0x17841938592a0f7 0x41fe2b78d46a0fb 0x34866908abb13ad))) (q (q (w 0x2fda840c1531df5 0x4fc1b98bf780d2 0x2bdc6d7850f0766 0x1b345898ab307aa) (w 0x12ec33282af0612 0x1a543eb820f20d6 0x162a841c9990d36 0x3e421cbc655072e)) (q (w 0x89c45083f52032 0x3e460b98d991fca 0x32c2707c2c91c1d 0x3aea842c29713b6) (w 0x154080508783da 0xdca845c0e12113 0x42361d083a507da 0xdb2847c5f90879))))) (q (q (q (q (w 0x1c940a450918c36 0x425600e8b62a127 0x163a521c2151485 0x14408250978cce) (w 0x6240ea817ca133 0x7a4320509b831a 0x13dc2728902a13b 0x42862bc8464a13f)) (q (w 0x954851c1c91741 0x1762853cebf214b 0x3e042a54beb97d6 0x42a621785669f03) (w 0x1f8a855c42d0ca9 0x367c67f50ad9bb2 0x3c1678287e0a15f 0x1f52858cf170fc1))) (q (q (w 0x249c3f550b381c6 0x31166228ebea16b 0x201285bc895050a 0xc1285cc80b160e) (w 0x3912182c2bf024a 0x58c4da4e45869e 0x423e1a0908ea177 0x36a41138a711141)) (q (w 0x8ec149814894e3 0x1bfc7ab50bd8472 0x43061f883b4a17f 0x3f9a861c5f10769) (w 0x19b46a34fe78582 0x7ec48c50c5999a 0x109c21783b49233 0x2d8c815823ca18f)))) (q (q (q (w 0x432600a823ca057 0x83c2f38fb50605 0x6ae35581aaa197 0x1f52866c0690319) (w 0x31c6b890cf8502 0x7cc74950d19ea6 0xa044cc880ea1a7 0x435e71d8dcca1ab)) (q (w 0x3d4c49390d10fd5 0x43460318ea29ea7 0x228a86cc6af11e5 0x30c35488b70a8e) (w 0x12e43ec50dba19e 0x3afa86ec69b0fbe 0xc164518285060a 0x137414289490d29))) (q (q (w 0x31c06188b7112a 0x22de14090b8818f 0x2b7a063c0c7219d 0x223a4a4c48d01b2) (w 0x34c63758adf9a62 0x1aac37483f916c9 0x433e04d8264a173 0x97a86fc2850479)) (q (w 0x3f3c3da50e183be 0x438e2f3888e9f9f 0x2012872c57b08c9 0x1f8a873c80b0972) (w 0x83c1cb50e98cfa 0x420c5b043978bbe 0x3e9433d5083855e 0x3e96340867d101e)))))))) (q (q (q (q (q (q (q (w 0x2f434d84b92089 0x19f42208fa510be 0x420c3e944b98d2a 0x120c22e854321b6) (w 0x437233ec6950ae6 0x15648414fa58b6e 0xabc8358b6111ee 0x12e433e8fa4a08b)) (q (w 0xabc38c44b9818e 0x1c6609288a28cfb 0x30c10a83050471 0x1a6c1cb8e26860b) (w 0x16ec86d90e6872f 0xc1440683971022 0x43a4340866708ba 0x31c34a84b90d36))) (q (q (w 0x1a6c82287f8818f 0xc1433e87d2860b 0x31c335848308ba 0x31e3eb86950972) (w 0x3a72182c6110ca5 0x31c3f3439787aa 0x37bc871864c818f 0x163a25ccaf30c1e)) (q (w 0xcea33ec32f02b2 0x7ec1814e9d8f42 0x3e046e187669f4b 0x1b3a6e1c44108c6) (w 0x3b1c1f186dd0d3a 0x370c26e84eb09be 0x14744bc888b0072 0x108c32a44df8882)))) (q (q (q (w 0x1ab46328327076a 0x89c6d44dc38b16 0x4116479818a9f03 0x2acc626866d1b85) (w 0x18746f64dc38bbe 0x21842df885ca107 0x437630e85a8a1b7 0x27f447989d10309)) (q (w 0x439e2b78da502a6 0x177c0aa8e9d0b15 0x2cac74ec56f1a8e 0x76c31350e98972) (w 0x43b66e187e0a1d7 0x26542d650ef8fb2 0x30747da8da8932b 0x420a878c22102e6))) (q (q (w 0x43ce57e82b1111e 0x29a287acc1d1f69 0x10cc7d450f78cae 0x2aac5b989249f53) (w 0x3f2610c8fc8a1f3 0x20144088dc31019 0x20c46e1885ca1f7 0x432c87d50fd90c2)) (q (w 0x1f9404c84df0b6a 0x222c26e80e30da6 0x3df43e9844108c6 0x432c67f87de89bf) (w 0x3df6354820f0faa 0x62c011804100d5 0x2cc441881ff1f22 0x1aa47be883513ca))))) (q (q (q (q (w 0x83c04c84830ae6 0x20d474e883293cb 0x279622e89e521da 0x140c7bec4270769) (w 0x20cc2ef89010caa 0x16d487e90ed1c32 0x1f9404c820f13ca 0x42cc44544df89be)) (q (w 0x83c18190f51117 0x3e9226fc7e509be 0x3fec3fd80e505b2 0x3fa4f2c0c3202a) (w 0x3e4c66e5015824a 0x13e42314f9391ca 0x38406e84411f26 0x2aac0928f9381fe))) (q (q (w 0x1b544f2888b21db 0x2642df85b90c5a 0x439c59450fd8d52 0x43c443350ff910e) (w 0x18b487e90ff021e 0x1aa404c85bf0b72 0x12e440044df89be 0x12e440750fd8ff6)) (q (w 0x2df41815101902e 0x20f2881c20f0d52 0x2042882c86f1b86 0x440c43e81ab0d52) (w 0x283c44a51038906 0x42e41cb4a0f93a6 0x2b7c46388e90dd6 0x221c59486ab0d06)))) (q (q (q (w 0x2dcc7bd4397902e 0x6ac555887713ca 0x18b424186a9072e 0x26488185bf0b72) (w 0x2c9c873887693cb 0x1aa487f81ab1ef7 0x16e4316848313ca 0x137e26f80992206)) (q (w 0x26447a857b11c9 0x1f7a4f2cfed0fa6 0x2a9436986550ab6 0x279410787d52196) (w 0x23da4f2c4df0a3a 0xc0a38cc0bd0e32 0x1c6410787d521ea 0x1c663f290ef13ca))) (q (q (w 0x3fb47c590ed0fa9 0x279638c80990b7e 0x1f82552c0bd1f15 0x279455290ff021e) (w 0x26438c862d0b7e 0x27960618f8a8e33 0x6ac5944aa58fa6 0x33fc77150e790fa)) (q (w 0x44040d590cb107a 0x16fc55290e7041e 0x26424185730b6a 0x3b8e063871909be) (w 0x21dc18181fb01c9 0xfa41cb81ab164e 0x6ac882887ca1cf 0x39443750eda1f6)))))) (q (q (q (q (q (w 0x439c0d582d910ee 0x43b431685b9072e 0x2642418ee3154a 0x244216cc0c70e32) (w 0x184c26e819d0d5e 0x10cc5618463128e 0x21dc5278865017a 0x11041078c67107a)) (q (w 0x245426e8a4a949f 0x293c43e8915919a 0x2642da85bf0882 0x293e63391049497) (w 0x245443e85b91ef5 0x2642208a4b149e 0x31c26f871905b2 0x137e3098ac285b3))) (q (q (w 0x1f4c472857b0479 0x137c40747198132 0x9c226fcb311016 0x2f438c427182d6) (w 0x2456138880c8e33 0x23941858e231c9d 0x293e05e8a4b8882 0x388e4028fa91015)) (q (w 0x293e3548a4f1229 0x2140358fa90fbd 0x24940c580230082 0x19547da816b199e) (w 0x3e2c48a85df1c46 0x21605e8a4f0a3a 0x23941858f0d1ac5 0x43e2527c099110e)))) (q (q (q (w 0x3c340c24e239f6a 0x1f4c5278ee382d6 0x23cc0428f8b122a 0xac41428afd0e32) (w 0x21615780bd0552 0x16d42b990fd1649 0x22548808b288e33 0x16d447982710e32)) (q (w 0x1ff238cc0990ae6 0x1fec3fb85b920f6 0x1fc440090f31406 0x2bf404c8441112a) (w 0x1fde14282af017a 0x3ea4527ca0310c9 0x177c3268617107a 0x43cc4434b25817a))) (q (q (w 0x8a45694f0d902e 0x10411e800f1002 0x62c49280230282 0x3c347da816b030a) (w 0x1fdc4798915164a 0x2642208afd0e32 0x2f415482b1050a 0x31c16c8085055e)) (q (w 0x2642df87e4810b 0x21a42dc886685b3 0x19343098afc8e33 0x83c48ace9d0fef) (w 0x2d043fe87fb1182 0x177c48a48c18d6e 0x2456107880d101e 0x3647c88a4b10cd))))) (q (q (q (q (w 0x2454555812501fe 0x388a525c48308ba 0x20442b780e513fa 0x1b545258dc91cb2) (w 0x2642e285c30b7a 0x230406189e506ea 0x2642e285c30b7a 0x2141ba845d018e)) (q (w 0x292e6268c6493cb 0x2032592c1531a41 0x23dc87881251a2e 0x1174592886910ce) (w 0x170c2e282af06ea 0x279406380990b7a 0x6ac43b49e5810a 0x21f25a0d0e9122a))) (q (q (w 0x2a945a083970356 0x27942e185bd0906 0x26404283750b8a 0x2042552c45d018e) (w 0x23cc44a8ee3122a 0x2a9414282a915fa 0x170c2de88c10186 0x26404283750b8a)) (q (w 0x21a2460c45d018e 0xabc592886f18ce 0x2642e285c31182 0x2141ba89e5018e) (w 0x9ba042c7d708ba 0x274486e40c78bce 0xc12137c683033a 0x179c0ce43058846)))) (q (q (q (w 0xd6e308835a9183 0x24560ef81d50c99 0x6724f2c15d211d 0x2a9633686af1852) (w 0x40aa592c6271435 0x101438b4b4181ba 0x319647d8236989b 0x1ed2633c3bd0e2d)) (q (w 0x42e45924d17879e 0x348626e8dcc964b 0x1b2a711c2770569 0x7b48044d179a2e) (w 0x3b8e30e8a8e9d3b 0x39ba780c5fd1e01 0x14d47254e6f895a 0x2c861108b209c97))) (q (q (w 0x3ba25f8c68917e1 0x17047244ee9894e 0x30a63458c289c93 0x2b822edc1a70bb5) (w 0x1a1c75c4ae18b72 0x31b63448c6c9d73 0x34ba786c2211ff1 0x5844c04d2f9f52)) (q (w 0x30363388c0c9303 0x39327bdc24b2059 0xb2c60a4e4d800a 0x38c62db8e309f23) (w 0x3dea75bc2a31d6d 0x16fc7f44f7b8daa 0x3fe627785509fd3 0x389e34a86671c4d))))))) (q (q (q (q (q (q (w 0x119a815c3ed0b4d 0x319c320502d822a 0x3a46748814698cf 0x1b3c36986af1181) (w 0x41ee30c86529183 0x346c042508f8846 0x22de2a188b69a37 0x397286ecd710fa5)) (q (w 0x120c432813709de 0x397604288b7124e 0x22dc72e8d1b0fbd 0x39761ae839e916f) (w 0x22de45b90670109 0x4cc833c05b0209 0x3d4c2db90d4a1cf 0x389c40850e9810a))) (q (q (w 0xa0486a880d0b76 0x21422e8f5321d2 0x42d404290dd06ea 0x19ec34a4f53916e) (w 0xdd482c8f048cf7 0x1f9c45b8f5308ba 0x19943388268916f 0x3d4e33686d09e0b)) (q (w 0x13741858fdf0da1 0x41660d7863e9fbf 0x183275ac96f1d69 0x1441cf460d938a) (w 0x134437649c58206 0x3754326850f03ae 0x25bc30b8ccd0bbe 0x413a6eac6ab1566)))) (q (q (q (w 0x2dbc22080c101c6 0x413e2f5879496df 0x62a45bc0bd116d 0xaac4b7901902d6) (w 0x25bc47850dd923a 0x43b606c8a5aa1d3 0x11044728fdf08c5 0x276e17689da9fbf)) (q (w 0x37921adc35b0769 0x1aac6ea8ab30866 0x276411e4dd58bbe 0x2766064829511ca) (w 0x379628a8feb1b61 0x3fae333867504c5 0x78c1a090250ea9 0x1a2c0bb8a8f0b5a))) (q (q (w 0x148c5b747558ade 0x37bc06382de96df 0x40644d1826e818f 0x183c6f28d229347) (w 0x379622087eb0d56 0xde400d83d91ce9 0x118c23085390126 0x31446e684dd09a2)) (q (w 0x123424583410072 0x1fac6f78d230a2a 0x120c6f286670cda 0x22dc2ca80990882) (w 0xde61a08daa8127 0x122c1a08c5121ad 0x348c3418c190a2a 0x24c3f586ab1bde))))) (q (q (q (q (w 0x16d443b40938882 0x16d43fd4de590de 0x16d43f150258ff2 0x22dc04987e10132) (w 0x23be477885e8127 0x36ac2458ced0ee9 0xc2c1df831d1efe 0x117406188e508c6)) (q (w 0x1b8a3bac6910882 0x19d42fc8269057e 0xd0406c85ad087a 0x14743458979091a) (w 0x2643ba8b2c9eff 0x22dc04280930fa6 0xc6c3e940938fc2 0x177c2b7858b0616))) (q (q (w 0xe0c5a0431b8126 0x41407f82850062 0x30c09b88e51fbe 0x2142b980990882) (w 0x3fb47c94383916e 0x7a44d986548eeb 0x5047e348e585ee 0x1194142830b047a)) (q (w 0x26ce2ef84411fbe 0x24c2ef83830fbd 0x30641da43838fa6 0x26ca5a0c5030a16) (w 0x1dd24d9c0930192 0x3ea410887bb025a 0x26cc3fd85bd0fe2 0x24c2b9831b0706)))) (q (q (q (w 0x24e45b80850132 0x1f4409c80bd01fd 0x3644328b2b1f3e 0x4b652d8173018e) (w 0x331c1fc84d70769 0x38d460d8c371d2e 0x4b418dc5711bca 0x1104527412d8442)) (q (w 0x13741a08caa8707 0x37bc22084630916 0x1aac69185150d06 0x3d3c73a43838706) (w 0x38c50281030a36 0x2cc06081370d52 0x205c2e184d78882 0x24c096886f10ca))) (q (q (w 0x165445b8099010a 0x145444543838706 0x4b41c186ab1a46 0x22dc04c80850126) (w 0xee42da8cdc8707 0x40c2a8803509ae 0x4dc0718a05191a 0x118400d80990166)) (q (w 0x3a1c277844108c6 0x264096838311de 0x4b604988b7010a 0xe0e0b984411efd) (w 0x1f1c26bc13301fd 0x21742e188311f3e 0x21409680990706 0x296c06c8173116e)))))) (q (q (q (q (q (w 0xde462843838126 0x3641c180ad21d2 0xde60498a5b0d16 0xde404290690259) (w 0xb1c5b786a88707 0x419442e880b0b86 0x2642ca83790706 0xde645b8085025a)) (q (w 0x22dc04c8d1b11dd 0x87a096c379025a 0x4b40a98fc70616 0x135c3e8412d8126) (w 0x5cc59580d91f3e 0x21404c80c714b6 0xc6a10fc093116e 0x2f410f431b8442))) (q (q (w 0x22dc04c80930636 0x2d246908462843f 0x11046d5834118a2 0xafc52d80d90d16) (w 0x24c0b982211b52 0x2b462890e88637 0x3646d5831b0682 0x87c0498a5b0d16)) (q (w 0x25bc5c2819c843f 0x10e40f080728637 0x4cc06c8b0304be 0x1440828101024a) (w 0x5ac0fe8e190316 0x118c26e8e370636 0x264220821f017a 0x22dc0428093025a)))) (q (q (q (w 0x170c2da883480e7 0x20cc2de886683c3 0x418c26f421f83c2 0x66c0fe86131d4e) (w 0x150c04c831b0b2a 0x118c26e8e3700e6 0x4b404988b70882 0x3e2c7434379817a)) (q (w 0x22dc04c837900e6 0x3b147534073817a 0xde60cd86131b4e 0x19b45598fe30769) (w 0x43146a385030a16 0x24c096807302a6 0x24e59a871880e7 0x22dc03982d90fc1))) (q (q (w 0xb6633686ce825b 0xe0e0b982df14e1 0x1f9226bc1e301c9 0x16e43f144df80e6) (w 0x1fea26fc4df0d53 0x39238cc7fd0b72 0x15bc4fe87550706 0x26426f812d00e6)) (q (w 0xa1c75440e5916e 0x15bc4ec41918322 0x137e3e98085025a 0x221a3aac5b90fc9) (w 0x26426f87191126 0x22dc04280e500e6 0x2147a5901e810b 0x378c13040e5825a))))) (q (q (q (q (w 0x425c364831b02d6 0xacc11081530b26 0x4b422089ff021e 0x2f40724085810a) (w 0x2147c5888681cb 0x22dc039809901ca 0x16e441a4073817a 0x86411d4085906e)) (q (w 0x4b606e80fe81cb 0x9a26fc0e101fd 0x1c667d1823d028a 0x1da46eb84c70915) (w 0xb6c85c47758eca 0x22de87988c69117 0x12024d9c6130ca5 0xcdc51489d98052))) (q (q (w 0x27fe28e8c0c866f 0x1ece35587b31169 0xbc411c82bf1471 0x293e709854e9473) (w 0x3ed40bb821304d1 0xa141588afd0472 0x3a7417a4a718d16 0x2cd67ab8b0385e2)) (q (w 0x2d260d681a10c85 0x61401181b902b5 0xb4e0ca82d296df 0x336a5c2c1d70339) (w 0x612606c1730d16 0xbf47da86cd0372 0x5cc6cc825f0ce2 0x432c32a4c1b9556)))) (q (q (q (w 0x1cc3ed4c8d841e 0x400477982f09957 0xa5411c82130252 0x4140f48c9899b7) (w 0x7cc7ab4d1b85ee 0x1a2c0b98cda9a43 0x15bc0aa8a289b57 0x36ae6d587d29baf)) (q (w 0x17e421e88a11415 0x196444886dd057e 0x282e345851d1efe 0x3b026f1cec10fc1) (w 0x6dc0ce44d789ae 0x36ae6d587d69ceb 0x1c62743d0090e31 0x3a761648e9785da))) (q (q (w 0xbb407f80dd1eb5 0x1cf2753c2391896 0xbda779c2890532 0xf22690c2f11a42) (w 0xf262e5830f081a 0x3d2e146829f0e79 0x5146258317122d 0x111c724876c922f)) (q (w 0xcf27adc48d163a 0x16c3dc4f7f8796 0x4947c5c1050fb2 0x3ea60ff8aab1f27) (w 0x3fc06c8a711835 0x36ac3e98aab024a 0x306e00b858294e3 0x2cd4690818f2011)))))))))) (q (q (q (q (q (q (q (w 0x29c653887d4966b 0x36ae16f822704d1 0x36a27efc2170471 0x17e415f85b10cea) (w 0x124446f88910682 0x122a7f1c68b091a 0x1b8c44885f9153e 0x17e476a8ee6953f)) (q (w 0x38c7ae80e31ce6 0x3d762248e849dab 0x3d3c0d4826b1ea1 0x95471989dd0392) (w 0x38c10a88f51d7e 0x27964f288dea0c7 0x342832c9ab1b42 0x142467d848108a6))) (q (q (w 0x1f4a834c32b0966 0x29c62ca8a7120c6 0x368424682cd1eb9 0xbda7aec0e31b96) (w 0x432e149823d0342 0x419628e80e320c9 0x124286bca990769 0x171431e50ef8076)) (q (w 0x43ee022818aa1f3 0x16b42d483f50769 0x1ab423f89d10662 0x15bc332866f0d5e) (w 0x35762598d5ca1fb 0xed2538c0bb14e1 0x5cc50550ff8662 0x440609b82f09417)))) (q (q (q (w 0x1232881c3bd0c7d 0x1d5c1915105887e 0x44261dc8386a20f 0x1f4a645c0e11915) (w 0xb1c76a4a7194e2 0x36848778f5ca217 0x2ae40074f5d81c6 0x39241a1876ca1df)) (q (w 0x12342488b1d088e 0xaf60e882bc963b 0x14e61d783b10a71 0x1484886c4470919) (w 0x153c5bb8bdca21f 0x89c50e4bdd9cfe 0x3c1413486cf0d96 0x3c161e590c0943b))) (q (q (w 0x222a888ce0d0769 0x3624696488b8d0e 0x312a6c4c5df0656 0x14143da40c5818a) (w 0x3f5416d8539186a 0x11e229cc6ab0d0e 0x344a889c50508a2 0x231a88ac24b2166)) (q (w 0x438c18151178a0a 0x445a871c20f11d2 0x1f543438c351c16 0x1b542a1848316fa) (w 0x19a433b8260a22f 0x446e2118c8ca233 0x1f4a88bd115222d 0x438e871911d855e))))) (q (q (q (q (w 0xb6418d86651f75 0xb6615789111c6e 0x1da7ddc14b0481 0x664173511f808a) (w 0x223c70542e7832e 0x6cc3284e0b8562 0x8b2890c3ef0bce 0x448e33c847f013e)) (q (w 0x2aca892c66112f1 0x1a0474151278cda 0x44a602d87bc9d07 0x177c46184710b15) (w 0x393c35690fe88e3 0xf4c24048c3999a 0x393e35588b50f6a 0x11e2845d08b004d))) (q (q (w 0xfe4328512b8cde 0x331c8908968a25b 0x2862890c6150d0e 0x384457d912f824a) (w 0x2f9a898c5090966 0x244433782af168a 0x230657e88c0968b 0x27f480c8d7f0339)) (q (w 0x2f9e2ef866d0d5e 0x1b3c45ec2851179 0x44ce16e8d269aff 0x19e4347816f0879) (w 0x242b4822d06da 0xc2c19e857f0016 0xa1411c80ad08fe 0x114436586cf0b8e)))) (q (q (q (w 0x66c28483b10d5a 0x179421786508ad3 0x83c5618569076a 0x1ab45b786ca8ad3) (w 0x38641da468f8a12 0x15a40ef868f226b 0x23041078483042a 0x15a612586d50a12)) (q (w 0x1f8289bc1271a95 0x422a2b4c7d30ad2 0x245e11e8143122e 0x422e0cb820f04e1) (w 0x230484585690fa9 0x321c73545698a12 0x114413c8d669cd7 0x231c3d983b5056a))) (q (q (w 0x1bfa15ac509190e 0x44e605880bf1e9e 0x395215ac2b50fd5 0x359c084800b019a) (w 0x66c64383b508a2 0x359e2848e370636 0x15ac72ace8504a9 0x11fc185857f0cbe)) (q (w 0x2b405c80af1e9e 0x44ee07180ff0206 0x8fc64ccc990209 0x5ac19e847f015a) (w 0x171c89d88171642 0x1ab422886cb0d9e 0x7f40e085090762 0x4a489a886f1656)))))) (q (q (q (q (q (w 0xc6c0fe8d671056 0x1faa19ec5091c6e 0x7f419e8ac30c2e 0xcf62848e370636) (w 0x1ecc2998e230dd9 0x359e28488c70c2a 0xb1416091390e79 0x3afc75780ff0206)) (q (w 0x1faa89ac21501c6 0x447c1b84d679ace 0x7f483d511f87fa 0x359c71b84270636) (w 0x1e488f4d678a12 0x230a83dc3b3075e 0xabc8404be797ce 0x18863109132a103))) (q (q (w 0x187c0bc83690b61 0x16c66bc87fc86d3 0x38ac66c844712d5 0x44bc727461f956e) (w 0x187c3f884b31532 0x2f3c553857f003a 0x1fe445b87fb0ad6 0x171c07185b11af2)) (q (w 0xedc46688c7050a 0x365c35585090f6a 0x1d7448b831e8b63 0x8640a2857f1ee6) (w 0x8f43f0865f0cc2 0x187e03980bb0472 0x2bf446687b304e1 0x142446382a911e6)))) (q (q (q (w 0x1fe430f880e8ff3 0x171c45b8afd0382 0xedc46382851b2e 0x16c435585090f6a) (w 0x23342d887f90fda 0x22dc04945b18a12 0x29822d8c5090b62 0x1fec58c86ed0bf2)) (q (w 0x38c6bc88b7111e 0x3b3230fc8cd0f66 0x203c37682390bf2 0x201445b888f0176) (w 0x1b54174861f1fba 0x187e7ea88cd0f66 0x22dc042cdc90109 0x11442968cfb0c3e))) (q (q (w 0x231c14285b12022 0x15d230fc5091b2e 0x1fe640081b1225e 0x3345b08af9001d) (w 0x43d460e8b2115ae 0x3f2c15789110442 0x245e35b8801102e 0x24440a986710481)) (q (w 0x188457e4b19855e 0x21c2727c509118e 0x12cc55a85151fc2 0x10fc3db8a05091a) (w 0x4a407f913b015a 0x1424241882510d2 0x7040718d970b8e 0xafc80b4ab592de))))) (q (q (q (q (w 0x3b360718ee714c2 0x12cc7e5c4210ab9 0x405e04d80d09fc3 0xabc7dd85f319f9) (w 0x447e28487b50ce2 0x44ce259842b0ab9 0x217a89cc16b15f9 0x35a46ca513d868e)) (q (w 0x35a628490ff2022 0xc6a6cac53320f1 0x145424850799c6e 0x1cf2766c0e31d9a) (w 0x3abc749513f8596 0x15428a1c6612283 0x451e205914589e6 0xeb45da80570e05))) (q (q (w 0x2ec082812d09be 0x14742a78e7f16ee 0x176c1198bce825b 0x7c2119c2f70e32) (w 0x384c5da89030532 0x2fb42a78e7f16ee 0x4ac45144df8a3a 0x18d473887688bb7)) (q (w 0xb3a38cc2f71a42 0x384e48d8a6904ea 0x252653486591291 0x452653486591109) (w 0xed2895d12b0d9d 0x1cbc3a7436986d2 0x7240718e1302ca 0x387c48d88df069e)))) (q (q (q (w 0x3f9a8a5c5fb1726 0x453617b82f103e6 0x4c417b8f711de9 0x3bcc15e86d09ee3) (w 0x4c417b8ef5050a 0x1da420788f8857b 0x4c417b82bd050a 0x84c06c8912857b)) (q (w 0x453e207914491f3 0x45462fe834d1189 0x384a8a9c51d149d 0x384e7b0891b0392) (w 0x455636e81d10c11 0x3b1a8abc6591122 0x3b1e245848d0072 0xd1c32e8fff0921))) (q (q (w 0x138c2a65159910a 0x12244e2515b8a2e 0x2be456b49c58682 0xc1a57cc2210cca) (w 0x44c4ee515d824a 0x138c5b4515f822a 0x39c28b0c54f0a9a 0x282c3f151638bf6)) (q (w 0x1cb4794876ca2cb 0x22148ac8659088e 0x45345718ef2a2cf 0x3b6c46151698ed2) (w 0x356c32683ff07e2 0x201276dc5df041e 0x734652516b92ee 0x2bae7188aeb0e92))))))) (q (q (q (q (w 0x2392652cef32299 0x232455984dd050a 0xc8a472c5df0d56 0x45b61c48385002e) (w 0xbc28b7d14f22d1 0xd1c7665171852a 0x1f9488b87d69d9b 0x2fc0588702a2e7)) (q (w 0x153c1be8490a2eb 0x2f8a8bbd1471d66 0x39fc24883db09c6 0x4512271c54f0a9a) (w 0x1742718eb30822 0x1be437b870922ee 0x3d3c208c013015e 0x4ac07180ff0206))) (q (q (w 0x1c260688dfc89c7 0x83c460894704e1 0xcac1cf42719db6 0x451616f8da89db7) (w 0x45de32e84850b39 0x3a3a8bcd0b31a21 0x3fc0818449017e 0x2494592517b891a)) (q (w 0x1b5406c87d716fa 0xd3c8bd517d8d0e 0x45e48be917b8922 0x45cc3168cd50832) (w 0x45ce53884e30a9e 0x29bc11487090fe1 0x2494568845119aa 0x30d43fe8e810a72)))) (w 0x222c3238a1b164a 0x1fbc7ee868705b6 0x120c36a91730fda 0x14e653884e30a86))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(15,96768164470917),(17,11812520069),(19,18135842856281024290144260),(57,16979255381),(59,539804728798110070748749037703),(66,1080990367828877417),(68,140203706269907),(70,53332622876737),(73,1080990369707925609),(76,66527433515093),(78,108312298430598),(84,100067639189659),(90,77078356129421226556498138),(98,55528894382085),(99,1148557009375518903),(105,9335007370533190148242),(106,14228553877),(107,139653010940118),(114,29139474219027),(135,125906699346101),(141,118478567708927282362368006),(145,4612122900578739322892),(150,314470623480496005794289328160),(200,30225543832836830037950470),(202,220455974060076),(213,9408979005958293782711),(216,1139534413736353952),(229,30239925592079),(231,8117540287063462060180),(240,1035937873579024485),(248,35738154803217),(255,1139534413736370321),(260,869298094457749649),(271,1035953272043544681),(281,92798869805978623660165851463767483666292798952570886),(294,4501446951832817950759),(303,104465886920854),(307,968378385771700374),(310,33539064520742),(311,1148544913740611756),(312,42041723972170444793331699536743899168),(320,2039991),(346,626470505961028413659245084798),(347,138551351550132),(349,138551150149807),(350,42041906513826650675519985302687457328),(361,4648863265240792809516),(364,626470506182420863343171903654),(367,140200551833772),(369,77078356160941473930887350),(370,76775866208404963610247316),(371,139650796011693),(377,257522661737749244834262409248),(380,1148557006153900192),(386,1085494517682479280),(396,68726255427661),(397,1139531664151920812),(411,8449626720235536687237),(414,344405802942309272648766425520332877013079),(429,74357830277398995616235721),(436,74357461319995124302078087),(444,72846303991427044967047340),(449,140203236188332),(455,66498779337646440900370566),(458,9076883578783452962991),(459,5132043899280337191692588160983094),(470,224306412503116),(484,4169419074803425943564),(491,1080994217999040653),(498,38387453479846891496267846),(500,132504104714428),(501,572019280922140745),(520,29319661003250867061727238),(527,33853465129440271045066768),(536,123709689569425),(541,1080987069898621072),(542,130857387475110),(550,14351972260597132320786),(568,76473745654667422102921429),(590,999917878962077846),(593,1013428127551529110),(599,16711950551),(604,1148557009375518913),(606,1040442027123327108),(612,68726725247027),(617,9076816019291618558130),(619,9372026980363983642807),(623,314470623480496002495284625440),(625,6510272567),(660,4649007398023202455628),(668,42374274342690779519346944151808114720),(669,972894630923640979),(671,563007134804648013),(687,68010268698601747599925408),(692,2821381867769727717907647860427892477957832791),(694,213861857525859),(698,1139531664957284500),(699,4501496501875354517541),(712,76473450452714097404715028),(715,27203967239142594794635270),(725,1148544911525994671),(727,68725181653069),(728,5172640919135016266128037172420695),(749,53332152868884),(759,1031448573240516772),(774,38085258954455229361668140),(783,5172640919134905531616551095967831),(784,1148541613930717359),(803,1148557009375207607),(829,16711139430),(830,1031448572972146821),(839,626466576952141691559676870822),(841,16711868629),(843,136905708282069),(844,16711868617),(852,126451958292585),(858,9076816018191502762162),(860,237713202851774116047855476780),(886,140203706269886),(887,9298185943824139460677),(889,213856219611140),(890,11812274213),(891,216055242866692),(892,218254266122244),(893,563009333223923732),(894,213858904293420),(895,222652312633348),(896,3318039),(897,224851335888900),(898,81919790981188),(901,3350793),(902,77078245480481431196590214),(903,3318029),(904,3186959),(905,3186967),(906,3252503),(907,37480722248671019093557292),(908,2576145820409765940264110351941664),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,213861052039244),(926,222105241501740),(927,224854020571180),(931,167681563672652),(932,216060075294796),(933,220458121805900),(937,3350847),(938,131949516365927),(940,3252549),(941,3318085),(943,3187015),(945,3252551),(946,3318087),(948,222657145061452),(949,14942268070955837972498),(950,217709342736460),(951,14647120165776485146642),(952,14757823148216879308818),(953,15052948535398095282194),(954,67294236325151776657194310137004228614),(956,2990417),(958,218259904036963),(959,224307217989731),(960,216060880781411),(961,224855832305670),(962,3187055),(966,3318111),(967,9335137989218249908424),(969,54429382639636),(970,140202833862860),(971,9335065928324669931654),(972,1148538315999994054),(973,8892362091552025682056),(976,139101979844796),(978,1040455772025577638),(981,127008761233591),(984,1085498367449768141),(985,140204712886445),(986,9335178533160573698252),(987,76473413554725100480798868),(1019,76473450484245341910048944),(1020,628950012817089536142703230998),(1023,1135006070466060309),(1090,463922444504809545),(1091,8855473083358559150134),(1092,69827377741886),(1093,1148557007093506231),(1094,563009333223923780),(1095,140200686117036),(1096,69825297276990),(1097,46733606707253),(1098,46733271162933),(1099,9408812373322977894598),(1100,3837386676579804168214),(1101,46732801212438),(1102,1747451633954234372),(1103,3689546993467687747588),(1104,130857387319462),(1105,47832447057940),(1106,572024230469492798),(1107,72544293892951421138469045),(1108,1148555906575147156),(1109,12483518613),(1110,67624126308374),(1111,51682885394454),(1112,999917878961578119),(1113,34088551882774),(1114,140204713017564),(1115,1148557008704340161),(1116,9408839395470833500310),(1117,7969952822025367494789),(1118,12684009522),(1119,5570568245),(1120,1139543211641413806),(1121,9335137994716076482766),(1122,495453140528439366),(1123,140204712886460),(1124,1148557009375502556),(1125,192970331111500),(1126,1148557007965921461),(1127,2361467000100808409132),(1128,54432134520902),(1129,118759470596150),(1130,3837377677628765970468),(1131,1040457422434017463),(1132,9076838540038265970854),(1133,8523368657784919367830),(1134,69827377872990),(1135,572017632124526614),(1136,968384434159108228),(1137,8117540287063797637321),(1138,77078356138427317708398624),(1139,69827377872958),(1140,140204713017532),(1141,88255274419400942658158596),(1142,572025878461554743),(1143,8486529217774857560160),(1144,103366241140884),(1145,12953534641),(1146,30240126828564),(1147,132504104698016),(1148,1148522370865455127),(1149,96113661366432238636785710),(1150,136905774579798),(1151,16711876791),(1152,1139543212245614780),(1153,3320765255823988736044),(1154,1148550412171165868),(1155,508963937397030929),(1156,972887478728573000),(1157,118209782366343),(1158,117110606307475),(1159,117110136283270),(1160,1139548159443738805),(1161,1148522370866495638),(1162,132506990272679),(1163,42208120910080938583540463897175048244),(1164,1139531664957341873),(1165,572019281996005438),(1166,103366375415956),(1167,490925348289396781),(1168,1139543211641512124),(1169,100617327526020),(1170,104465886994582),(1171,2089209),(1172,132504104501384),(1173,139102986403949),(1174,69825498669118),(1175,116010759012502),(1176,1139534415481462938),(1177,9335065933273479381197),(1178,46733808001044),(1179,140204444491977),(1180,1148557008301629628),(1181,127007083331719),(1182,1144045712428294318),(1183,76775681952659249403863214),(1184,132502762324104),(1185,1148550409084133536),(1186,132506990543021),(1187,139104395853997),(1188,55313042229327946379411543),(1189,968374537145335958),(1190,572010484829126688),(1191,132504104517768),(1192,69827377766453),(1193,972891882211803145),(1194,972888033584619529),(1195,121508719468666),(1196,69827377725500),(1197,571992890495352870),(1198,1031448573777617060),(1199,136905708183753),(1200,45633759518740),(1201,33854018585810625662386222),(1202,572008834085085206),(1203,572008834085085222),(1204,1148557009711120606),(1205,3320765255821304053764),(1206,9298240002969432588484),(1207,139100905971886),(1208,32989040255012),(1209,572024230469156911),(1210,37783101313563761207377956),(1211,125906363785364),(1212,572010484829143110),(1213,96768030285957),(1214,571992890495336480),(1215,76473634906638536584560787),(1216,468430989786751023),(1217,34088551882790),(1218,486445941139333188),(1219,37783101295547713162223684),(1220,9224412492627606724791),(1221,100617327853740),(1222,69827377856604),(1223,571992890495377446),(1224,54431530385428),(1225,9335160511064878760114),(1226,76775866424604137023193254),(1227,53332018733109),(1228,2040039),(1229,8412616123095850721344),(1230,572010485164728385),(1231,8855464076159572877366),(1232,508960090381426720),(1233,631422266597866356465443856570),(1234,132507124760749),(1235,9408974517204422500559),(1236,140204578291884),(1237,572010484829044791),(1238,563017031214440493),(1239,38388007008284184792236081),(1240,508960090515578897),(1241,1085494517749383343),(1242,2140029502323630850052),(1243,563009333559468052),(1244,62128917282833),(1245,106115489980583),(1246,414377898519330836),(1247,9298244511516996272300),(1248,103912238432348),(1249,9076816018191838306482),(1250,62871559093836107930460192),(1251,10133700628),(1252,8412616117598292582454),(1253,563017029805252677),(1254,1148518522240204950),(1255,103366375415972),(1256,127006076666023),(1257,46732935602212),(1258,563017031214735452),(1259,8449626715836416032917),(1260,8117540287062857785477),(1261,4538191810746502094868),(1262,32989040254996),(1263,562985691240636436),(1264,108308070047764),(1265,454914145604149268),(1266,69820151979125755559075862),(1267,554002134774620228),(1268,106115557138606),(1269,9371594577066536345673),(1270,68725651431484),(1271,563000536661000252),(1272,12885696545),(1273,508960090381426753),(1274,4169419070955336572998),(1275,99517749108884),(1276,46732801359908),(1277,11006255113),(1278,139103590695085),(1279,9261089766205899415639),(1280,69825297104947),(1281,53332018872340),(1282,47834259308599),(1283,53332622876704),(1284,6510329948),(1285,1040432127760146519),(1286,572025879736918108),(1287,10773348945742050795524),(1288,563003285574426677),(1289,6174711890),(1290,122602056810528),(1291,9224227824150620070042),(1292,9999482902),(1294,5132058762721205508667360616431766),(1295,40134322061317),(1296,30240126844950),(1297,139103053717710),(1298,117112149426308),(1299,391851654179504150),(1300,1031448573777313925),(1301,47833453879334),(1302,29139205685253),(1303,68725651243059),(1304,563000534983155732),(1305,68723168157716),(1306,8389042226),(1307,8389058613),(1308,609121813218970453612662358036),(1309,9224480046622218576019),(1310,572010485164728352),(1311,1040437078246555702),(1312,53332153114677),(1313,68725181440053),(1314,33854018585804027250196524),(1315,9076811516241478590614),(1316,563017031214342189),(1317,9335137994714264338609),(1318,508960090515800137),(1319,4685909895568966672416),(1320,9298023809293577765012),(1321,562985691106377760),(1322,972895731307806868),(1323,8389140528),(1324,8389320789),(1325,127005875413142),(1326,132507124736176),(1327,495453140528291910),(1328,4058752127208035762198),(1329,869299193835159697),(1330,116558367203460),(1331,1148524020469334161),(1332,572024230469492830),(1333,8389304402),(1334,139650863194285),(1336,139103724535895),(1337,74357239914028594649227462),(1338,9076811514592278274246),(1339,9076770979995400183955),(1340,972895730301067411),(1341,968374535333134468),(1342,9408965501208202059959),(1343,74357239909522245437104278),(1344,495453140528439334),(1345,74357461319975881103687815),(1346,6678387956154433765413),(1347,623989790068521253647528100044),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,453124442385452955703035224137),(1351,1071983720276615343),(1352,572019281996062758),(1353,1148550409084117152),(1354,4686026999605779816518),(1355,8302025743848334500000),(1356,9335065929974206242976),(1357,8892344072205848141984),(1358,563017031214735420),(1359,609136323133165828765366542398),(1360,4612194982366663966756),(1361,76471605598141298865512584),(1362,76473819464168312483012780),(1363,468430991934283783),(1364,463922444504735766),(1365,139101174423712),(1366,1148524020133937318),(1367,609134509597110200597730304150),(1368,103366240837765),(1369,1139548160853319868),(1370,23295503715937839188749007630769075639625752174647),(1371,463918595878494230),(1372,1108012517093875847),(1373,124807187701924),(1374,508963937397014545),(1375,124806717800596),(1376,9335065929974206136480),(1377,1085498367181136048),(1378,8302021240249378193558),(1379,9408852906269715513494),(1380,1085473625350774944),(1381,1085473625216491680),(1382,1135012671898640556),(1383,1031423832416747653),(1384,1108016912255041711),(1385,1148557005482770607),(1386,1107986125795221654),(1387,9335183005420965167254),(1388,1040435979809628310),(1389,8523368653936024158343),(1390,9408852906269715611798),(1391,1148557008569901247),(1392,4686017992406793510960),(1393,508942495712141344),(1394,4464621031974131597329),(1395,1148518522441531542),(1396,544992186539229222),(1397,2555860939762476901350322098241609),(1398,139104060145787),(1399,1148524020133961878),(1400,1148557005885464757),(1401,1148550411634352305),(1402,8892344072204908544136),(1403,14228299911),(1404,76473819211934844157526151),(1405,9335065929974743187604),(1406,139101174472878),(1407,68725181661237),(1408,35737685065760),(1409,14905478154053499658272),(1410,1108016365720871110),(1411,16711950537),(1412,1135007166018068534),(1413,9408947495606255337644),(1414,1135033556780195901),(1415,9408947485154249990166),(1416,1121500773102297238),(1417,135802303979668),(1418,14905541237437054328885),(1419,2109620692289712716710386317246500),(1420,1139536614571647157),(1421,1148550411970207920),(1422,34155881069802362142638084),(1423,62126769553425),(1424,117110270763141),(1425,100617461858437),(1426,77078356160951372085706926),(1427,9372026978707803414633),(1428,8855464076159304409142),(1429,9371972920119112179817),(1430,125357748330601),(1431,1026930674324349033),(1432,8412616117600708796470),(1433,8855464092651978825812),(1434,14905541230836763238432),(1435,100616522317956),(1436,950360136756641924),(1437,8892344075504718643407),(1438,5132068672287809267906468764098770),(1439,631425893449098665299034153170),(1440,9408979023553701355741),(1441,1108016365720871095),(1442,626464158657663493347652468837),(1443,131400163344446),(1444,508963937866588197),(1445,98410451886102),(1446,103366241173637),(1447,14315051745353585434628),(1448,4612172464368527310884),(1449,3136320334185749331972),(1450,55531511914569),(1451,4169432588350818648072),(1452,6510256196),(1453,54708505568571483967103049),(1454,1080994217999302821),(1455,1080994217999442085),(1456,9335165022361691324597),(1457,382843355748802580),(1458,1148557009710989502),(1459,218256749289476),(1460,1837530776884428881),(1461,4169459613798752714829),(1462,9261373529272213880982),(1463,1067478468093411494),(1464,4161200147),(1465,10805764116),(1466,53332421550148),(1467,69825498669088),(1468,572010485097603104),(1469,1148557008100319422),(1470,106115690905654),(1471,1080994217999442092),(1472,1148540514956067020),(1473,45633893752854),(1474,105015844151468),(1475,65289669037080275546341511),(1476,140204712763580),(1477,9408812373322977894601),(1478,1139528917520589001),(1479,8117540287063797440645),(1480,27179261958),(1481,572019281996062790),(1482,69822679752751),(1483,1076490610653593680),(1484,563003285440167968),(1485,572025879736918076),(1486,37783101295547713162223652),(1487,4648867771589467684908),(1488,4648867771589669011500),(1489,990910679573217301),(1490,990910129817329812),(1491,68725651243067),(1492,8389361723),(1493,9408965508355497582782),(1494,118209782145156),(1495,69827176046639),(1496,69825296998447),(1497,37480832969667857997201445),(1498,33853243727977340482420752),(1499,1040453574143418569),(1500,25390246441303524050518020),(1501,25390246441303524251942918),(1502,9076798001594171465878),(1503,1139542110049312935),(1504,9408924967160811806901),(1505,30239858483222),(1506,563000535318634528),(1507,110510717608068),(1508,68725651284027),(1509,468430992672219143),(1510,468430992873758767),(1511,544994935452770340),(1512,30528771529027799841030148),(1513,3837386691975651647561),(1514,1139516820879220884),(1515,277320633504121257556701216777),(1516,1148550411634475184),(1517,486445941273698372),(1518,14610393316863263711264),(1519,1139516820879220900),(1520,468429892825489444),(1521,3320765255821505380356),(1522,787368252881775604444546121774),(1523,9335183037310023991509),(1524,9335043399330074755220),(1525,33853944789819433645621292),(1526,69825297129531),(1527,3837377684776262672452),(1528,1071983720276877513),(1529,9408924972110828986569),(1530,544992186538844167),(1531,1085478024404041873),(1532,103908211408928),(1533,572024229395554336),(1534,563007134804353069),(1535,572025876515348512),(1536,37782953708079925550268453),(1537,4612172464368527114300),(1538,108312969494662),(1539,37782769240639187515318308),(1540,27808467073952805745115140),(1541,1040449725718405270),(1542,8523413693230766022790),(1543,74357129229057801099329671),(1544,972895727079120967),(1545,88255274419400942188396548),(1546,69826370846779),(1547,76170591758970140204089492),(1548,9408979023553701355727),(1549,3837377684772436910085),(1550,1139516820879220909),(1551,33853944789827131569438764),(1552,972888033719287889),(1553,132505111232621),(1554,1148550411634647206),(1555,571992890025566240),(1556,1085494518957400239),(1557,103912372674652),(1558,9408947493957323702462),(1559,8191327264458147291268),(1560,7969961829224622252167),(1561,65289853509026811628535944),(1563,9408979020803646873781),(1564,68725584339012),(1565,9408947495606255362220),(1566,3837377671030823256069),(1567,34088820334614),(1568,563017030409265229),(1569,9335178533711067447473),(1570,7121289985944694743093),(1571,8523368657784785150088),(1572,68916741670855888258367620),(1573,454892702778163205),(1574,2515298598248603998723620597235756),(1575,53332488609824),(1576,1108018014988058799),(1577,74357129233564152391712914),(1578,1824027674583752780),(1579,1783495277937418316),(1580,1121517267924459668),(1581,7423673909982550660257605573017646),(1582,121502545199136),(1583,563003286044188704),(1584,563003284902903825),(1585,68725987065888),(1586,787363113913812902760973451300),(1587,20605326119331164377508251374140653612),(1588,138000857333908),(1589,9076798001593969074199),(1590,8523395679381877997718),(1591,9297978721614351212598),(1592,981902929958609095),(1593,3984965149814424215629),(1594,968391031363379333),(1595,7969930301278451204229),(1596,68726725247067),(1597,972891882211819653),(1598,68916741666351189388239046),(1599,7969952822025031950483),(1600,77078245480486929828659406),(1601,77078356133924276226678990),(1602,8191327264457543311495),(1603,1148557009375371469),(1604,3837359659931050475552),(1605,47833655017479),(1606,9335137983169392246967),(1607,31435871794158843363450912),(1608,4612154448320548937801),(1609,1067478469435760772),(1610,12027664488512367419431),(1611,277331515718200808123054522372),(1612,792724804888428564),(1613,463906499438460975),(1614,463901001544548359),(1615,255033179546539802133392408580),(1616,468430992672694351),(1617,9799082121),(1618,14905478154053029838880),(1619,1107989974220161199),(1620,130300517253180),(1621,16980279383),(1622,88255422209552704338296836),(1623,55531511914501),(1624,563017030878896181),(1625,1076486768202145926),(1626,1013431426489106636),(1627,123709890928846),(1628,8302007727800893161668),(1629,16711852233),(1630,53332622778385),(1631,571992890830938144),(1632,8302034751047723458720),(1633,572025879736934494),(1634,4686036006804967432240),(1635,1148557009173799084),(1636,9335178524913900683425),(1637,9335065929974743072916),(1638,1139548160853319900),(1639,1139543209829392544),(1640,4990042282926429514369593045598345),(1641,1085493418237993136),(1642,508960090515644448),(1643,4990042280206309504225034221305990),(1644,508963389319012425),(1645,9076622334260735811604),(1646,30225949719762040749342724),(1647,1085493419445756077),(1648,129757876101284),(1649,129757876101316),(1650,9076770979996407218326),(1651,1121500773102297223),(1652,9408979023553701093557),(1653,572019281391935567),(1654,224855966539780),(1655,28413077566733106960474116),(1656,9408978994413220364461),(1657,161084493905996),(1658,1031445275377049801),(1659,1148539963052540076),(1660,9334908289142364741782),(1661,8449622216635707965641),(1662,1139540463198052540),(1663,1085497267669508272),(1664,508966138433806372),(1665,563003285842878496),(1666,8892344075504382976160),(1667,52232909922324),(1668,9224480049372071608498),(1669,609133602681357536392912191622),(1670,990910679573217413),(1671,6510313552),(1672,3557031958),(1673,6509994006),(1674,53330676203540),(1675,9335178533160573698257),(1676,69827377668161),(1677,6125057658548614594580),(1678,8892344075504718635209),(1679,1148544913740783817),(1680,14905541230836763295776),(1681,1148555360108077278),(1682,8302025743298712903840),(1683,1148548761964372158),(1684,1148550411231813822),(1685,8523368657784919343254),(1686,8449581680390569533588),(1687,626470505961037424157638836400),(1688,77078356178969069063225537),(1689,3689610048812018343940),(1690,1040457422299799716),(1691,8302034751047723122833),(1692,9076770979996205965462),(1693,1121518367436087446),(1694,972894631594926228),(1695,563003284097843253),(1696,9076798002144061571207),(1697,1080994217999245484),(1698,1121518367436087431),(1699,1139543212245663908),(1700,9335137999112780685444),(1701,40134322077713),(1702,132507124760721),(1703,4686035998007800373303),(1704,62128917299217),(1705,139102986592444),(1706,1130525566757953671),(1707,4362584124),(1708,572025879736934462),(1709,132506990543041),(1710,8449622216635707891860),(1711,8892402629995650343087),(1712,8449581680389965119635),(1713,127008962543780),(1714,571992890830938160),(1715,76473450434695851343872126),(1716,76473007712840831697854670),(1717,1139529467276435661),(1718,571992890495352854),(1719,571992890495377430),(1720,572004985794388021),(1721,1135039063399170237),(1722,9076798003793396162695),(1723,1148550410023805104),(1724,4026982453),(1725,8892362086054467592393),(1726,129757741613093),(1727,1139548159442591794),(1728,67405584369311056089612424),(1729,4990042282019735149658621567631494),(1730,1085497816351277192),(1731,9076798003793396162710),(1732,76473450452711899523522708),(1733,9408979012007084171447),(1734,8892344072204908527752),(1735,127005875273864),(1736,7932955736241568268438),(1737,13503584177088541343783),(1738,1148557008704381135),(1739,1148557009039925461),(1740,127005875388566),(1741,98410317651988),(1742,8449626718586067517589),(1743,71637267500358471861739718),(1744,423386197419933718),(1745,1144046262788145329),(1746,125907034923189),(1747,132506654728328),(1748,1040435979809603750),(1749,77078097640790622163222678),(1750,72241804197143180798927044),(1751,125359158239381),(1752,1148548762367180998),(1753,1837528577726980174),(1754,1148550411634393254),(1755,38386715538020300621275180),(1756,140200014872726),(1757,127008962560183),(1758,4612231016111485501508),(1759,37783433377475084505653318),(1760,4169428084752600719433),(1761,9335137994714801250492),(1762,563003285440069692),(1763,123709689569481),(1764,1080990362527146057),(1765,51682885484599),(1766,1139548159443722414),(1767,8302007727800893153481),(1768,563000534513369133),(1769,131957436235919),(1770,77078356138427325427032245),(1771,127008962683013),(1772,463918596079820822),(1773,1107991623890297013),(1774,8389140542),(1775,106115154436246),(1776,11812503561),(1777,130857387352164),(1778,9371981942711529709673),(1779,116010624778388),(1780,127006882062515),(1781,1031442526463664276),(1782,1148557009174192318),(1783,1148557009375518910),(1784,4021858626415561875526),(1785,99517614891174),(1786,572025879535558743),(1787,68725986951200),(1788,9076798001593970114583),(1789,1342316552),(1790,8449599694789079015572),(1791,16711950549),(1792,1108012517094400135),(1793,96768634192005),(1794,1031448573509214404),(1795,1107989974488637606),(1796,106115624206397),(1797,9408979023553701093565),(1798,1013430876934627488),(1799,572024227247915055),(1800,8892344074404737130656),(1801,787368252549707210962902712374),(1802,122609573044256),(1803,954875284611965093),(1804,1139543211977056432),(1805,1139534415213011092),(1806,1148553159809417339),(1807,544996034964398118),(1808,1148555359436914878),(1809,864796144500637868),(1810,995412079304810661),(1811,9335174030110769184968),(1812,5839044627),(1813,56630687899667),(1814,277313379838514083846355468292),(1815,4058752127208774099017),(1816,495452590638293065),(1817,47832446959624),(1818,9408979012556504359090),(1819,1139543211641315501),(1820,1139534415615705294),(1821,139103322218702),(1822,8892344075504718618825),(1823,54432000286740),(1824,1324087980348203017),(1825,51682885648403),(1826,31133160660864922755940356),(1827,4649011904371877331020),(1828,508962288800735305),(1829,1148538315932745878),(1830,1324114371378864147),(1831,9408979012006950068417),(1832,3837386685927331012676),(1833,1076457079710187656),(1834,252556392589118862280223670276),(1835,139652338819167),(1836,1080989268317249641),(1837,1080917243191697440),(1838,7674777890300112208007),(1839,9664471073),(1840,77077544414117043620905126),(1841,2535581007851702181247616450461702),(1842,53332421533776),(1843,508963937866604583),(1844,1139534415213011140),(1845,77078356138425127142072526),(1846,1148544911525994674),(1847,1040455223679312073),(1848,69826371084375),(1849,572017629976780822),(1850,103916332499109),(1851,38386900045993434027507756),(1852,4464566973385440542788),(1853,46733271195701),(1854,1022438075987951764),(1855,53332622811168),(1857,136905774383158),(1858,3763342978061292322820),(1859,122105234316143551899140102),(1860,64685390401004481809137736),(1861,1992455546985175367684),(1862,3837341644433029382212),(1863,2656412220204165152772),(1864,1918659562391570792452),(1865,2140065532221906542598),(1866,4169459613798484222000),(1867,250083535304744022612348403718),(1868,68725987065921),(1869,131406606581964),(1870,314467297753792344709077827590),(1871,572013781216305199),(1872,999917878961954963),(1873,110510717608070),(1874,139104060407987),(1875,1002761960408129529494366470164),(1876,30225359338372845508116486),(1877,4686022496006420889679),(1878,2039910),(1879,454899300049502253),(1880,1108012517094514823),(1881,1783478785128718412),(1882,1139511323186806957),(1883,8389304373),(1884,9408965508355497320620),(1885,4685981960860726591535),(1886,66498890031625530464845957),(1887,47832917008437),(1888,130857387729079),(1889,9371909829592087273534),(1890,963883583378350217),(1891,252568181091784311385539313736),(1892,46732801130504),(1893,37783101318059662709833774),(1894,9408307908583805755447),(1895,4685972946511357853718),(1896,8302025743848535761041),(1897,1148555359906750654),(1898,1040401338749927479),(1899,51682885427238),(1900,549493036447842323),(1901,8449568166842304348296),(1902,572010484829003831),(1903,28715308994614063085436932),(1904,1148555359906750527),(1905,1148544913941913775),(1906,391851654649405462),(1907,47833453936695),(1908,1139534415213011077),(1909,3394583752918373408805),(1910,1107989974220185766),(1911,468429893160902701),(1912,4685936917166730846270),(1913,222105711386670),(1914,53330676531248),(1915,2140056525022651785220),(1916,68726725238869),(1917,135802303979684),(1918,1035941177416278183),(1919,1062975419295604903),(1920,34156250045217882449068076),(1921,69827377856572),(1922,131406270963909),(1923,4686036006804967137335),(1924,162179173105668),(1925,257522661627091293989276532740),(1926,9408979010356273127603),(1927,4058752127208505663561),(1928,4685981954812607651913),(1929,46733808074805),(1930,34156176249234388490338350),(1931,454910297112125460),(1932,454910297112125493),(1933,2089231806845364757556692634476548),(1934,2140070035821533782020),(1935,103907406004244),(1936,30238717411347),(1937,54708505568571484302647369),(1938,549493033964593171),(1939,68723436593188),(1940,572024229798355023),(1941,454910296508039221),(1942,314465485176787228646323568644),(1943,563005484866117705),(1944,572013783632502857),(1945,25993897608793307228454916),(1946,3837359658831538552840),(1947,69826370871355),(1948,68726725271643),(1949,15053106176229332729888),(1950,68726724976693),(1951,139104060407869),(1952,27203708975711765798461486),(1953,37783396483986388941447241),(1954,508942496182009901),(1955,4169459613797343174701),(1956,508967238012370989),(1957,222105442885678),(1958,436895898468458528),(1959,47832446869511),(1960,3763397025106856566790),(1961,1139540463332327612),(1962,4612235519711716900941),(1963,1819524072808636460),(1964,38387564232378275183771710),(1965,279804977723820953424692953092),(1966,4685932413567103328260),(1967,554003234286264358),(1968,4685981958661636603942),(1969,4169432579004298559535),(1970,468430992672546863),(1971,4169432579004164341805),(1972,91813382119477),(1973,68915413338628501955215492),(1974,14647097629632178044934),(1975,508963938873499696),(1976,1819524074956136496),(1977,15089900570890291265540),(1978,441403896880578610),(1979,572025878461669447),(1980,572025877991931983),(1981,1148518522239320087),(1982,1085491219885859020),(1983,1026935627428962436),(1984,1040435980078080166),(1985,68725584339004),(1986,563017030409134125),(1987,14462814842529937571886),(1988,96768164552839),(1989,109960826716180),(1990,68726724984891),(1991,572024230267854903),(1992,69826370822199),(1993,109961968484372),(1994,563003285440184340),(1995,4685936904520669257750),(1996,4612176961917619044372),(1997,6752310062980900307046),(1998,569517103277397695814928760966),(1999,132504641388689),(2000,53332488618049),(2001,454899300049461268),(2002,106115624304815),(2003,8892344072204908544196),(2004,9335065921177307766804),(2005,68726725025851),(2006,9076883578784056729766),(2007,1148557005482795156),(2008,441397847553171511),(2009,9076838540037124972679),(2010,106115691372716),(2011,9076667379610442629270),(2012,1837538475210555468),(2013,103366241173677),(2014,69825297096763),(2015,1148550411634647238),(2016,9408695262138332397718),(2017,13429788191944442880044),(2018,1085497266528706735),(2019,1139543212245418148),(2020,2028451434957481429006789376000004),(2021,8302034753247350743241),(2022,77078356084380282144030774),(2023,9335133490566693241036),(2024,1010193228048634083570570797104),(2025,37480722248671019093499948),(2026,1148557008100139191),(2027,77078356079876674463203382),(2028,1148555358832697527),(2029,10810242428942808555524),(2031,32989308690452),(2032,8302034753247149416649),(2033,69822218338743175975985174),(2034,127006882062486),(2035,1819489987813892140),(2036,54709354136824269641654364),(2037,124807321936022),(2038,12080291861),(2039,1148524020670898357),(2040,869298644213735591),(2041,132506520928429),(2042,132506520682669),(2043,1148550411030290604),(2044,53332018855968),(2045,819754093932625941),(2046,103366240927798),(2047,88859885128367218314625047),(2048,4362256404),(2049,563009333223759925),(2050,67623992074276),(2051,9408979025751315046583),(2052,1819489987679658030),(2053,1008905279020638229),(2054,563000534983155748),(2055,76170812890164860013027398),(2056,1139541013222342862),(2057,468430992873914404),(2058,10804707348),(2059,98966181159044),(2060,16174760113),(2061,4685981958111746515017),(2062,562985691710447648),(2063,127008962543797),(2064,138544975421525),(2065,5704687637),(2066,8486529193585601749044),(2067,1324114369768120326),(2068,1148557008099082294),(2069,9076870067985174896847),(2070,382843355815747604),(2071,127006882062436),(2072,37783101313563761207640132),(2073,29319956398883712532529156),(2074,972888033719779463),(2075,1067410293070250020),(2076,127006345191602),(2077,83023128215684),(2078,4685981958111276572727),(2079,4888630234908171157745157717655745),(2080,68916151235365213707878420),(2081,628941550151875798452420608206),(2082,106115355689096),(2083,11006173193),(2084,4686036006804967399511),(2085,463922444504735799),(2086,4686022496006420889647),(2087,9408979018605093724383),(2088,136902620463176),(2089,1121519466880598216),(2090,47833118334996),(2091,9113723013288842141860),(2092,4169459613796068098093),(2093,8993669139),(2094,743156068171702373),(2095,564564738657337360201624387716),(2096,391843406298660871),(2097,459414994439020564),(2098,1040401339421220919),(2099,40134322061329),(2100,76473007712838081911881860),(2101,1139547609687924917),(2102,572025878663061566),(2103,4169432591651031146543),(2104,572024227046481959),(2105,279805884713302022934367354884),(2106,508966138500735024),(2107,8449563661043586605221),(2108,1139543211641315502),(2109,323987033116837066767744060425900089770129),(2110,1085493418036633764),(2111,1139543212379906212),(2112,1139546510780276917),(2113,1148557008704094383),(2114,563009331411722260),(2115,4685981960860726730799),(2116,40133650972679),(2117,8892357570358198829231),(2118,69521204585161854402232454),(2119,1085481323140087983),(2120,77077839584549018143350918),(2121,1819509227992162308),(2122,3136216737647807332357),(2123,135805055565988),(2124,9194176532),(2125,1035927980860309638),(2126,797199263834374224),(2127,37782363340203724858834988),(2128,3726688205987186515988),(2129,4648867771589668995111),(2130,311980235037594166445973274646),(2131,2555799030972009993923365389565974),(2132,8892344074404938490016),(2133,1085497266327330992),(2134,1035875748755873814),(2135,4888625283148014007216858866434224),(2136,1026867449788178452),(2137,12214525975),(2138,2039934),(2139,7121235893820764643381),(2140,1148557009710866622),(2141,255033179546521786635035754500),(2142,88255274473445787856699396),(2143,38385793133245025526792196),(2144,131406270963916),(2145,1139541012484047021),(2146,1139543212245614756),(2147,132506252427473),(2148,270245116042616837),(2149,292763115857379348),(2150,110512731095185),(2151,9076622340864584360083),(2152,13490077833),(2153,279794096063130213722599251974),(2154,16710942774),(2155,76472860107361944447033504),(2156,139105066819761),(2157,8855464099249048592480),(2158,9335137969424691265672),(2159,103907405889556),(2160,1076464776828543126),(2161,1148557009375207476),(2162,3874271165776117669908),(2163,40136536653841),(2164,139100369043604),(2165,1080995317645164721),(2166,127005875413015),(2167,9076838540033634934916),(2168,1139537712271253685),(2169,1148557008704118973),(2170,1139516821416108213),(2171,572019281996046430),(2172,4464621033075992297545),(2173,109413219483783),(2174,626473528497010444408725012628),(2175,1031444175731146949),(2176,53330676531260),(2177,4169459613797410512944),(2178,116004785676310),(2179,14315123807345938309124),(2180,3837287601237500936200),(2181,1040401338749952055),(2182,51683154124822),(2183,69825095983126),(2184,8302025744948584349856),(2185,1139531116745236676),(2186,53332152868917),(2187,631425893485924581851869667381),(2188,116011228913830),(2189,76473450353624460041879735),(2190,139101174472756),(2191,626470203840308021488833274037),(2192,9408979020802640289975),(2193,41543364900656515875497789603230171316),(2194,572010484829044787),(2195,1139543212245672124),(2196,819734301918019593),(2197,9335043411976606220476),(2198,8892393615649570152624),(2199,10805747734),(2200,76473450434695851545272342),(2201,8302034753247149400265),(2202,3726634151794729984032),(2203,4899127313),(2204,1139516821281890471),(2205,36558090557298225645021984093980966944),(2206,8486511133005321936967),(2207,14905541203348301398060),(2208,2048684319705342683744764059508742),(2209,2048728887662524720218100054941702),(2210,9408879909723054637222),(2211,53331481927712),(2212,4685981958111276752969),(2213,314473344153958019308536389696),(2214,14905478154053365456928),(2215,62128917159968),(2216,4169432591651232735311),(2217,572010484829118496),(2218,906210496653181138927253831743),(2219,110621398472192531379150926),(2220,88859885128365020432375862),(2221,53332421566496),(2222,106115624206369),(2223,51130982113313),(2224,1837530776884461600),(2225,572019281995980887),(2226,824228557643063383),(2227,2576123542325352449751679662366774),(2228,34155475169369098644021280),(2229,8449509605200183754806),(2230,802216581217963559589350285382),(2231,34155733477830425617817632),(2232,35738289086496),(2234,224853684822022),(2235,4058752127208572772435),(2237,255044061059607037552663642128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c52791670259 0x2fc5f147099cfe 0x123407f84471437 0x9c43eb4a6f9cfe) (w 0x153c2a684dd07fe 0x1f9427185390e12 0x1d3473887488e13 0x10143f58e130bf6)) (q (w 0x138c2a78e7f0e12 0x137413847098a72 0x1fb42a7854d07fe 0x25243fe427189c6) (w 0x1fb440087ef04e2 0x1f8c27185390e12 0x138c3ea427194e2 0x1c2645f88848a73))) (q (q (w 0x1244203803514dd 0x101e2a7917b0206 0x4145da80571c89 0x1fbe1a680bb22b6) (w 0x3fc24880350821 0x51460d44118206 0x3743f74885945a 0x153c73f8709080e)) (q (w 0x8e43a988fa880f 0x458431a81ed2202 0x153c58082950176 0x101e45f848b080e) (w 0x137c3b48bb11ee1 0x137e8a98e7f22b6 0x1f8c13884070fa5 0xb24304427194e2)))) (q (q (q (w 0x3ffa203c92d1ce2 0x122467680150f26 0x1cb405d80ff020a 0x145c28d8eb3075a) (w 0x40a2384d14f0c6b 0x120c72b851509c6 0x13cc31a479384e2 0x38b231ac27109c6)) (q (w 0x8640708083002a 0x3fc08290cb038a 0x2ec880823d0472 0x18d42a88b01052a) (w 0x138c13887090f26 0x20e53887e30fa6 0x2b9a138d0b30821 0x9c43438ad51d6a))) (q (q (w 0x9c6041841101b2 0x17941da8f9f20f5 0x1b4c35689bb03c6 0x83c48888c11c6e) (w 0xffc62e82af07d2 0x23dc06b813f129a 0x205c4018811055e 0x20c27185430906)) (q (w 0xabc87a83e881af 0x1c2604187d70c6b 0x15ac57c90370da1 0x3340a08869001e) (w 0x307487a8bdf021e 0x1c2441282af17aa 0x35c590854d09ba 0x384a06bc0830b2a))))) (q (q (q (q (w 0x138c40b91610ea6 0x3a3a384c27101ae 0x124443780351836 0x1974224894901fa) (w 0x1e4e20c8413091a 0x1e4c06c8b3704bd 0x43c05680cd0282 0xabc5ea90f517be)) (q (w 0x153c0418b2104e2 0x1e4c4a4882a8f27 0x35e384827101ae 0x138c40b916709bd) (w 0x137e13880d71cfe 0x4404384c2bf19f1 0x2b5c3674793850a 0x1fbe3c989cf0296))) (q (q (w 0x39c4175869d0579 0x17ec38c8a691236 0x1fbc40b84df22a6 0x39fc20884dd01b2) (w 0x9c406b854f0a9a 0x273206bc08309c6 0x273c056814b138e 0x9c61108af1123a)) (q (w 0x35c72b80830a72 0x54c5ef40d78906 0x5400b8584857b 0x1c667f1882a89bf) (w 0x208c51f814b2289 0x88457881ab139e 0x22fe06b87e28fdf 0x5cc87880d90e31)))) (q (q (q (w 0x120c3f788bf14b6 0x138e04180d709c6 0x1e4c43b89ff0d9d 0x9c420880d914b6) (w 0x35c271854d09ba 0x395a06bc0830a72 0x120c29c80d704e2 0x438a041c12b0106)) (q (w 0x24544a740d7a22e 0x138e88983b484e3 0x4b628e8a4f0259 0x201238cc5b50fc1) (w 0x162a3c9c8110b8a 0x1f623f7c3cf0796 0x101c76348bf8b8a 0x3843ba87ad22ae))) (q (q (w 0x2674208854f1cfe 0x101e8a9851d0b86 0x54c1578abb12b9 0x24c04288250823) (w 0x2123bac5950b72 0x1dd441180930822 0x1f8c3aa80828823 0x88c45386788eeb)) (q (w 0x1aac341826f0556 0x208c2da88208f5b 0x20842e18818914f 0x22fe45f87e491f7) (w 0x245641185bd1031 0x40946f281250259 0xdd431a80d7199e 0x14e4041821f114e)))))) (q (q (q (q (q (w 0x35ac86040d78c5a 0x83c6ad864d0f1e 0x1a4425f89150bbe 0x98489c8dc2914f) (w 0x199c33a87d71f6a 0x229c1958ff50b16 0x150c24180d70bbe 0x26ca06bc5390106)) (q (w 0x20aa453d07903fa 0x31c53886351416 0x336a06bc53901ae 0x36451c49b38176) (w 0x1a1c05d829501fe 0x20c81281370a72 0x4b46f249ff81ae 0xdd4316902513fe))) (q (q (w 0x35c0418137043e 0x3ebc23686ce825b 0x8843558af11c6a 0x1f842da840688db) (w 0x4dc096846d1bca 0x18b429c80830ae2 0x4484511412d81ae 0x101e2ef88c911d2)) (q (w 0x11b643b85bd1079 0x1fee3fd85bd0fe1 0x321c3c791210769 0x31923c7c5df11d2) (w 0x1d4c32781a10bf2 0xffc0f48bb11eae 0xbdc17883ad0ed2 0x456c8a9854f1cfe)))) (q (q (q (w 0x27fe28e8131052a 0x1fec25f878f08da 0x20c2a186910906 0x4b42ef80d70a72) (w 0x2ec14a823c88db 0x27fc3e9478f9002 0x437a3c7c1410f1e 0x19b473e86d1015a)) (q (w 0x3f1c203878e8ff7 0x35c29c846d0656 0x612203c12d0bbe 0xaac4b7901902d6) (w 0x4b42038153021e 0x101e538812d8a72 0x43745518aa51885 0x104536843d0316))) (q (q (w 0x31c345800f009a 0x5cc1108da914b6 0x2c8425f853b08db 0x31441c8847c8a77) (w 0x33486e90e9072a 0x2c84345846d08a6 0x1a4424184070a76 0x4b406b82e90a86)) (q (w 0x38444f40d78a72 0x3fc865823d0432 0x4b614a80bb0472 0x4b41c8d0c90209) (w 0x1dd2096c2950176 0xb547c0439581ae 0x16fc4104407a08a 0x29c4878846d904a))))) (q (q (q (q (w 0x35c04183950a72 0x6140eb896e8a77 0x18ec3f241d7939e 0xe0c593894d05ea) (w 0x36a415f81d70296 0x14ec5388221026e 0xe540b980d70106 0x54c53840838a72)) (q (w 0x296c53840d79a6a 0xfd406b836d009a 0xe540418ec11b76 0x44c2041c4830a72) (w 0x142471e8515220a 0x1ab4847854083af 0xe0e48888cd0402 0x3bca1cacced0eb9))) (q (q (w 0x2c7c20d45399722 0x1da43a48f570eee 0x18fc32085cd0b96 0xe94022839a8a77) (w 0x18ee04187de8b9b 0x19a457e82fb194d 0x1dde89587758cee 0x447c15783252255)) (q (w 0x85445e8c448f1f 0x1fac32387d49003 0x1ee2323c20f1002 0x79c03c87d9226e) (w 0x23042b4815d0c32 0x38c75f8255057e 0x83c2848691042a 0x422c3ea4079845e)))) (q (q (q (w 0x1e411785091182 0x171c89d40798c8e 0x6c467e866f024a 0x1f4c0e082af1222) (w 0x87c03c85091182 0x186684587ec8ad3 0x15a430c86350fa9 0x142410f80791182)) (q (w 0x150203cc7e10c76 0x230473581df0d1e 0xfe410785090906 0x15a41c190788ad3) (w 0x83c03c8e3d1586 0x1f5c31d85090906 0x200486c8d7e80f3 0x2aa21c1c2150a12))) (q (q (w 0x20422b4ce310db6 0x3ea230cc8052036 0xe0c3f586190176 0x1fc480d87fc8707) (w 0x6c48978b448c8f 0x142407187f90c8e 0x142448b468f8b62 0x33457c800e8fdb)) (q (w 0x43d45908c1d1222 0x1fb430c864717aa 0x16c428483830d1e 0x9321c1c7e10c76) (w 0x1bda126ce730db2 0x594331872b0432 0x3f3a30ccf650db2 0x1faa323ca991c1a))))))) (q (q (q (q (q (q (w 0x12245c945b18b62 0x1a3e3f280ff2296 0x1b6625985090f1d 0x191c092868f0b61) (w 0x12cc3db80ad0a12 0x24c31d87e10706 0x2ada03cc7d700f2 0x359c19e43839706)) (q (w 0x68400e8e90867b 0xa146808bdb05de 0x14246cb88c70b8e 0xd1c7ff85688b63) (w 0x68457046478ad6 0x3c540f98ae08d1f 0x2a04738834f1d26 0xb0c2fd8b9322a2))) (q (q (w 0x3e5c773478f8592 0x45023f6c0e3058e 0x231436e834f0cb6 0x1fe616482c31502) (w 0x12442458bf52285 0x2fc7d148018b36 0x45dc1a786191d26 0x15ac36d8a81118a)) (q (w 0x45c230cc2c90586 0xcf415a48bd8252 0x1e431d82e91ace 0x112475790be856b) (w 0x8ca19ec48d115e 0x3cc2c18bcf0782 0x3d5c8048e870286 0x37424386ff0cc6)))) (q (q (q (w 0x20042d0834f067a 0x15ac3f687f90dae 0x3a72119c2c90586 0x8cc0008885017e) (w 0x18b42b587ed0c32 0x3c22119c6b7117a 0x38ac2b4864717ea 0x121e02c8c3c867b)) (q (w 0xc6a19ec347067a 0x1f4c06c90b3124a 0x14240eb8433128e 0x75e15f833d0fb2) (w 0xa244e78141162d 0x4a417a82f1050a 0x181c30285210faa 0x1f4c3ec8e311de2))) (q (q (w 0x1fb411981d70ad6 0xcf603c863b056a 0xbd42fc81e91585 0x384428a81250dc6) (w 0x8cc0eb833d1c7a 0xad43f6863b0a12 0x75e38c87e100f2 0x3f9c05880bf0dfd)) (q (w 0x8541768eaf0472 0x3a2a119caa7226a 0xad654088c5069e 0xcf6070834f0921) (w 0x3a5a224c4491c85 0x3a9a2b4c885017e 0xad230cc2190162 0x59439886190ad2))))) (q (q (q (q (w 0x3d9454088c5069e 0x2e4465242b58ad6 0x2a9c2b4c1292002 0x38ac785461981c6) (w 0x24c1194647868e 0x231a119c07903ae 0x142443e87fd156a 0x8cc17486190ff3)) (q (w 0x1e42b58f650c76 0x1f52119c1d70126 0x1ecc15a85f9198e 0x75c04980790a12) (w 0xad631d82330fd6 0x231c3e98af10fa9 0x8cc15a87eb0a12 0x374c04542338c76))) (q (q (w 0x4cc3ea87b9198e 0xbbc17881e9024a 0x1ecc68b828507ae 0x14243558d97118e) (w 0x18ec75f82b58fd6 0xf5e119807903ae 0x2a9c17485b10ff1 0x15a443e45b196e2)) (q (w 0x2a9c12b81610b62 0x8cc1eb82b501c6 0x75c04980790c76 0x1e3c3f242338fc2) (w 0x2f3486942b58fda 0x2a0460a834f0a76 0x45445c9901b1ce2 0x20c15a87e50bf6)))) (q (q (q (w 0x4a409642b58fda 0x3841a78a60825b 0x8cc15a87e087af 0x1e603c81d70126) (w 0x75e2848be71999 0x168a119ce4f0c3d 0x38ba15aca61049e 0x14ee2fd86df0cae)) (q (w 0x7cc3a485d315c1 0x16c60b28e930e56 0xfac53085a3006e 0xb0c2fd8e71068e) (w 0x257229dc53b0592 0x1f5a2e9ccfb0ce6 0x1fac119c1d70466 0x1b6c53046198c76))) (q (q (w 0xd1c0718ebf1552 0x103402c83888c3f 0x59439587490dee 0x168c32b86df0392) (w 0xfac1eb8e711c5e 0x186430f87e50bf6 0x18ec0eb83471c56 0x41a40aa85d282cb)) (q (w 0x1424119883d0c33 0x75c3f24233845e 0x16648bb824c8c3f 0x187c2fd82b511be) (w 0x38c10a8ebf04aa 0x93631d81650466 0xcac67d87770ac1 0x252428a87d90966)))))) (q (q (q (q (q (w 0x1f943eb85090faa 0x75c0b28233049a 0x1b6c24841658c76 0x8ce0718ee714c2) (w 0x14243eb8b190fa5 0x174a0b2c1650c76 0x59403c424d82a6 0x214208861882cb)) (q (w 0x18ec0eb850902ca 0x413c7e6416580f2 0x1046284887d1b2e 0x39020c8c2170321) (w 0x10343c583890e5e 0x111c2d08e470a4e 0xd1c5548ab70cba 0xc4402c83868ba7))) (q (q (w 0x7b463390868623 0x15cc096418f831e 0x186616485b0825b 0x4b60b2812d00f1) (w 0x391c3c483110ded 0x124422383e70a4e 0x38c5538a0514c2 0x174a188ce2b068e)) (q (w 0xd1c53085ff0bfa 0xa1438482f08a4f 0x36409490b3021e 0xc4420887d30a4e) (w 0x20e31d81d70106 0x1fc2208c1530fa5 0x1f62293cd5d22d6 0x142404187d3049a)))) (q (q (q (w 0x2b480040838c76 0x3d845f685b0849b 0x39c41a68489031e 0xb0c30c418f8bf6) (w 0x195c87b88a50a46 0x9340c785a30b3a 0x14ec1eb8e710a4e 0x20c3f687e50bf6)) (q (w 0x14242b986b7025a 0x59403c863b03ae 0x4b66e383a48107 0x33ec889845321a2) (w 0x20c04284b30656 0x1e431d850903ae 0x45c1e440798fc6 0x1484690876d0232))) (q (q (w 0x1547ad86ff0df2 0x40040818013015e 0x41842b440838252 0xb0c14482f0822f) (w 0x63e538807882cb 0x93633986691c01 0xf263688b5d048d 0xda63cb836912dd)) (q (w 0x19bc2f987a108fd 0x2fa448886d30372 0x1bfa293c509055e 0xf2229dcb91143e) (w 0x19cc228832506d2 0x332c334866f0cee 0xda6259850915f6 0x1aa0cdc19b20f1))))) (q (q (q (q (w 0xb6409d8023008a 0x1f5c0d8820f208a 0x1e471b819b13a2 0xb660c7863b0a12) (w 0x149c09290b31431 0x1e43eb90f10362 0xb6616c818f0c76 0x24ea1e4c433114d)) (q (w 0xe8c59f84211b46 0x5d4031824d087a 0x334067800f06c6 0x12cc126c3c906d2) (w 0x18ec284807905b2 0x109c1bc42d9831e 0x142471b9079114e 0x63c31d80790906))) (q (q (w 0x187477082f086d3 0x1fac355896f0252 0x4a408b4379850a 0x231c3f5411781c6) (w 0x18ec284807906f2 0x18221bcc2d9031e 0x359439a87af03e6 0x5a4142872b0e66)) (q (w 0x84c10d81cd0486 0x94c73985230076 0xb1c4b28ee704ae 0x1e42ca80e306f2) (w 0x3bb21bcc2d9031e 0x420c40b43c98d16 0xaac4e8896f0792 0xafc6ab45278566)))) (q (q (q (w 0x149e14285270b63 0x149c463891d102d 0x186606e853a8ba7 0x4a40418d2101c2) (w 0x2014406881107d6 0x20c2d883c88107 0xa1415982ab13a2 0x1e41bc85d31ffa)) (q (w 0xda40c7863b0a12 0x43b440b437985b2 0x149e29388c72002 0x3bca1e4c1730791) (w 0x4a42e9d0010c32 0x20140078083005e 0x20e15f82c90792 0x296c402853b0e79))) (q (q (w 0x38406e829903da 0x59417882f501b2 0x1f940b2c1292002 0x33c82a85270106) (w 0xda41bc80ad019a 0x63c31d850900f2 0x1424126408385b2 0x1e40c780830966)) (q (w 0x162412340838c76 0x76c0c3424d8da2 0x67455c88a105b3 0x894111800f13a2) (w 0x2c643eb43698cd6 0x20c31d818f0a12 0x442c08b887c86f3 0x322c5c841178382)))))))) (q (q (q (q (q (q (q (w 0x205c0948d1b1a42 0x25bc4e881171022 0x15bc4fe82850556 0x43f4126811782a6) (w 0x1eb41bc850912ee 0xda431d81d70b1a 0x27f40c78153203e 0x1e4041856f1bae)) (q (w 0x45c3458678849b 0x54c1b4858d0d8e 0x415208bc56f13fa 0x174c68d42ab815a) (w 0x205c09481650592 0x45c08782ab1022 0x11bc007802f02ea 0x1eb412680ad019a))) (q (q (w 0x407c4fe8dd703ae 0x63c2b781530b1a 0xde403c80830c76 0x1e404180d70fb2) (w 0x20648a48824805f 0x1d0203cc51d1046 0x1b82041c1f90dfa 0x189a06bc6a70596)) (q (w 0xc4c4c3411787ea 0x12b424d41658b82 0x29f4337818f8a62 0x33c567424d8d1a) (w 0x113c253849a8557 0xde606c810086d3 0x3a293c6111609 0x10fc252458998f6)))) (q (q (q (w 0x174e4b084628b83 0x32c230cc0bf0df1 0xf74468461f8b8e 0x584540463b9942) (w 0x28c13c81088e13 0x1ed23bbc6cf0147 0x1f723c5c6ad0762 0x23d43e9478f80e6)) (q (w 0x345c2c781410faa 0x3fb4333868d071a 0x1ddc488849f093a 0x10d42198561027a) (w 0x1e3c22a89310aba 0xdba1c6c5030d5a 0x28c084849d001a 0x361a3cbc6cf04f2))) (q (q (w 0x24c43cb86890eee 0x1ab41d9838d0f1e 0xbc40e438d8a06 0x9e445547779036) (w 0x1ab42288afb09b6 0x1ab436787db0a06 0xe221c6c38d0a06 0x3cca3cbc10318d6)) (q (w 0x8e40188059042a 0x1f6a3d6c0ff020a 0x4cc3dc47ed805e 0x24923fec7d70ff3) (w 0x1b3c17d8afd0146 0x200602782688147 0x1ab449885030145 0x179c15886d28147))))) (q (q (q (q (w 0x28e0518aaa910b 0x79c3118ccd2115 0x5ac0c5806300f6 0x1b3c17d82ff15fa) (w 0x24441d986870d16 0x229e09d86ad0a06 0x8a40c5806301e1 0x2bf40b5892504c2)) (q (w 0x140c36782fb05fe 0x229e45380a30d5a 0x419a455c52d1fb1 0x1fd43e2882f0176) (w 0x1ab405185031222 0x20b2051c13b024a 0x1f6a3e1c7c300b6 0x1cc468c7e71bfe))) (q (q (w 0x1fb249dc0a3122f 0x28c49d894780e6 0x2302051caab114e 0x229e28486352116) (w 0x1f9a49dc8f30605 0x1f6c01789619bfe 0x27461ac849a930f 0x129c77480d115f5)) (q (w 0x14bc7e549ff889e 0x49405d81049417 0x30bc2978d68943f 0x28e622784a71dd2) (w 0x249451fc0d91a21 0x494527c2fb15fa 0xaf615e87f51556 0x17b43578fb51275)))) (q (q (q (w 0x28e415e8cfd0d9e 0xaf628489870146 0x17ec4298a3f1b31 0x23cc18182bf0dbe) (w 0x216c338869d0d5e 0x49428481ab0d9e 0xaf445388551556 0x4943fa8a4f130e)) (q (w 0xc6a0d5c9871556 0xabc60e90f51f4a 0x447a0d5c5090356 0x17b615786350f42) (w 0x14bc17d87a10769 0x8a40758ea104c6 0x39a42f68aab13fe 0xaf40d5868d094e))) (q (q (w 0x171c5ed41ab8146 0x126c422866f0d9a 0xd640168b331b1e 0x14bc88d84ad00ce) (w 0x1e841da8339067e 0x212434680a30616 0x3a8a15ec843095e 0x10841ac839d190a)) (q (w 0x287a19cc52f1d42 0x2464181433f8f86 0x38ec36985f11f6a 0xcfc2568339076a) (w 0x7fc55580a3057a 0x17ac36942bd8fe6 0x41219fc3b51c76 0x3a8400745ed8f86)))))) (q (q (q (q (q (w 0x12b419c832f190a 0xaf419f852f0bda 0x2aac09281ff0146 0x98215ec7f30176) (w 0xbec57e816b1b36 0x1fcc05d82bd050a 0x3eda15ecaab0d1a 0x88460e80d301d6)) (q (w 0x20fc34682bd01a7 0x34a0d5c9870356 0xb5408640d38d1a 0x115c07582630156) (w 0x1b4a15ec68d0452 0x128c24f85532186 0x6e46f04339895a 0x127c2ac86d3020a))) (q (q (w 0xce453f8efd0a5e 0x2aac092868d0146 0x42640c64339817a 0xbf419c8b39029a) (w 0x98c7db826505f6 0x2aac092868d1b32 0xce605182bd017a 0xcfe17d892515f9)) (q (w 0xcfc6648aaf0d9d 0x1a3419c86710cee 0x96449d43399556 0xa0c4794259844e) (w 0x14407e45ed8606 0x1f0e0dc81830be3 0x17b47da82fd04ba 0x42c55581250d9a)))) (q (q (q (w 0x96612c80d90146 0x3c0a6801f037d 0x1f0c369401f8d8a 0xc0c7da825d003e) (w 0x49412c86af11e6 0x3b406c80bd1556 0x7e19c80a3057a 0xed41fb83f503cd)) (q (w 0x142c2a985590936 0xfb41e783b4837f 0x1eea12cc49b0aba 0x8e43f842bd8472) (w 0xaf607e82bd00b6 0x79c2f2862311b2 0x964297807b076a 0x1ee0df80bd024a))) (q (q (w 0xaf212cc31317b5 0x6fc752807b095a 0x5ac13082130cea 0xbec17f8afd0eea) (w 0x364076801f050a 0x34c06a80bd0672 0x28c55581ff024a 0x362c34681ab08ba)) (q (w 0x1ee1fa8650803f 0x7e00f878f0355 0x28e29784ad13a1 0xd646428ea10b11) (w 0x34e29784ad0842 0x33020d5c29f0291 0x25a20dfc4ad0a5e 0x14bc69b41ff8d0a))))) (q (q (q (q (w 0xbf656283b4857b 0xe3219cc5030769 0x1a140c743f78a56 0x14bc45883a2831f) (w 0x31c40078dc7076a 0x3daa2f6c4ad07ee 0xc9c15882af05fe 0x104025839d0f42)) (q (w 0xd842568a990856 0x1dd63328b6c8d8b 0x18c1ce47bb8d96 0xd8436287bb07a6) (w 0x3c256842b0a16 0x2dcc25145ed8bda 0x2407746c5837e 0xa741528ba08f77))) (q (q (w 0x147c30086e28f87 0x1fce19585928fe3 0x36c23fac5bb1ca1 0x3fa453c61b06ca) (w 0x28aa48cc1030026 0x1ce21a7c163069e 0x2d9249dcbc51792 0x2f424c3c6850a62)) (q (w 0x32bc07f81050062 0x3efc0278c2493a3 0x43fc2838478943f 0x19dc69e4a39876a) (w 0x56455f8a28947f 0x29be27083ac949f 0x118c018801716a5 0x29fe07f810508ce)))) (q (q (q (w 0x40c01980350b41 0x2f0c17a4aa397ea 0x86c01989b4954b 0x94c12b89190206) (w 0x126a553cb71154a 0x201a557c66b0cee 0x177255ac80900e6 0x2daa562c73f0f46)) (q (w 0x14748a44ad7881e 0x2be6780863c95cf 0x164a580c09b01e1 0x8e40a0865b0c3e) (w 0x400230fc297047a 0xbc4204b058176 0xa5c11b4b1780e6 0x23c64f488f09633))) (q (q (w 0x2e0258fc9f70fa5 0xefc7464b278a6e 0x172431c916c9667 0x232e46585248c73) (w 0x1b0a59bc53103fd 0x15f42408b3989ba 0xd141c24b3f8616 0x1aac5594b459942)) (q (w 0x2dae1f0890296bb 0x168a5b6c0b71ed9 0x118a5b9c1630696 0x2e0e05b8b81888a) (w 0x118a54bc507152d 0x1d0c0fb4bd193da 0x173c4464bdf8e6a 0x3bc2524be3861a))))))) (q (q (q (q (q (q (w 0x167c64a859c97cf 0x2fd62708c7897d3 0x158260dc531148d 0x263260ec52b0a02) (w 0x13ec5e84c2f8b8e 0xb1c4d78d6497a3 0xb6c37649af8d3e 0x1a141b78d0b07ea)) (q (w 0xcc0804c358a62 0x24ae495857e987b 0x13dc5f14c4389ba 0x2cc06086fe97c7) (w 0x1d8e3b18be8988b 0x2752628c4ed0a95 0x50c8024c5d8cb2 0x28c2632ca490542))) (q (q (w 0x240a633c2a30176 0x13a414882a5209a 0x3ce42454c7989fa 0x14bc6a04c85888e) (w 0x32562958d409917 0x1ac435989a31b61 0x268e691860f0cda 0xae2653c659091d)) (q (w 0xae613b819705ba 0x25b61cd8e0512d9 0x33067b7860111b9 0x1cfc76582a50d7d) (w 0x332e21c8ed0998f 0x884577804b1559 0x3aac63c8a9c999f 0x31e62e4869f131a)))) (q (q (q (w 0x1bda66dc4fb16b5 0x3d941794cf98162 0x3d9464742f38ad6 0x23542304c8f8ad6) (w 0x13a427e890291ab 0x36c29d8ca49a17 0xa441528d0a9a2f 0x16402a86469a17)) (q (w 0x346e27885508c8f 0xd942934d218816 0xb601689d88a4f 0x12424ecc5e10b15) (w 0x262c7db4d378a36 0x15401b81029317 0x186605886189acb 0x29ce344836514e5))) (q (q (w 0x11ea6b3ccb70059 0x42a26bfc44f0a02 0x69c17b4d8b8a0e 0x37c0814d8f835e) (w 0xafc4594d9780aa 0x2eee0578bba9b33 0x5cc82282272071 0x2ec151823c9b63)) (q (w 0x31fe2298c7e9ba7 0x378615285d10d85 0x2ce66fe82851671 0x94a58cc2151631) (w 0xee41914e01a14a 0xa1432e892a9c0b 0x338a495cf1308ca 0x361a708d07f20ee))))) (q (q (q (q (w 0x83c0c24e138a56 0x38d61af8fa69c5b 0x38de22980cd08f5 0x8f2720c2af1ae5) (w 0x1542721c1a30342 0x42aa2d7c4ed0b5e 0xecc2884e4f8bd2 0x79403e4e51875e)) (q (w 0x39ae0f1819c83cb 0x342136ce8504d9 0x405c6244e818012 0x159c29590c69d0f) (w 0x6f47354e8b8ac2 0x39ae13b86550ca6 0x3a2c54d8d8b1969 0x8344bd4a9b894e))) (q (q (w 0x17242d98bda92f7 0x1ba487583029d17 0x3a462168cd29d1b 0x292e1008afd1495) (w 0x19e274bc5311345 0x26c04f849f09b2 0x13663448526813f 0x43fc293c5e119c5)) (q (w 0x35d41b74e9d876a 0xfec0f247998f32 0x16402a86f883cb 0x35d60aa895c87f7) (w 0xdb2708c5df1c21 0x30ea751cfbf143e 0x22444b4ea58d0e 0x36f2044c3f107da)))) (q (q (q (w 0x17ec7ac4ea78ad6 0x32765e58c9c9d5f 0x3ad63428adf2171 0x1292698c6851a61) (w 0x16b212dc67704b6 0x1a241af856f03be 0x3e3a311c6230c52 0xec74948ad915a)) (q (w 0x3b462988c829d8f 0x1b826a6c4371a99 0x14dc0ff49e793ce 0x455437041ff8c2a) (w 0x3bb609b82f69dc3 0xe141c5803506ad 0x3bc63428c3a86af 0x32fa695c36b1a55))) (q (q (w 0x3ac1324cbf826e 0x3b6a784c68d0452 0x34ea785c06306ba 0x161269dcd452076) (w 0xa6c16745858352 0x23740e88fbd1206 0x1da43a8869f0dc2 0x3a060068e809a8b)) (q (w 0x27623c809d09b5 0xbd219fc33f0605 0x2a9c65f8f338346 0x352a7acc137058e) (w 0x315c5ee4d4b826a 0x3d6e3588c8097bb 0x1bac6e681e312d1 0x34ec62c4dcd8d56)))))) (q (q (q (q (q (w 0x12ae22784ab1a1a 0x1db2482c9051d71 0x78c3144c5987f6 0xcb45d68c0a9a77) (w 0x2f3455189b4865b 0x2fc67c4bcd8ad6 0x1bc4338826099f3 0xf6c31d4f618d0e)) (q (w 0x9dc0d98b8487b7 0x3ba31dc1830367 0x14c424d8ac708ae 0x5447a4b858d0a) (w 0x3db65168f6b817e 0x3dc634583631f65 0x1ad2269c45909a5 0x78c134445988b2))) (q (q (w 0x1ad63458177151e 0x2b62547c2771239 0x29e0508a8f014e 0x9fc48e809b15b1) (w 0x1a2c053867904f6 0x273a053c2210ade 0x6740ab858d037a 0x2476053856f02ee)) (q (w 0x1a2c48e8221219d 0x16340de8246951f 0x2b440ce4ad982ae 0x24742d48a8f15b2) (w 0x8842b7868b014e 0x19f44eb8ace814f 0x3dc4007491d82b2 0x2b642c7802b13ae)))) (q (q (q (w 0x29c110856f02ae 0x1a2c0bd8a828057 0x29c00782210ade 0x2476110856f123a) (w 0x114487f89d90769 0x134134827f0cf2 0x67411085a506da 0x24742b78c2919be)) (q (w 0x3a13fc6110d16 0x9fc6dd436d9452 0x3c0ac836c84ff 0x15bc2d4817b06db) (w 0x1696345891d014e 0x55c56c846f0b1d 0x2a2437282df0cf2 0x1e9402686b504d2))) (q (q (w 0x8842b7836d02f6 0x1694345891d014e 0x3dc433e800e88df 0x15bc2d2846f04fe) (w 0x29c1b6427f814e 0xdac7d9446f8ade 0x1b1c2fa45a58d16 0x67433c81771f5a)) (q (w 0x91c1da89c308aa 0x163c2c689d7066a 0x1a2c015800f02b2 0x169423780a70442) (w 0x36ec1b2835f0ade 0x11544c9402b84fe 0x27dc4e682e4814f 0x1b9413441598442))))) (q (q (q (q (w 0xb7c70341778cf2 0xb9687f858a84ff 0x3b8c0a78dab0339 0x215a19ac68b1ac6) (w 0xcd2237c84900e6 0x53c13746b5a1fe 0x5dc1e982270b1a 0x3b042b7868b066a)) (q (w 0xdac02686b508b6 0x5de00783b502f6 0x9be2288e8108f9 0x18cc1f384c512c5) (w 0xbbc37086df038e 0x256434f8cb1078a 0x10b41d24335852e 0xef4481445b864a))) (q (q (w 0xbdc17886c3038a 0xaf235acbc51792 0x2ec6fd42bd8276 0x338c712907e8f4b) (w 0x364c462491d8bbe 0x3cc178499395d2 0x28a63428c1a93ef 0x2a0e129902704a9)) (q (w 0x1bcc62284451e2d 0x15402c871f0e4a 0xbbc0d386be951f 0xef46f84acf8536) (w 0x2372574cb33131a 0xe32599c88903a2 0xab47dd4c1b8a5a 0x358e28391329853)))) (q (q (q (w 0x373a527c0cf149d 0x1ac44554d938966 0x282e2568a0a9157 0x38d222ac4551929) (w 0x129c6bf4c95895a 0x22629b80889aff 0x34da6d5c1b31cd5 0xc4c46a4d378686)) (q (w 0x39605880e491ab 0x31e2552c2c51549 0x18dc31c4c798b7e 0xdc661a83708c6f) (w 0x24aa31cc5b51545 0x4c48b7492b8186 0x2f362da8bcc9547 0x23c04381d900f9))) (q (q (w 0x20ec2de887480fb 0x76638c87e2810f 0xb547da88f31be5 0x203a1e4c1730792) (w 0x1f8a38cc8050b7a 0x5347da47558eaa 0x40342e38d7c986b 0xa5c185845f2006)) (q (w 0x35f603987e888bf 0x14b44d14dcf94b2 0x37c67da90389347 0x149a6f9ceb71029) (w 0xa6c0f84527864e 0x381e5798bd883e3 0x19b44d481d50b51 0x2bfc3f441d58d06))))))))) (q (q (q (q (q (q (q (q (w 0x26257fc44100e6 0x14847704e25965a 0x38d67dc87af075a 0xa8478181ad12e1) (w 0xeb434f8cc69cd7 0x3dc61078e58998f 0x136473783270769 0x65c5664f81992a)) (q (w 0x1a8426286c0959b 0x3e8e03988429f2f 0x41408180df0f05 0x3d362058f4c9f4b) (w 0x15438187831e41 0x16023c1cfa500b2 0x3ed41304fa58342 0x206c6e7881c9f4f))) (q (q (w 0x3ebe44783e89f53 0x2362197c32f0b1d 0x350246cc6890ade 0x21127d9c6850a62) (w 0x203a7dcc073005e 0x2b1431e4fbb8d1a 0x3f2e68388ca9f7b 0x25627bbc3e11eed)) (q (w 0x2372088c1110226 0x672089c3df07ba 0x89c7f589251fe6 0x83486643df84c6) (w 0x7240e885a2924b 0xe2470283869f9b 0x3f3e8bb8ab69c0b 0x7d609981f512f9)))) (q (q (q (w 0x31f61cd83d118f9 0x3f76228850119f5 0x54c6d288f30309 0x369609a87ce82a7) (w 0x380a7f6c59b11bd 0x135c6d84e0380ce 0x36c60aa818c89af 0x79a15dc2bb1375)) (q (w 0x5e60bc843d0092 0x39bc63dcdc718f5 0x3ffe75991609ffb 0x165a80dc6f90e06) (w 0x119c2318443088a 0x252e110894aa03f 0x2a8a790cb911e41 0x41402b81f90fe2))) (q (q (w 0x1bf437f8b910e82 0x25f44968b951de6 0xa2414c80df01b6 0xb1c09b8cbf1eb2) (w 0xd761ae83a28533 0x33c2551c5b517b5 0x5cc20342b18562 0xeb45b48d1a880f)) (q (w 0x33c679d851b0a2e 0x175e2eb8eef1e05 0x79268dc51d1665 0xfe045808f007e) (w 0x1d241fd91090711 0x22e30587a70f52 0x2e62047c73b169d 0x32144b541e5826e))))) (q (q (q (q (w 0xcce19984808c17 0x37da4b5c06718ed 0x26a43784b4f8262 0x176477c4c778c4e) (w 0x3c0a642c7a3075a 0x2ae46064df79b1e 0x135e345856f09ae 0x3c076836b1fc9)) (q (w 0x5cc1078f090046 0x2a3c32e8cac8047 0x2a3e0828f1700b2 0x104c606c4f51a1d) (w 0x6744d489889a1f 0x3bbe200854e9313 0x288a35ac6b50aa1 0x168a79dcdcd03fe))) (q (q (w 0x32da7acc1c3038e 0x1af265bce3d134e 0x3f96278854b077a 0x3b6e21b80691db5) (w 0x38226d8c0671b61 0x1a7435986c111e6 0x1682704c2db1fb2 0x10fc32e825518d6)) (q (w 0xb1437e4c6b8cc2 0x409628c8eca9fb3 0x27d478b83410b81 0x27d60948a8e8b83) (w 0x6140c6804302f9 0x3c5e7978c84951f 0x407c814c0df2111 0x3d3c02c8e54a06f)))) (q (q (q (w 0x38a41c48bc30cc2 0x38c1a18f6f091e 0x3d6e1d98f5a9cab 0x2f7a10ec21d1505) (w 0x2f7e31e8641034e 0x3b3e0718ecf1dad 0x179436981b30ca1 0x2a4e54987d2a073)) (q (w 0x33324f4c9e90fa5 0x40ee1da85030d5a 0x16720d8c1b10fa5 0x10cc703504587c2) (w 0x40fe219903ea09f 0xed42ab85532071 0x268c3078d951a46 0x272a2abc6ab1bde))) (q (q (w 0xbc3f449cb877e 0x415606d8c9ea073 0x322e22a8c8b0769 0x337a830c6a51dc1) (w 0x129c60e4cdf8ade 0x1a0c35886ea983b 0x2aec6ce8248a0d3 0x1a1456f8e8c9b3b)) (q (w 0x3e8a83bc6ab1d6a 0x9ec0ce4fa3805e 0x240c4b98c1ea0f3 0x307e44486df07ce) (w 0x22464488ceb1b6d 0x3a196c32d0741 0x2a545344ceb9a56 0xcce2838332952b)))))) (q (q (q (q (q (w 0x1a52454c8a90fa5 0x12ee25d8d2b8cfe 0x26aa47bc2af11ed 0x14d47ad507b8b36) (w 0x24a40ee8e74a107 0x9dc6d58399129e 0x83c34d83070612 0x5f213bc7d90fca)) (q (w 0x29644204e7583ba 0x1932844c951109e 0x422249fc655127e 0x422634c8cbb160e) (w 0x24031815b1251 0x426605d823ca117 0x194c1cc89290282 0x5f44dd81df050a))) (q (q (w 0x8bc5b785e72116 0xa044cc869b041e 0x24fc1cc82709253 0x24a2138c20f0caa) (w 0x1fa44cc82710bbe 0x1f6434d86d52112 0x23f4039884c9253 0x219247ec695124e)) (q (w 0x2c1c42d884d1422 0x1a6465d88fd0fd2 0x23f63ec8929124e 0x32ec3ed8a590fd1) (w 0x213451e88409253 0x24a4488807309ba 0x2c1c49386950cca 0x1f6409287d31976)))) (q (q (q (w 0x12ea494c27711fa 0x20bc48484af0d26 0x78c31544bb8d22 0x4fc2878d4d0766) (w 0xabc83585e507d2 0x9c472b8c5f0fd2 0x2c1c493883f109e 0x12ec34c8cbb0d36)) (q (w 0x23f43e989991252 0x78e3f28277024a 0x181c0b0898103a5 0x2d9a138c2cd0396) (w 0x2e540e942779eda 0x72c303816103a7 0xa3c4ee44bb859a 0x39143a880bf05a2))) (q (q (w 0x111c1a68fe50ed2 0x123422484910cb2 0x38c12a81611d7e 0xa3c5d342d1842a) (w 0x1d461e08c968d33 0x22cc12a81c92175 0x14d46c348fd842a 0x141c0e749098d0a)) (q (w 0xee406f8ede839f 0x4142228443002e 0x2d6450380ff0aa2 0x4ac27780bd1406) (w 0x24fe62789d09253 0x67444789a90505 0x280e28a8a0693a3 0x23a44668b5f0491))))) (q (q (q (q (w 0x3fc40a942af855e 0x5444bd813e82a7 0xa8c27a8a2e92f7 0xf240494a11946a) (w 0x296610c8ed8945f 0x36c44b58e030bed 0x10cc00f820f19fe 0x2d662988ff692d7)) (q (w 0x99c12f82bb1315 0x144a15dcfb50d1a 0x262e2978a0b06d2 0x282e1ac852f07f9) (w 0x3c0a4b5c4ad12d5 0xd644c54b5f8546 0x393a4c5c3af0766 0x101c7ce420b8416))) (q (q (w 0xca41d7800900ce 0xed2194c96b0866 0x22ae16d88ab1a52 0x26f24b5cab10fa5) (w 0x373c4264ab18186 0x373c3ed4ba790b6 0x380c6d885f6989f 0xca400f820f19fe)) (q (w 0x13ec61743298fca 0x313c107883f19fe 0x30be00f87e9174e 0x10412f4c4f9156) (w 0x9740554c978086 0x2dbc08683030452 0x23c40cc81bd001e 0xe8c6d785f700c6)))) (q (q (q (w 0xfd471e832b08d6 0x423c18283f91b5a 0x7c1078ac319fe 0x313c1da84b30866) (w 0x18ac0b98e2c860b 0x33fc2fb81970372 0x3f7400f820f1586 0x313c18288ab0766)) (q (w 0xed2182c3290fca 0x12b40698bad1c26 0x384c638446b8d1a 0x1a3425680eb14f2) (w 0xca423583049157 0x82c5d682ba860b 0x12cc0e742bb803e 0x214c6e78844839f))) (q (q (w 0x11ac1058df088d7 0x23c6114809b039e 0x101c23584b31865 0x23c4007804d0082) (w 0x333c07844078866 0x73c04d90170a82 0xec61d883af1ac6 0x253a235cbc10fa5)) (q (w 0x30ba478c04b0082 0x3c0c5d34bc19286 0x15541818ea5050a 0x82c2e38d9f1f6a) (w 0x83c6698bc119fe 0x101c2ca88f106e6 0xec43f483af0866 0x36e431543b1803e))))))) (q (q (q (q (q (q (w 0x12f46ef8ac30416 0xaec1d883af041e 0x1f643f28329060a 0xc1619f8aaa8577) (w 0x3c0c194c1ad0479 0x49450a433f8542 0x43a1d8c9431c12 0x1d8c62b415382a6)) (q (w 0x310415282911516 0x15ac2da855112b2 0x147434f885310a2 0xc02203c51f0a32) (w 0x99c075800f12f6 0x1b7a25ec2211216 0xa9414882bf1516 0x15444ac84bd1882))) (q (q (w 0x101c61587e30fc2 0x1a7c10783c902a6 0x17620a9c5190256 0xf261de841d0ef2) (w 0xaec3f281531411 0x54e3f484f50fa6 0x1f7a203c4dd1bf9 0x1faa0a9c2bb02a6)) (q (w 0x10761108ff1155a 0x1fac1f4c2db07d1 0x1f4c3f28153083a 0x54e3f287d30c6a) (w 0x323420ec437027d 0x1f943ec82bb1556 0x18ae010800e897b 0x213a31acfb910a5)))) (q (q (q (w 0x3a40804763962e 0x80610083028ef3 0x4fa478cfa310a1 0x2bf4555816b1f3e) (w 0x1f943ec82bb097a 0x12dc2588ab4897b 0x116622c83b48963 0x250e11c80b11d51)) (q (w 0x2cd24bdc52d20d1 0x3fec8204a1598aa 0x261640689c9130a 0x23fa14dc29b0e7d) (w 0x2eb46754aab896a 0x3c0bd892e9783 0xb6c158417b9782 0x24be2e489748563))) (q (q (w 0x25d6307866d1da5 0x184630883650879 0x2a0a5e0cbad11b5 0x5bc7d64c2b81b2) (w 0x8940668246985f 0x310628b910c9867 0x4072627c5c92061 0xd242484c8d8582)) (q (w 0x13842a540e781ce 0x10f478283a299a7 0x1e3c3f44ceb8742 0x31b60ae8c6c9a53) (w 0x349a3ddc00b0f75 0x3fbc5314d278c36 0x2cfc4974a6394ce 0x2b6a533c5c91806))))) (q (q (q (q (w 0x90c3e94ab99572 0x17245428b9c8487 0x34ec21e4a8589da 0x284e26e8a1295b7) (w 0x33aa5cec0e30fb9 0x379a675c0410096 0xb65c780cf005a 0x25a25c7c6a51195)) (q (w 0x355a69dc61b0a6e 0x13d451e4d4d850a 0x2dc437c4d638256 0x36be3008eca9b5b) (w 0x24fe09584ef127d 0x34226efc2951af1 0x1f6a6f3c4510d5a 0x1645164df18186))) (q (q (w 0x380e51188b6945b 0xaf42188e3b0acd 0x8ac22c44318276 0x159e0f1881888b3) (w 0x40a6dac15d1b69 0x2c407f4e0987f6 0x1cee39d91069c5b 0x1afa722c2a30d7d)) (q (w 0x1f6248fc2a1123e 0xfc45434e4f960e 0x3d6c64086e7075e 0x190c1dd8f00950f) (w 0x23fc3ea43bb8c7e 0xcac7ee812c91ff 0xed46e3835c825b 0x32061608fd886bb)))) (q (q (q (w 0x11ea754c6851eb5 0x3b2e3568505013a 0x1be2531ca630fa5 0x11e2225c6630896) (w 0x1c3475e4ed3a1fe 0x19fc22780a28e1b 0x17242e7916c8cff 0x3b660f48e949d7b)) (q (w 0x28223c5c5050f15 0xfd44b44edf8a3a 0x225e3428537112e 0x3d8a782cdd12145) (w 0x2d343e94bc39786 0x16405f8100969b 0x3d8e5c8873c9eb7 0x3d5429182cd198d))) (q (q (w 0x39c446e88e71f22 0x42844fc4cc78d3e 0x39c6061865f0cba 0x2ec63018bb10c81) (w 0x22b26fbcdf71ead 0x10bc49948ad858e 0x185c6af86e89f3b 0x31667158c589abf)) (q (w 0x28c27cfc51b1ddd 0x2c443e94a31852e 0xecc29a87989623 0x89611287d28767) (w 0x3cb23ccc4e10a99 0x38a657484911c52 0x3cb63018baf0c81 0xa3c10b8b9b1285)))))) (q (q (q (q (q (w 0x28d27d1c69f1492 0x3e8c39c86f90432 0x2924714837d1e5a 0x17141f580550d3e) (w 0xd1c2de82329c53 0x2b860d68ae08467 0x3eb609480bb2195 0xbdc65881a12009)) (q (w 0xe2a7dcc2931b1e 0x2b727ecc9cb081a 0x1f4a7f7c0a10136 0x8bc116414b8296) (w 0x90612087d2845b 0x1f4a122c2450fa5 0xab43e942a7854e 0x91e12387d2855b))) (q (q (w 0x342124c2490fa5 0x3343e940d1845e 0x33e06787d2819b 0x1f4a0a8c1510fa5) (w 0x88c3e942218442 0x55e0ab87d28447 0xada0adc22f02b5 0x8fc3e942b7845e)) (q (w 0xace15987d2847f 0x2a24e7c9cf0fa5 0x2b2c3e940a9845e 0x2bbe57787d29597) (w 0x1f4a528ca510fa5 0x2bc43e9496f92de 0x2b5656a87d295e3 0x1f4a55dcabb0fa5)))) (q (q (q (w 0x2c8c3e94abf957e 0x2d865b087d29647 0x1f4a133c2670fa5 0x30dc3e94bd597aa) (w 0x22ee45d87d2986f 0x1f4a466c8cd0fa5 0x243c3e94bbf977e 0x33a667487d2921f)) (q (w 0x1f4a673cce70fa5 0x31d43e949119222 0x25de4bb87d298eb 0x1f4a589cb130fa5) (w 0x2d6c3e9438f871e 0x35611780d496b7 0x1f4a590cb210fa5 0x3c8c3e94efb9df6))) (q (q (w 0x3fa67f487d29e47 0x1f4a7f8c22f2015 0x376c3e94f0d9e1a 0x296e52d87d29bb7) (w 0x1f4a087c10f0fa5 0x15d43e94ac99592 0x3fde83587d28aeb 0x1f4a7fdd0570fa5)) (q (w 0x42043e9467d8cfa 0x37566ea87d2a00b 0x2872805c22f2245 0xc6c3e94a1d845e) (w 0x388e1178e228637 0x2dba614cc290fa5 0x66c3e94b6f845e 0x1b6636c87d28337))))) (q (q (q (q (w 0x29c2527ca4f0fa5 0x8bc80b4a71845e 0x27fe11789fea02f 0x1f4a71bce370fa5) (w 0x31fc3e94e419c82 0x243648687d298ff 0x1f4a743c22f1d0d 0x8bc3ff4ccf999e)) (q (w 0x5660ac87d28fff 0x1f4a1b6c36d0fa5 0x8bc1374ad995b2 0x3a061178e8084df) (w 0x1f4a155c2ab0fa5 0x252c3e9402b8056 0x31a663487d29297 0x1f4a66dccdb0fa5))) (q (q (w 0x28bc3e948f791ee 0x36766ce87d2945f 0x1f4a619cc330fa5 0xabc3e94cdf99be) (w 0x8be1178984855f 0x1f4a4c2ca850fa5 0x3bcc6ab402d805a 0x4a4163897d172a)) (q (w 0xc7449a8c4a8fa7 0x119433089f8863b 0x2a1600b8015126b 0x3bce42489991089) (w 0xcba818c0bd206d 0x1da4849432f8ade 0x22241f388caa06f 0xe22820c69f0dbe)))) (q (q (q (w 0x40282bc1131eee 0x425411e506b96ce 0x16c3d250818196 0x4460888102a113) (w 0x422e36685c704b1 0x3ce41358baf1e81 0x239c7818eab0c7e 0x3d0634f8f5511ba)) (q (w 0xed2560cac12221 0x1e3c3ed508f94ba 0x3bcc0398852a127 0x2e14458835ca12b) (w 0xfd41d783f70a62 0xd7659b84ad1da2 0x2e1635982230cf1 0x311a313cad10c4d))) (q (q (w 0x39bc7544ad1895a 0x14c42b28d051b8e 0x129c2278ed29a0b 0xdb43398d2c9d53) (w 0xe6c1d28045121e 0x2afc2c74ed398fe 0x428e111819ca143 0xe72145c28b0535)) (q (w 0xa6e0078361178e 0x2e2e22784a91715 0x35742298e810c55 0x364a096ccfb025a) (w 0x34340074bc7889e 0x30c6256844f1862 0x2f1e6188bc71155 0x238e256844f11c5)))))))) (q (q (q (q (q (q (q (w 0x1f8a618ce6f0fc5 0x33ee22784ad14e6 0x364c67d8c310769 0x26c0774c31889e) (w 0xed2523ca4719f7 0x343480b84a3013a 0x238c22784ad0cca 0x357628a8e3c813b)) (q (w 0x1f943f08ea70fd1 0x22b2852c5ed1d4f 0x1fac3eb87e50bf6 0xd8424e80d9214a) (w 0x1f5428a84ad001e 0x3c2558fb30fce 0x11e471b830b1aba 0x33d422784ad18ea))) (q (q (w 0x12ae28a8c31178e 0x12ac740809d148d 0x1282255cbc70a2a 0x322c0778e1318e2) (w 0x128c17e4a47895a 0x1fa217ec361095a 0x35763f287eb1986 0x66413c8d430da2)) (q (w 0x17b46ae41098212 0x65c0ed8077027a 0x371c6928a0b0c4a 0x38f408484db076a) (w 0xbf424c8041008e 0x1a146868479001e 0x113c2568a470cca 0x30c42ca8bc719ea)))) (q (q (q (w 0x361a03bc4ab11c6 0x128c1da852b013a 0x12b40068e370136 0x3a03bc07711c6) (w 0x1dc23d409d9916 0x23f203bc44f095a 0x50c0a289dd051e 0x1fa405d82150476)) (q (w 0x319c40a41098fc2 0x83c67f41098212 0x1fac4ac87e88287 0x4245578243050a) (w 0x31c45c5852f01b2 0x37ac25684dd0122 0x14041da84a30136 0x1dc28485071156))) (q (q (w 0xed42568a730fc6 0x113c03b85070a02 0x219c50688708213 0x25b20edc87510ee) (w 0x21fc506886b0656 0x9e65c588791102 0xbf61ce88b10c55 0x12ae227832b1a5a)) (q (w 0x9e217ec47705f9 0x11f418584ab1d4e 0x12ac17e81db089e 0x14bc53980a30cce) (w 0x371c638867f1716 0x137422784ad076a 0x1dc28385010a12 0x10457a41db8212))))) (q (q (q (q (w 0x128c0ed810901de 0x28c34684ad06b2 0x140428383b5089e 0x142c638407780ee) (w 0x279424841098a06 0x38c76a86db1b42 0x9e6655883e83b7 0x3e9217ed11d0485)) (q (w 0x7477b447d834e 0x17245a88c4f1752 0x136e6db88e68957 0x1a1435885350dcd) (w 0x19dc1128a468c4b 0x3524734462b8cd6 0x19fe03b8cfd1dd2 0x3cc37c8e7f0ed9))) (q (q (w 0x7c3eb46db817e 0x22ae3f487df0faa 0x6fc54c838d0769 0xb34455438d895a) (w 0x384c87f48ab8592 0x113c2538e691a72 0x208474e88249163 0x266441385c30b8a)) (q (w 0x25b63118bf091c7 0x23524f2c66b0489 0x2762505c313180e 0xf142ec4327864e) (w 0x276614b86c11962 0x164a523cbfb1205 0x84c1224af58822 0x9662db8258978f)))) (q (q (q (w 0x371244ecc811139 0x13b4518829708be 0x7340e8898288bf 0x301e5a98f189463) (w 0x30c6146829f1e39 0x2072640c14b111d 0x196c35f4c8b852a 0x32ae1e685108d7f)) (q (w 0x2162212c425170d 0x1e943e74b879422 0x350e3d287c69a4b 0x350c0288a111a49) (w 0x10dc21183b50a0a 0xe6c02883cd0866 0x4121d0c32b0742 0x138a4aac55112aa))) (q (q (w 0x138e6bd832b171a 0xcac05d812b12a9 0x14243b1495589ba 0x350e0a08dd29a4b) (w 0x218c72883731a6a 0x34964aa8d250742 0x194a6a4c7fd0209 0x425c1da818107ea)) (q (w 0x141c7ee84330656 0xcac81f4d5d8f36 0xd6e2b7835a9af7 0x2b402880691a91) (w 0xd6c6bd800f1ac2 0x1e6c7ee85071aba 0x1e6c03383a11a4a 0x171c722435b9a4a)))))) (q (q (q (q (q (w 0x199c432858b0d3e 0x113c1958bbd1172 0x350c83e48b980ee 0x405c45c84d10a22) (w 0x138c4318deb00ce 0x34964aa835b00ee 0x26e6f5809b1171 0xa445ccd850b25)) (q (w 0x32ac268809b001e 0x138c4318d25074a 0x25541ad8deb00ee 0x1a4c3f340298656) (w 0x1f9a1adc0290137 0x177c32540298052 0xe4c1fa8b071ca2 0xa44cc908d06e6))) (q (q (w 0xa619583a106b6 0x18c193879b0a21 0x9bc6968d890ce6 0xa619580291d02) (w 0x19cc229833701a1 0xcac01484790902 0x3c2118f0a8053 0x22ea137c453076a)) (q (w 0x202219bc67d0ce6 0x62a1add0b3173a 0x1140278af50c92 0x31fc19b800f0b9a) (w 0x3c81a832b0052 0xcac0148c7f066e 0x1164a884108053 0x13e80680ad080d)))) (q (q (q (w 0xcde19582970c3e 0x1f5a027c04f0479 0xcdc02782851f5e 0x10440a0832b1fea) (w 0xe6445c80450fd6 0x1f12022c0290656 0x13e6d2802f026a 0x2bd42c581410ff5)) (q (w 0x1fa419585df1f8e 0x13c1ff855109ba 0xa42548437008a 0x13e22883b4808b) (w 0x3c47a81711015 0x253c0c68db10282 0x2ec30f881f041e 0x1d8c43183990656))) (q (q (w 0x10b4211804f008a 0xdce01484b30952 0xdcc2088d8515e9 0xdce01483990656) (w 0x207c10786f51ba5 0x12cc19580bb0c3e 0x171c59c43938052 0x104457a80cd1866)) (q (w 0x1d8c431832b0726 0x1141b983990952 0x12cc2168423009e 0x18c72e40458052) (w 0xfcc75c909a809f 0x13e30a804f073e 0xdce01484b30fbd 0x30ea1c9c20f1d21))))) (q (q (q (q (w 0x10413443998a2a 0x2002134c39f0086 0x89433c43a1809a 0x178c0ab8592874b) (w 0x3ddc2cd896282af 0x138476b89ab11be 0x41b44c682cd09e2 0x2632203c0e30a3a)) (q (w 0x12a442c842389ea 0x177c2e383730052 0x171c3168406885b 0x21d2203c373085a) (w 0x3b5c4d588df0b36 0x147420380e320ca 0x101e1b985df085a 0x3b5c4d58fed1eb9))) (q (q (w 0x322a216c51d01c6 0x2fc21644379ab6 0x23d411b8437085b 0xa42548af5042a) (w 0x164c0a08373008a 0x2712203c32b080e 0x19842648a050a8e 0x138e0718ed704aa)) (q (w 0x1042288c6671859 0x1f722e6c1411632 0x61a30fc0290952 0x34543eb8051041e) (w 0x94a324c0ad0202 0x137426486c30f86 0x5740b086491cfa 0x2e743f487e309c6)))) (q (q (q (w 0x101c02285930b8e 0xdcc30f856f005e 0x138e19580290952 0x17343eb839905a1) (w 0x15bc33387e90fc6 0x173478242d18822 0x104410a8141046e 0xdcc16884e28733)) (q (w 0xbc1958ff5080e 0x101c3f542d18c3e 0x114413742d185a2 0xa4c67c8f8684df) (w 0xe6443a8c9f02c6 0x5746128dfd09ba 0x288411b81c904d6 0x2b405880bf1d7e))) (q (q (w 0x1fac0a0802f11ea 0x10441378215080e 0xb441938d7512ba 0x285a168c61f01c6) (w 0x13547528905056e 0xade16f86b109a2 0x1f721cccca90b25 0x171c32785f91bea)) (q (w 0x1fac3f4820f131a 0xdcc02280290952 0xec61d887d4880f 0xec440a82b70769) (w 0xdcc20383931aee 0xcac7fa84dd05a2 0x177c6ad4393841e 0x42621c9c0450726))))))) (q (q (q (q (q (q (w 0x3f1c0178141086e 0xa4254832b0bbe 0x24f41cf43b1808a 0x1954325818103fa) (w 0x205419b88028303 0x101e77f8260866f 0xf745da80532065 0x154408189190a9a)) (q (w 0x2e1c0958c4101ca 0x36430a83b5076e 0xadc2038feb0c9e 0x5040c0833705be) (w 0x338c2c986670cea 0x12a431683750b16 0x11a426e82d1008a 0xdcc1d8832b1fea))) (q (q (w 0x1fa20c0c0290726 0xede26e869d0d7a 0x19e410980bb0475 0x11a40a083b70b0e) (w 0xa41d881810b8e 0x21644ce8828876f 0xedc34387eb131a 0x137416884a9066e)) (q (w 0xdcc1d8802908d2 0x5040c085c70726 0x14543fe854c866f 0x13c30a80691d72) (w 0x19b426e82b7076a 0x395c4f8854c809f 0x13e26e84a9009e 0x13c40a90031005)))) (q (q (q (w 0x178419b8d3512ba 0xe4c1d881810b8e 0x114014832b1fea 0x13e26e82d106e6) (w 0xa4027847312ed 0x1f52027c2d10faa 0xcac7fa418185a2 0x9a61d08268856f)) (q (w 0x18c0f38049073d 0x67430b81fd02d6 0x1141958269044e 0x60415b82df0d0e) (w 0xb7c34383de8093 0x1245808181056e 0x8ea024c0290952 0x7f65c38341224a))) (q (q (w 0x3b6c0288e5f0209 0x2b402281fd073e 0x177c0a080290952 0x162c1b980490fd6) (w 0x2e1a0fec95d0656 0xa425483730ff6 0x161c027832b0282 0x3647f542b783fa)) (q (w 0x147437088af057e 0x60411d865b056e 0x1fac0a081fd015a 0x1fa2024c3730092) (w 0x1247e381fd9422 0x9ba024c3730656 0x37f44ae832702aa 0x13c19580491cfa))))) (q (q (q (q (w 0x9be0c089770093 0x3f1c2c5823f1ea5 0x124027832b0bbe 0x3b0c3f5404f84de) (w 0x108a11fc2bf05be 0x162c3f582b78b8e 0x243a168c6670d0e 0x11411f82d104d2)) (q (w 0x12a4110832b02ae 0x604024837304de 0x1f9c02787e90052 0x3a014c029096e) (w 0x25dc5908045819a 0x13e06682448093 0x25ba0abc2df0dd1 0x18421241819f8a))) (q (q (w 0x8fe5d6826680c3 0x1166f58c750089 0x12cc7ee8dc71da5 0x297c24542678656) (w 0x9a628d85fd069a 0x401a137c51d11bd 0x37dc17842d18d56 0x123407182ce864f)) (q (w 0x258c71a84470ea6 0xdce01a8702866f 0x13840d38bff148d 0x4dc70782f709e2) (w 0x1a7c14b89591962 0xe4e28c8798834f 0x18fa1d0cdc70ab9 0xa4c0f98237035a)))) (q (q (q (w 0xede1438fde8763 0x7cc31f81af05dd 0xf7e092810485df 0x3142203c0c321cd) (w 0x104c87c44238826 0x10de201863c884b 0x11a60618f991561 0x163418581411269)) (q (w 0x1f4a245c0c30b16 0xd5a268c1290a76 0x399c7af44d58ec2 0xbc2271c5fb1e5a) (w 0x1d845f445879e66 0x305436f87350cae 0x2ebc0e18f5e8b9b 0xf747a38f6e8bc3))) (q (q (w 0x110c1868cf28c3f 0x118c233801d0292 0x260a324c0c31562 0x22ca0afc2cd02be) (w 0x407a325c983006e 0xee453f464f96da 0x1c14123467d88ce 0x1bd60f58ef48d87)) (q (w 0x1352382c0ad048d 0x32c18e44d58e92 0x6be0d785848197 0x119a18eceeb11a9) (w 0x270c71c45858d76 0x183c1718dcd0ae2 0x306459b8c371e1a 0x2d6a171c5310d0a)))))) (q (q (q (w 0x27d23a4c4fb1d6e 0x306c1d04753817a 0xed21d0c4ad0a62 0x142c281901f07b2) (w 0x142c490479b89ba 0x2cdc05a835c8f87 0x6fc86b40b58742 0xed23e9c4ad07ee)) (q (w 0x1fac29881ff1266 0x1fee25683f70866 0x1faa3fece4f1101 0x12b41fb87fb016a) (w 0xbc3fe40b58496 0xdd442d8073109a 0x1c3400747fb816a 0x364c740866908a6))) (q (q (w 0x18841da8d6b039e 0x233445b8afd1836 0x11bc28489390966 0x9e20e7c9370d56) (w 0x1f7413cc78f005e 0x2d605a87fb039e 0x19c453b8b4d0bd9 0x332424c84970aea)) (w 0x73e88e84ad0aa6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3173083187703512612868),(15,139103321989303),(17,1085494518219284663),(19,18135842856281024290144260),(20,132506520821961),(21,127008962437172),(22,990910679572586548),(23,139102516093015),(31,8818480512723420586124),(34,8449577176790337634356),(36,1031441424938221620),(39,959364588171845684),(48,7969925795479465107591),(57,16979255381),(59,123709488275657),(60,594280739471172763566899650624),(61,8892393607403165769904),(62,62871743399174749788635270),(65,4132331908230449299472),(66,1080990367828877417),(67,9298194951023394496617),(68,1148536666665394383),(69,20937612838342158098752098853233999890),(70,53332622876737),(71,27203930345656096844718084),(73,1080990369707925609),(76,66527433515093),(77,14430150776),(78,609134509375722247366269616260),(79,609134811717862121814629720211),(81,9076811512392852299977),(83,9335160511064878801074),(84,100067571884085),(90,9335065921727063113783),(98,55528894382085),(99,1148557009375518903),(101,55531041890309),(102,117107988783156),(103,117107988668468),(104,81923415244853),(105,1013428127551529143),(106,14228299829),(107,69825297080375),(114,3557064723),(115,423386198628032519),(132,9335065932723656401095),(135,125906699345972),(136,572025873629356040),(137,69827377635407),(139,1080995317645107374),(141,118478567708927282362368006),(145,4612122900578739322892),(150,69219305198681369123299381),(161,1085497267669508289),(165,11611185204),(168,11074052148),(169,7121267437711665987636),(171,9408965512754617573548),(172,9076662876008936013876),(173,1026915284114505781),(175,571987392802971655),(178,4612194980717128228937),(187,5172586446448372684998147017162884),(188,8781690615065086386311),(189,69823436044559212631703684),(192,76473450484232698465853492),(199,9408852905719624179910),(200,3689641581156839342086),(202,220455974060076),(205,1139543211641364532),(211,572025878662881333),(213,10773348932547776913412),(215,468429891147636781),(216,1139534413736181812),(217,12819341489),(223,1013428127551529120),(229,30239925592079),(231,5132006770147098487179269557641268),(233,38387453335714109019439118),(234,9408970011955728621740),(235,1139543212245655765),(236,126459139006569),(237,1040401340360745015),(240,1035937873579024485),(241,136902150586440),(242,563003285440168001),(248,68723839180817),(250,572019279445549073),(254,16912228405),(255,1148557009375387855),(256,1085473625820594351),(260,869298094457749649),(261,1085480223628599469),(270,10847144912741254455302),(271,1035953272043544681),(272,12282388532),(273,12550823988),(274,12013690932),(278,837769598262722613),(279,564561110920215425583078096949),(281,4686017986907825840183),(287,968378385771298868),(288,103366039732276),(289,103366039601204),(290,97867541938228),(291,846774597487591476),(292,103365100077108),(294,77077323003650213278130359),(300,486445391383535689),(301,74357129229051205103542439),(303,104465886920854),(307,1031448024021803060),(308,4169432591650964299855),(310,252558206309930223141543526404),(311,572017632325853206),(312,4685941425712012869679),(315,1787959292192882711),(316,139102583201879),(319,9408947465916823994534),(320,2039991),(325,1842040971433844782),(332,69825498456119),(333,65289927296000907107516548),(339,106115557187636),(341,1031441424602669108),(342,106115557072948),(343,77078356133923174768345140),(344,1148557006153900205),(345,139100905906228),(346,33249297426088228964261943),(347,130300651741281),(348,1148556456263917743),(349,1013416031312281672),(350,8302007728900203356305),(360,1148557007965905079),(361,4648863265240792809516),(364,1076456529350393992),(367,140200551833772),(369,631425893485992153446385975348),(370,8707894651365021622478),(371,139650796011693),(375,4169459613796336648237),(377,31435871794158843229233184),(380,1148557006153900192),(382,1139516820543406132),(386,9334921800491002626198),(392,38085000704551694606344247),(396,68726255427661),(397,1139531663682142260),(398,257522056942888122233301475381),(403,14905541237433833062432),(404,490925348289355796),(406,571993588077164205908774281352),(407,1040457421494190213),(409,8302007727800557142149),(410,4686036000755103023157),(411,1416249785052182629973454309323360093365289006),(412,1139534415615606988),(414,56631157776391),(415,572025875709927444),(423,56630687752199),(427,807168341448901064183173947460),(429,14362787863),(430,631425893449107672498221686966),(436,9076811516241478590662),(438,8449626716382547722292),(440,42373807876991340754220011892117749894),(441,1842011281465352196),(444,10133602312),(449,3800421132488084480022),(454,9335065933273412214944),(455,66498779337646440899985460),(456,270245116848013317),(457,572025878663094304),(458,178676478173188),(459,5132043899280337191692588160983094),(460,8449491581454282096700),(464,9408979012007419896009),(466,9224480046622016954420),(470,224306412503116),(472,34156213156219589218418733),(473,77078097834465200302645448),(475,35738087759892),(477,2292179711696996158189207577559084),(484,277331515718223329419927584784),(491,495453140528324615),(493,468430991934496847),(495,10804690952),(498,38387453479846891496267846),(500,1148550409084174519),(501,572019280922140745),(507,1139534415481471191),(509,218257957208073),(515,382846104863416337),(520,15369281588),(526,1085490669525999777),(527,33853465129440271045066768),(529,4612194978517903646793),(530,4464621033075992436809),(534,4685909891718528278549),(536,76472860107361945050947729),(539,4169459615997977288777),(541,1080987069898621072),(542,130857387475110),(548,6308945939),(549,119990389043708725337047044),(550,14351972260597132320786),(554,9076811514592278274183),(556,9076816011044274528403),(557,8892303538159263228040),(559,8449171789044414685237),(564,563009882509713444),(565,9408924967160811806772),(566,8855464081656862548032),(567,1139547059529613432),(568,76473745654667422102921429),(574,468429893160804397),(579,468429891483254789),(581,1062975421308117045),(590,999917878962077846),(593,1013428127551529110),(597,309519165813126863473942577196),(599,16711950551),(600,9335174016914750357558),(604,1148557009375518913),(605,572013781216280623),(606,1139516820878655560),(612,68726725247027),(616,4685801793232843194374),(617,9076816019291618295955),(618,2109623165751792083307284272848964),(619,628946084029577261428885692599),(620,1085494519158989007),(621,314474552969038610054706028588),(623,486445941138726917),(625,4685981958661636489263),(648,1148548762098712766),(659,1085494519158907081),(660,4649007398023202455628),(668,292767513970909190),(669,1823997983407095814),(671,563007134804648013),(683,9408979020804251197601),(687,68010268698601747599925408),(691,1121506265894813760),(692,4169256924873794699270),(694,213861857525859),(698,1139531664957014068),(699,4501496501875354517541),(706,4612176957520579371028),(707,35738289020960),(708,7969930299079226704006),(712,76473450452714097404715028),(715,27203967239142594794635270),(722,1040455773166428295),(725,1148544911525994671),(727,563003285440143392),(728,12818325564),(736,40878264097677729542994321149417562132),(742,21103725755664602350500046195415957548),(745,414377898989232148),(747,4686036001857030864941),(749,53332152868884),(752,4685968447862754123823),(758,76472860093842898354847876),(759,1031448573240516772),(760,75318694166548),(773,2535568621801959056138523656634372),(774,38085258954455229361668140),(776,1085494518219399334),(780,218256615055366),(783,4169459613798350053421),(784,1148541613930717359),(785,76775645059170552631640265),(786,140203706245335),(787,74357793419941843433873586),(789,68010010372119423301869620),(794,1139537163924217958),(795,6571810230749138735093132105924657),(796,4464575992131244785671),(797,860291443818004616),(803,31435871780660139847499785),(804,30226540074124146104508460),(805,34088551882759),(807,119989282180510362326441990),(829,16711139430),(830,3394583760066339667988),(831,9335137992516717682876),(839,38387859393796452441759781),(841,16711868629),(843,136905708282069),(844,68725651234869),(852,126451958292585),(858,309514329667076999896604573728),(860,237713202851774116047855476780),(863,68726724984883),(865,56826081301418733940015156),(866,1013428127551528980),(876,626470203840308021488631947316),(877,1967626491485306554722645574828038),(886,140203706269886),(887,9298185943824139460677),(889,213856219611140),(890,436884902143975441),(891,216055242866692),(892,218254266122244),(893,563009333223923732),(894,213858904293420),(895,222652312633348),(896,3318039),(897,224851335888900),(898,846774597486805013),(900,4058752127208975163439),(901,3350793),(903,3318029),(904,3186959),(905,3186967),(906,3252503),(907,37480722248671019093557292),(908,8486403093895547002934),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,3186983),(918,3252519),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,30226466282644251840389124),(926,222105241501740),(927,224854020571180),(931,167681563672652),(932,563016480653484105),(933,220458121805900),(936,33853944789817235360546820),(937,31435797935129352936628276),(938,131956831363177),(940,3252549),(941,3318085),(943,3187015),(945,1139533865389334624),(946,3318087),(948,222657145061452),(949,14942268070955837972498),(950,217709342736460),(951,14647120165776485146642),(952,14757823148216879308818),(953,15052948535398095282194),(954,1130522268155822230),(955,9335016377178527531072),(956,84023517546402781887266822),(958,218259904036963),(959,224307217989731),(960,216060880781411),(961,1842018981738111008),(962,3187055),(965,1139542662422683861),(966,3318111),(967,16980295765),(969,8855337975369738035254),(970,140202833862860),(971,4990022472863264538348701790502920),(972,563003286044237856),(973,76472860120800716390563846),(976,139101979844796),(978,3556909064),(981,127008761233591),(982,3173168776439746789396),(984,1085498367449768141),(985,140204712886445),(986,9335178533160573698252),(987,76473413554725100480798868),(989,12215050373),(993,1139543211977056444),(1001,1139534415212912800),(1014,139096341798996),(1015,125909249695949),(1016,572019281593229374),(1017,1062975420436652196),(1018,4169428079254102941764),(1019,76473450484245341910048944),(1020,9664208929),(1023,1134975281522974741),(1090,1139543211641413805),(1091,8855473083358559150134),(1092,69827377741886),(1093,1148557007093506231),(1094,563009333223923780),(1095,140200686117036),(1096,314470925601283958557255327788),(1097,46733606707253),(1098,46733271162933),(1099,9408979007059281985743),(1100,3837386676579804168214),(1101,46732801212438),(1102,30225543850852327656562692),(1103,3689546993467687747588),(1104,130857387319462),(1105,47832447057940),(1106,572024230469492798),(1107,1148544913740849359),(1108,1148555906574876724),(1109,572025328839942191),(1110,572017630178107414),(1112,76473634920157584555679894),(1113,34088551882774),(1114,140204713017564),(1118,4362584117),(1119,131954818097257),(1120,1139543211641413806),(1121,9335137994716076482766),(1122,495453140528439366),(1123,140204712886460),(1124,1148557009375502556),(1125,3542202753600629358668),(1126,1148557007965921332),(1127,2361467000100808409132),(1128,15100477524),(1129,118759470596150),(1130,3837377681477190885412),(1131,1040457422434017463),(1132,1040457422434017446),(1133,8523368657784919367830),(1134,69827377872990),(1136,968384434159108228),(1137,571994192466255506777087483968),(1138,77078356138427317708398624),(1139,69827377872958),(1140,140204713017532),(1141,88255274419400942658158596),(1142,572025878461554743),(1143,8486529217774857560160),(1144,1139536064412590180),(1145,12953534641),(1146,30240126828564),(1147,1139543209829204020),(1148,1148522370865455127),(1149,8412616123098266935360),(1150,255033179546553311831286497284),(1151,16711876662),(1152,1139543212245614780),(1153,3320765255823988736044),(1155,508963937397030929),(1156,1148538315999994006),(1157,118209782366343),(1158,117110606028852),(1159,117107988676660),(1160,1139548159443738676),(1161,1148522370866495638),(1162,8486403099393105141824),(1163,139103321391191),(1164,2147663877),(1165,572019281996005438),(1166,76473450461726246140805320),(1167,563017027187785773),(1169,100617327526020),(1170,110513871945873),(1171,2089209),(1172,6510256183),(1173,76472675126447619791421493),(1174,69825498669118),(1175,4612194982366663901220),(1176,1139534415481462938),(1181,14610384306913283522592),(1183,55531847458836),(1184,132502762324104),(1185,3689619059859966492678),(1186,132506990543021),(1187,16979533911),(1188,55313042229327946379411543),(1189,968374536339898420),(1190,572010484829126688),(1192,69827377766453),(1193,972891882211803145),(1195,121508719468666),(1196,69827377725500),(1197,571992890495352870),(1199,136905708183753),(1200,15101239416),(1201,33854018585810625662386222),(1202,572008834085085206),(1203,572008834085085222),(1204,1148557009711120606),(1205,103363288014900),(1206,76775645023141755612676297),(1207,139100905914420),(1208,32989040255012),(1209,572024230469156911),(1210,1148550411634630846),(1211,125906363514932),(1212,572010484829143110),(1213,1148544913673773246),(1214,571992890495336480),(1215,76473634906638536584560787),(1216,468430989786751023),(1217,34088551882790),(1218,366468034729768109083302993972),(1219,1148557008301646014),(1220,77077544414123640489361580),(1221,9298267022367435382985),(1222,69827377856604),(1223,571992890495377446),(1224,54431530385428),(1225,7423673912400549873440004898406470),(1226,76775866424604137023193254),(1227,53332018733109),(1228,2040039),(1229,8412616123095850721344),(1230,572010485164728385),(1231,8855464076159572877366),(1232,508960090381426720),(1233,1148550411634614491),(1234,132507124760749),(1235,9408974517204422500559),(1236,140204578291884),(1237,572010484829044791),(1238,563017031214440493),(1239,4686036006802416959543),(1240,508960090515578897),(1241,1107986124787687477),(1242,2140029502323630850052),(1243,563009333559468052),(1244,62128917282833),(1245,106115489980583),(1246,414377898519330836),(1247,9298244511516996272300),(1248,103912238432348),(1249,9076816018191838306482),(1251,10133700628),(1252,8412616117598292582454),(1253,68727664648261),(1254,1148518522240204950),(1255,103366375276596),(1256,77076142290419659933319322),(1257,46732935602212),(1258,563017031214735452),(1259,8449626715836416032917),(1260,901258132033129809411611992108),(1261,4538191810746502094868),(1262,32989040254996),(1263,562985691240636436),(1264,108308070047764),(1265,454914145604149268),(1266,135800693096500),(1267,38387379737914290452594750),(1268,106115557081140),(1269,9371594577066536345673),(1270,68725651431484),(1271,563000536661000252),(1272,12885696545),(1273,508960090381426753),(1275,292768064666263573),(1276,46732801359908),(1277,11006255113),(1278,139103590695085),(1279,9335065929424986849333),(1280,69825297104947),(1281,122602056753184),(1282,47834259308599),(1283,53332622876704),(1284,6510329948),(1285,37782769240634789804351524),(1286,572025879736918108),(1287,10773348945742050795524),(1288,8389402677),(1289,14831755346),(1290,314470925711986937148620578848),(1292,9999482902),(1293,3320765255823652986886),(1294,5132058762721205508667359676776501),(1295,1148550411634647175),(1296,30240126844950),(1297,139103053717710),(1298,117112149426308),(1299,391851654179504150),(1300,1148541614467752086),(1301,47833453879334),(1302,40135731445765),(1303,72543961761470703555387444),(1304,61026586763311),(1305,68723168157716),(1306,8389042226),(1307,8389058613),(1308,69219305189674169868632270),(1309,9224480046622218576019),(1310,572010485164728352),(1311,972894631259168916),(1312,53332153114677),(1313,68725181440053),(1314,33854018585804027250196524),(1316,563017031214342189),(1317,1139543212245393585),(1318,508960090515800137),(1319,125908376657972),(1320,9298023809293376192564),(1321,562985691106377760),(1322,972895731307806868),(1323,8389140528),(1324,549493036447866899),(1325,127005875159092),(1326,132507124736176),(1328,4058752127208035762198),(1329,1148524018590162996),(1330,116558367203460),(1331,534854477731978015660810477628),(1332,572024230469492830),(1333,8389304402),(1334,139650863194285),(1335,15053106167432971141196),(1336,139103723774005),(1337,8523409190731657134287),(1338,9076811514592278274246),(1340,972895730301067411),(1341,968374535333134468),(1342,9408965501208202059959),(1343,3394583758416938008596),(1344,495453140528439334),(1345,10847144912743133528070),(1346,382835106726879237),(1347,42374254151908691105825228902404653268),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,453124442385452955703035224137),(1351,1035927981665927332),(1352,572019281996062758),(1353,1148550409083945012),(1354,4685981958661636603974),(1355,8302007727800557576352),(1356,9335065929974206242976),(1357,1085491219684565152),(1358,563017031214735420),(1359,609136323133165828765366542398),(1360,4612194982366663966756),(1361,544994935452770372),(1362,292764215503224854),(1363,2398355982998661496854),(1364,463922444504735766),(1365,136904298897591),(1366,1148524020133937318),(1367,999917878962077875),(1369,1139548160853319868),(1370,1139528367697477686),(1371,463918595878494230),(1372,74357461319994025059098759),(1373,124807187562548),(1374,508963937397014545),(1375,124805576818740),(1376,76472860116370243884384416),(1377,1085498367181136048),(1378,37480722248663321169739820),(1379,9408852906269715513494),(1380,1085473625350602804),(1381,1085473624679514164),(1382,138551351550127),(1383,563017027993190445),(1384,8523409190181431484552),(1385,1148557005482770607),(1386,1107986125392363572),(1387,4169459613798752854093),(1388,8449626697142906290228),(1389,76775645023129110087983270),(1390,9408852906269715611798),(1391,1148557008569901247),(1392,38387859393793699971702821),(1393,508942495712141344),(1394,4464621031974131597329),(1395,4685981958111478079561),(1396,4686036001855420047430),(1397,2555860939762476901350322098241609),(1398,139104060145787),(1399,1148524020133707828),(1400,1148557005885464628),(1401,1148550411634352305),(1402,129757741613108),(1403,14228299911),(1404,2292179711696996144672912345350188),(1405,9335065929974743187604),(1406,139101174472878),(1407,5839167541),(1408,117657878831238),(1409,14905478154053499658272),(1410,4362510358),(1411,16711950537),(1412,1135007166018068534),(1413,9408947495606255337644),(1414,1135033556780195901),(1415,9408947485154249990166),(1416,1121500773102043188),(1417,135802303709236),(1418,14905541237437054328885),(1419,1139533859148005463),(1420,562985691240636452),(1421,1148550411970207920),(1422,34155881069802362142638084),(1423,97868145918004),(1424,117110270369844),(1425,100615247142964),(1426,77078356160951372085706926),(1427,140202699579596),(1428,8855464076159304409142),(1429,9371972920119112179817),(1430,125357748330601),(1431,1026930674324349033),(1432,8412616117600708796470),(1433,69827377741871),(1434,14905541230836763238432),(1435,1148557009174143191),(1437,8892344075504718643407),(1438,5132068672287809267906468764098770),(1439,534854477731978009061391564837),(1440,9408979023553701355741),(1441,1108016365720871095),(1442,3837386691974577856580),(1443,131400163344446),(1444,508963937866588197),(1445,98410451886102),(1446,103366039478324),(1447,68725986951233),(1448,4612172464368527310884),(1449,3136320334185749331972),(1450,55531511914569),(1451,4169432588350818648072),(1452,9408924968811555643564),(1453,37783396429937145025208372),(1454,1148557009375502524),(1455,69827377856565),(1456,9335165022361691324468),(1457,382843355748802580),(1458,1148557009710989502),(1459,218256749289476),(1460,1837530776884428881),(1461,28715308972093318854197292),(1463,1067478467824894005),(1464,4161200147),(1465,4058752127207096115207),(1466,53332421550148),(1467,69825498669088),(1468,572010485097603104),(1469,1148557008100319422),(1470,106115690905654),(1471,1080994217999442092),(1472,50583239294995),(1473,50583239565331),(1474,9408947487359112798260),(1476,140204712763580),(1477,1148536116775346377),(1478,1139528917520589001),(1479,38387933104204405648506956),(1480,27179261958),(1481,572019281996062790),(1482,69822679752751),(1483,1076490610653593680),(1484,563003285440167968),(1485,572025879736918076),(1487,4648867771589467684908),(1488,4648867771589669011500),(1489,990910679573217301),(1490,990910129817329812),(1491,139652339761278),(1492,8389361723),(1493,9408965508355497582782),(1494,118209782145156),(1495,69827176046639),(1496,4685981958661032509487),(1497,37480832969667857997201445),(1498,33853243727977340482420752),(1499,1040453574143418569),(1500,25390246441303524050518020),(1501,3099395317541934112774),(1502,9076798001594171465878),(1503,1139542110049198132),(1504,69823436044574059461533828),(1505,34155991687203214269472790),(1506,563000535318634528),(1507,90169886015539),(1508,68725651284027),(1509,468430992672219143),(1510,2454426608217461897916756739112964),(1511,544994935452770340),(1512,68725181480980),(1513,3837386691975651647561),(1514,1139516820878950452),(1515,277320633504121257556701216777),(1516,1148550411634475184),(1517,486445941273698372),(1518,14610393316862055751712),(1519,279807698175818434919547650064),(1520,468429892825489444),(1521,563012081533165641),(1522,787368252881775604444546121774),(1523,609133602644441523650286469254),(1525,33853944789819433645621292),(1526,69825297129531),(1527,3837377684776262672452),(1528,1071983720276877513),(1529,9408924972110828986569),(1530,68726725288027),(1531,1085478024404041873),(1532,103908211408928),(1533,572024229395554336),(1534,563007134804353069),(1535,572025876515348512),(1536,37782953708079925550268453),(1537,4612172464368527114300),(1538,108312969494662),(1539,250089580487348015605687042052),(1540,27808467073952805745115140),(1541,1040449725718405270),(1542,8389402704),(1543,74357129229057801099329671),(1544,972895727079120967),(1545,88255274419400942188396548),(1546,69826370846779),(1547,76170591758970140204089492),(1550,1013430327111753888),(1551,21104030036376312445122396702735024172),(1552,972888033719287889),(1553,132505111232621),(1554,1148550411634647206),(1555,571992890025566240),(1556,106114818875444),(1557,10847365614963733708806),(1559,1108018014988288175),(1560,2250750504112216006660),(1561,959370085729984564),(1562,869299743725232261),(1564,68725584339012),(1565,9408947495606255362220),(1566,21441953300487),(1567,34088820334614),(1568,53332421566486),(1569,76471494534826903252738116),(1570,222656809050118),(1571,8523368657784785150088),(1572,68916741670855888258367620),(1573,454892702778163205),(1574,2515298598248603998723620597235756),(1575,4612194982366664163396),(1577,74357129233564152391712914),(1578,1824027674583752780),(1579,1783495277937418316),(1580,31133160660866022603563017),(1581,7423673909982550660257605573017646),(1582,563012082607030355),(1583,563003286044188704),(1584,563003284902903825),(1585,68725987065888),(1586,563012082606710829),(1587,8389361717),(1588,137999716352052),(1589,609133602643964089856338354214),(1590,8523395679381877866535),(1591,9297978721614351212598),(1592,981902929958609095),(1593,3984965149814424215629),(1594,968391031362986036),(1595,5172623587974540044265836049186988),(1596,572025880273887333),(1597,8302016736648811298949),(1598,68916926151808524284928198),(1599,972894630654926900),(1600,1148524020670701620),(1601,77078356133924276226678990),(1602,1010196855121254340687550840876),(1603,1148557009375371469),(1604,3837359659931050475552),(1605,963875879145414709),(1606,562985691509088288),(1607,3837386693622905561120),(1608,4612154448320548937801),(1609,1067478469435760772),(1610,8892371098751414640836),(1611,104465886683271),(1612,792724804888428564),(1613,463906499438460975),(1614,3837386691972967055367),(1615,255033179546539802133392408580),(1616,468430992672694351),(1617,9799082121),(1618,14905478154053029838880),(1619,67625804152854),(1621,1135030266232520913),(1622,88255422209552704338296836),(1623,55531511914501),(1624,563017030878896181),(1625,1076486768202145926),(1626,1013431426489106636),(1627,631425591254537249789562233033),(1628,8302007727800893161668),(1629,16711852233),(1630,53332622778385),(1631,572010483352567863),(1632,4686036006805034360880),(1633,572025879736934494),(1634,4686036006804967432240),(1635,38388006967750141697253431),(1637,8892344074404938391697),(1638,1139548160853319900),(1639,1148524020133584948),(1640,4990042282926429514369593045598345),(1641,563003286044237904),(1642,508960090515644448),(1643,4990042280206309504225034221305990),(1644,508963389319012425),(1645,4612231009513341788212),(1646,30225949719762040749342724),(1647,1085494519158644788),(1648,129757876101284),(1649,129757876101316),(1650,9076770979996407218326),(1651,1121500773101920308),(1652,9408979023553701093428),(1653,69823509836049005923197063),(1654,224855966539780),(1655,28413077566733106960474116),(1656,15053106176229332672544),(1658,1031445275377049801),(1659,1148539963052540076),(1660,216057591799814),(1661,100065692786822),(1662,1139540463198052540),(1663,1085497267669508272),(1664,508966138433806372),(1665,563003285842878496),(1666,9408852906269715538080),(1667,52232909922324),(1668,9224480049372071608498),(1669,563001085946994734),(1670,990910679573217413),(1671,68727060832329),(1672,3557031958),(1673,6509994006),(1674,53330676203540),(1675,279796514173028361962302660614),(1676,69827377668161),(1677,572025878663061551),(1678,8892344075504718635209),(1679,1148544913740783817),(1680,563003284903239712),(1681,1148555360108077278),(1683,1148544913673674942),(1684,14362312789),(1685,2040023),(1687,626470505961037424157638836400),(1688,77078356178959722744570049),(1689,3689610048812018343940),(1690,1040457422299799716),(1691,436896997912944662),(1692,9076770979996205965462),(1693,9408979023553030185167),(1694,972894631594926228),(1695,563003284097843253),(1696,9076798002144061571207),(1697,11073986613),(1698,314474552378742799696000426038),(1699,1139543212245663908),(1701,53331213074449),(1702,12684107838),(1703,4686035998007800373303),(1704,62128917299217),(1705,139102986592444),(1706,1130525566757953671),(1707,4362584124),(1708,572025879736934462),(1711,77078245480487479987011759),(1713,69827377766487),(1714,40134791921671),(1715,8302007727800624390277),(1716,76473007712840831697854670),(1718,571992890495352854),(1719,571992890495377430),(1720,572004985794388021),(1721,1135039063399170237),(1723,1148550410023805104),(1724,4026982453),(1726,8322211925),(1727,1013430327111753876),(1728,67405584369311056089612424),(1729,4990042282019735149658621567631494),(1733,8892344072205713907872),(1734,8892344072204908527752),(1735,59927746158624),(1736,7932955736241568268438),(1738,1148557008704381135),(1739,40135865663495),(1740,105007051874326),(1741,98410317651988),(1742,8449586183988720205876),(1743,71637267500358471861739718),(1744,423386197419933718),(1745,1144046262788145329),(1747,132506654728328),(1748,1040435979809603750),(1749,132505111355581),(1750,1787963140617584644),(1751,314474553079813667132507897902),(1753,1837528577726980174),(1754,1148550411634393127),(1755,38386715538020300621275180),(1756,140200014872726),(1757,127008962560183),(1758,4612231016111485501508),(1759,37783433377475084505653318),(1760,4169428084752600719433),(1761,9335137994714801250492),(1762,563003285440069692),(1763,123709689569481),(1764,1080990362527146057),(1765,51682885484599),(1766,1148557009710989532),(1767,712789),(1768,563000534513369133),(1769,8389042212),(1770,77078356138427325427032116),(1771,127008962683013),(1772,463918596079820822),(1773,1107991623890296884),(1774,8389140542),(1775,4362526773),(1776,68727060791341),(1777,130857387352164),(1778,9371981942711529709673),(1779,76473634929166983102111922),(1780,127006882062515),(1782,1148557009174192318),(1783,1148557009375518910),(1784,14227513365),(1785,1135007167360188469),(1786,572025879535558743),(1788,9076798001593970114583),(1789,1342316552),(1791,16711950549),(1792,38083524775852071021019158),(1793,9408979015305484943553),(1794,802216581217963555740656402436),(1795,1148550411634475201),(1796,1787969186388164626),(1797,9408979023553701093565),(1798,1013430876934627488),(1799,572024227247915055),(1800,76473450461726245536760008),(1801,9076811514592278274198),(1802,122609573044256),(1803,954875284611965093),(1804,1139543211977056432),(1805,1139534415213011092),(1806,1148553159809417339),(1807,544996034964398118),(1808,1148555359436914878),(1809,864796144500572213),(1810,1026930674324136021),(1811,9335174030110769184968),(1812,21104030033901640812679331024929366020),(1813,56630687899667),(1814,29139205799955),(1815,4058752127208774099017),(1816,495452590638293065),(1817,47832446959624),(1819,990910679572701236),(1821,139103322218702),(1822,8892344075504718618825),(1823,54432000286740),(1824,8855504620655411175476),(1825,29140346839060),(1827,4649011904371877331020),(1828,508962288800735305),(1829,1148538315932745878),(1830,1324114371378864147),(1831,16711950408),(1833,1076457079710187656),(1834,2292169807571923790407420531515447),(1835,139652338819167),(1836,1080989268317249641),(1837,1080917243191697440),(1839,9664471073),(1840,77077544414117043620905126),(1841,2535581007851702181247616450461702),(1842,53332421533776),(1843,508963937866604583),(1844,1139534415213011140),(1845,572025875844210733),(1846,1148544911525994674),(1847,1040455223679312073),(1848,55531981676597),(1849,572017629976780822),(1850,1035932929870848134),(1851,38386900045993434027507756),(1852,4464566973385440542788),(1853,46733271195701),(1856,10000326709),(1857,136905774383158),(1858,3763342978061292322820),(1859,564565947767651436612748869685),(1860,64685390401004481809137736),(1861,563012082741321796),(1862,5172633493308612027640250415694012),(1863,2656412220204165152772),(1865,2140065532221906542598),(1866,4169459613798484222000),(1867,1148550411634614487),(1868,68725987065921),(1869,131406606581964),(1871,572013781216305199),(1872,999917878961954963),(1873,77077913371533560258347208),(1876,69219305198682468769243342),(1877,4686022496006420889679),(1878,2039910),(1879,4685981958661636407358),(1880,1108012517094514823),(1881,1783478785128718412),(1882,9408979014206107541697),(1883,8389304373),(1884,9408965508355497320620),(1885,4685981960860726591535),(1886,6571810230749138825169523169632326),(1887,47832917008437),(1888,130857387729079),(1890,963883583378350217),(1891,2619698896935045136423),(1892,46732801130504),(1893,76472749431401102286930054),(1894,9408307908583805755447),(1895,572018181410316326),(1896,77078356133924276428005582),(1898,1040401338749927479),(1899,51682885427238),(1900,6530656369331193782345),(1902,572010484829003831),(1903,69825498677335),(1904,110621398517234025747955790),(1905,1148544913941913775),(1906,391851654649405462),(1907,47833453936695),(1908,1139534415213011077),(1910,53330676514864),(1911,436900846203641888),(1912,9408924967162288283820),(1913,116556286443604),(1914,53330676531248),(1916,68726725238869),(1917,135802303840308),(1918,1035941177416278183),(1920,34156250045217882449068076),(1921,69827377856572),(1923,4686036006804967137335),(1924,118209782268051),(1926,9408979010356273111092),(1927,4058752127208505663561),(1928,4685981954812607651913),(1929,46733808074805),(1930,34156176249234388490338350),(1931,8275532637152983517519089716764716),(1933,2089231806845364757556692634476548),(1934,2140070035821533782020),(1935,103907406004244),(1936,1823988087802454022),(1937,37783396429939893804277812),(1938,549493033964593171),(1939,68723436593188),(1940,572024229798355023),(1941,454910296508039221),(1942,4686022496006152257583),(1943,563005484866117705),(1944,572013783632502857),(1946,3837359658831538552840),(1947,69826370871355),(1948,68726725271643),(1949,77078356160951921304854741),(1950,68726724976693),(1951,139104060407869),(1952,4686036006805437251688),(1953,37783396483986388941447241),(1954,508942496182009901),(1956,508967238012370989),(1957,222105442885678),(1958,436895898267099168),(1959,47832446869511),(1960,3763397025106856566790),(1962,4612235519711716900941),(1963,1819524072808636460),(1964,468430990793383983),(1965,40135731363845),(1967,554003234286264358),(1968,9408911456361728368806),(1969,261234070107889670),(1970,468430992672546863),(1971,4169432579004164341805),(1972,91813382119477),(1973,30240126607365),(1974,30240126795781),(1975,508963938873499696),(1976,8412616123651780976745),(1977,15089900570890291265540),(1978,441403896880578610),(1979,69827377619015),(1980,572025877991931983),(1981,1148518522239320087),(1982,1085491219885859020),(1983,1026935627428962436),(1984,8892371100951109099721),(1985,68725584339004),(1986,563017030409134125),(1988,96768164552839),(1989,109960826716180),(1990,68726724984891),(1991,572024230267854903),(1992,69826370822199),(1993,109961968484372),(1994,563003285440184340),(1995,68725852823612),(1997,6752310062980900307046),(1998,9335137992517187469517),(1999,436896997912944672),(2000,53332488618049),(2001,4686036006802014248966),(2003,9076667379610442629286),(2004,117661972824128),(2005,68726725025851),(2006,4362510381),(2008,441397847553171511),(2009,9408852906269715611783),(2010,106115691372716),(2011,9076667379610442629270),(2012,562985691106353184),(2013,1112515566226948150),(2014,20605326119329653072569700807524859948),(2015,1148550411634647238),(2016,9408695262138332397718),(2017,13429788191944442880044),(2020,2028451434957481429006789376000004),(2021,29017724939481407440912404),(2022,468430990793498671),(2023,33249297426092628151705622),(2024,1010193228048634083570570797104),(2025,37480722248671019093499948),(2026,1148557008100139191),(2027,77078356079876674463203382),(2028,37783433377475084505653256),(2029,10810242428942808555524),(2030,1031448024424554697),(2031,32989308690452),(2032,8302034753247149416649),(2033,69822218338743175975985174),(2034,563017030140936269),(2035,1819489987813892140),(2036,44734867556757390949580852),(2039,9408852906269715112083),(2040,1008859098793811989),(2041,132506520928429),(2043,1139547609687924788),(2044,53332018855968),(2045,9113723013288842002484),(2046,69823768090473734640025733),(2047,123325043930958643830816800),(2048,4362256404),(2050,1139546510780276788),(2052,1819489987679658030),(2053,41543364900656515875497789603230171189),(2055,76170812890164860013027398),(2056,1139541013222342862),(2057,468430992873914404),(2058,10804707348),(2059,83023128199221),(2060,16174760113),(2061,279803768539697356875224891396),(2062,562985691710447648),(2063,3394583758416736583686),(2064,138544975421525),(2065,5704687637),(2066,2576175538829759720132764454305838),(2067,1324114369768120326),(2068,40135865565191),(2069,9076870067985174896847),(2070,382843355815747604),(2071,127006882062436),(2072,414377900197355575),(2074,972888033719779463),(2075,30226466255621552416792580),(2076,117106310848599),(2077,9335137994716411969740),(2078,4685981958111276572727),(2080,38388006891177951707627582),(2081,628941550151875798452420608206),(2082,4058752127208774164559),(2083,11006173193),(2084,4686036006804967399511),(2085,463922444504735799),(2086,4686022496006420889647),(2087,9408924972110761763009),(2088,136902620463176),(2089,1121519466880598216),(2090,255033179546539802133392449540),(2091,4686036001855554265096),(2092,4169459613796068098093),(2093,8993669139),(2094,743156068171702373),(2095,564564738657337360201624387716),(2096,110621398472192531379216462),(2097,459414994439020564),(2099,40134322061329),(2100,1148544913472446654),(2101,1787959289978093572),(2102,572025878663061566),(2103,4169432591651031146543),(2104,572024227046481959),(2105,279805884713302022934367354884),(2106,508966138500735024),(2107,631425893449107674697244876988),(2108,138001394286764),(2109,38387490413872933589409831),(2110,1085493418036633764),(2111,1139543212379906212),(2112,46733271146501),(2113,9408947495057036632279),(2114,563009331411722260),(2115,4685981960860726730799),(2116,4899381265),(2117,626473224678572536130041454665),(2119,1085498366711414960),(2120,77077839584549018143350918),(2121,16980295892),(2122,9335088446873300566118),(2123,135805055565988),(2124,4026966052),(2126,797199263834374224),(2127,37782363340203724858834988),(2128,1031432077814431796),(2129,98417969037364),(2131,2555799030972009993923365389565974),(2134,1035875748755873814),(2135,4888625283148014007216858866434224),(2136,1026867449788178452),(2137,12214525975),(2138,2039934),(2139,7121235893820764643381),(2142,88255274473445787856699396),(2146,1139543212245614756),(2147,132506252427473),(2149,292763115857379348),(2152,13490077833),(2154,16710942774),(2157,8855464099249048592480),(2160,1076464776828543126),(2162,3874271165776117669908),(2163,40136536653841),(2167,9076838540033634934916),(2169,1148557008704118973),(2173,109413219483783),(2175,1031444175731146949),(2176,53330676531260),(2177,4169459613797410512944),(2181,1040401338749952055),(2183,69825095983126),(2185,1139531116745236676),(2186,53332152868917),(2188,116011228913830),(2190,139101174472756),(2195,1139543212245672124),(2196,819734301918019593),(2197,9335043411976606220476),(2198,8892393615649570152624),(2203,4899127313),(2206,8486511133005321936967),(2207,14905541203348301398060),(2211,53331481927712),(2212,4685981958111276752969),(2214,14905478154053365456928),(2215,62128917159968),(2216,4169432591651232735311),(2219,110621398472192531379150926),(2220,88859885128365020432375862),(2221,53332421566496),(2222,106115624206369),(2223,51130982113313),(2224,1837530776884461600),(2225,572019281995980887),(2226,824228557643063383),(2228,34155475169369098644021280),(2230,802216581217963559589350285382),(2231,34155733477830425617817632),(2234,224853684822022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199433785530935 0xe6a229c6cd0da6 0x12b41e9842b06be 0x3ee06c80fa892f) (w 0xaa408644998eea 0x128433586cf0156 0x35405d849901f6 0x1dd448840ab88ae)) (q (w 0x19c2f680ab039e 0xfdc03b839d00a2 0x10ac285855d07a6 0x2ae2568a99024a) (w 0x1f9c0498a950fc5 0x1f942f580b51c9e 0x157428a83750bca 0x125c21584ad0a16))) (q (q (w 0xed2055c0ab0682 0xc0a06ac4ad07ee 0x4362f980fb85ce 0x35421083591b3d) (w 0xe8a0e7c077095a 0x28c80280bb0be2 0x1eec2f681cf08ae 0x128c0df80d9024a)) (q (w 0x2ac06a83590842 0x1f6a055c4ad0496 0x73e142911d112a 0x1dc1ac81bf08a6) (w 0x1b4a0dfc0ab095a 0x6fc06a850b039e 0x424c055c0770156 0x38f474d8ac281ab)))) (q (q (q (w 0xc9419586d9041e 0x4474488912b0d5a 0x6fe06a84b30a12 0x33f20e7c20f1585) (w 0x92c05a86d5021a 0x73c3da86af11e6 0x14241d78fe107f2 0x1edc0568f1f01aa)) (q (w 0x73c25981bf042a 0x3542848fe107f2 0x3542598509025a 0x3f746b4410d837e) (w 0x371c821412d8966 0xb9e25985090f16 0x1b3c57e81df16dd 0x83c0e785410d5a))) (q (q (w 0x4b41738e3d0286 0x2ac05a86d5021a 0x2ae0df80d50a12 0x2d6125835b2029) (w 0x3fa06ac1fb03cd 0x92c297810d86b6 0x4b62848e0d024a 0x2d477490170939)) (q (w 0x3834096855d07da 0x405205ac0ad0a12 0x11ec227835b0176 0x14241258e0d016a) (w 0x2d425a87e6816b 0x50e01787dc825b 0x1f6c05a84a7025a 0x19943378df8816b))))) (q (q (q (q (w 0xa1402d86cf1d92 0x10a41f682390f72 0x4b629780c30ac6 0x85409684dd2061) (w 0x4b605a878f07b2 0x49409d90670f71 0x2d605a80c3025a 0x51418e8bef180d)) (q (w 0x1f62096c3131ce2 0x1f6205ac0ab016a 0x3dc470c41bf8156 0xfdc51c83b51cb2) (w 0x29a0e7c44f094e 0x22fa054c9310152 0x384459641e78156 0x79c1078e190156))) (q (q (w 0xb9c81d821e85cf 0x2ac0f3820f1c32 0x75c42a41e7816a 0x79c0e7802f11e2) (w 0x2d405585c30b8a 0x12bc3f381cf837e 0x1a6c25a909283cf 0x21ca18ec1e705cf)) (q (w 0x215c2dd839d94e2 0x79c0df831d10f2 0x38ec46143af839e 0x75c713442188de) (w 0x16dc1ce41d78842 0x75c18e885710d6 0x6fc0e781e7075e 0x1f9a0dfc0ab016a)))) (q (q (q (w 0x12bc3f341cf85ce 0x35e20e7c1cf03af 0x142c2f286d3050a 0xb9e738857e83cf) (w 0xc763ec87e10626 0x2ac36989010b8e 0xce40df8895050a 0x79e0f387db016a)) (q (w 0x129c60e8d8b0769 0xe760ef818a8673 0x324c0ce806b0ca2 0xaa417f8e811efe) (w 0x2bec1fb8d691996 0x113c253867f0672 0x22143ee8e691dd2 0x73c0f38509005e))) (q (q (w 0x27720e7c0b50156 0x2b41da87a1050a 0x113c2538afb07ee 0xbc3ee80b51cd2) (w 0x1b3a0f3cdff0fce 0xed428182ff8d5a 0x137417f83b48673 0x30c44a828508ce)) (q (w 0xebe2f587e085ff 0x171c2bf80b505fe 0xa1423384dd0da6 0x30c232865d112a) (w 0x2d419c42ff837e 0x1b4a05ac895050a 0xa1405a850b075e 0x15cc18e40b5912a)))))) (q (q (q (q (q (w 0xc742be82fe863b 0x6fc05589d3016a 0x40aa05ac1e70fb6 0xbc3f341bf87e2) (w 0x15d4056810c83cf 0x142412581b1024a 0x272086c7db016a 0x3ba425387a11c6e)) (q (w 0x1994337810d1cd2 0x44743ed85091222 0x2f47c5409d816a 0x2b04092813b021b) (w 0x2d488e80ab013a 0x49408642ff87ee 0x142c1da82bd0362 0x27405a83f705fe))) (q (q (w 0x26ec0c5410d8156 0x2d34479831b00d6 0x2bdc33886af1852 0x4ec2ac85751222) (w 0x2d422e911d0362 0x2ae08680ab013a 0x424a05ac5f907f9 0x27604e845d0156)) (q (w 0x2ae6cb8b7109a1 0x6c63ee8279122d 0x3cac4e98b450259 0x8542b58c9d0626) (w 0x9e63258f50825b 0x452215ec64b1d09 0xbfe07185fb1f9e 0x160400b85cb1771)))) (q (q (q (w 0x2dfc367431b8b06 0x41c44c1431d8d9a 0x4dc5294339859a 0xebe412886110f6) (w 0x2d340a58bad1399 0xff61108af1139e 0x982210c90b14f5 0x148c1f244298c76)) (q (w 0x10821f2c1130c0a 0x10861108a5b1642 0x10ae2fd8f5f1149 0xdca229c56f1fe5) (w 0x4e1c583850026 0x1bca1b9c2c70669 0x2a0a237c0db01be 0x11bc5108ec90066))) (q (q (w 0x125e507871f0e52 0x12661668e6b227d 0x1f6a250cc6f100d 0x16b2251c7e909da) (w 0x2022268c5a92122 0x63a281c8071b9e 0x85424b450b86be 0x150601c8006892f)) (q (w 0x451c02c8b6717b9 0x20222acc10501fe 0x2c422bac09d003e 0x1722bfcce71602) (w 0x19422c0c0e90006 0x2ebc61345ed968e 0x1da41d683270516 0x1a7c09c8c610726))))) (q (q (q (q (w 0xabe67482ae8273 0x447446683d511d1 0xe4e08589d0864f 0x1f822f8c2250489) (w 0x14a42a645f396b6 0x19c412146659e9a 0x1b6672f87de8cd3 0x1b2a386c5b90131)) (q (w 0x2b9c3ec478b967a 0x1e860a781828f1f 0x14dc453866d1a45 0x2c6c70383cf076a) (w 0xf3e307862515e6 0x16a41a0815d144d 0x36d23dbc0e30b4e 0x3b9c12b87fb8682))) (q (q (w 0x38c3db8511057e 0x3052288c6830c1e 0x3b2c638426b84d6 0x1ff61b0844f171a) (w 0x3e3c400c3e71489 0x25ca43cc65b1402 0x71401348859156 0xbdc01882f11f5a)) (q (w 0x2ec14a810501fe 0x22de05e8bd0915f 0x844b7816b0851 0x5441108b23169a) (w 0x139427b90408853 0x22ee0a5818c9173 0x1f72461c1370fbd 0x23a63ed88df9b9e)))) (q (q (q (w 0x273a479c2211215 0x1dc3ed49058296 0x24864af87d8922f 0x25fa499c2810fcd) (w 0x273c087814b0ae2 0x115c56a8a5b12de 0x242c214800f01d6 0x1f9c4a387dd0d1a)) (q (w 0x10a611087e90502 0x2ad222cc459001d 0x38a2485c809005e 0x40249ac48900b2) (w 0x1db480f83fb1796 0x341c66c8445061a 0x171471f846308ce 0x7b41898fbc926f))) (q (q (w 0xa1c7b78c8907ce 0x432c3d68a150a52 0x26420981370a9e 0x1e6249cc5c50186) (w 0xa1438247999f2e 0x1c162768dc508ce 0x11fe0568a2308fd 0x4252495c3131255)) (q (w 0x16cc8a8493d8c6a 0x96e335825a929f 0x2a5a4aac6852105 0x1a0c69d495d8966) (w 0xece34283b292ff 0x8024ddc4ad1a09 0x317c6be420185ba 0x27160148dd485bb))))))) (q (q (q (q (q (q (w 0x3e9a4e6c6ab1a61 0x184c0bc49d18442 0x55e343815682f3 0x1c224fac0771a5d) (w 0x28404f47098c0e 0x2861fb8430813f 0x36ba0e3c1c70bc1 0x1a0c26844318c06)) (q (w 0x17862da899289a3 0x383a0bdcbad02f5 0x1b240c049938d3e 0xd361a683e48303) (w 0x18da1f2c5b91291 0x30454246378b9e 0x18e62b586388d93 0x19c458f90790cd1))) (q (q (w 0x16de2db908a942f 0x38b249fc0bd127d 0x371c1cd4a2781b6 0x10442c7439b895a) (w 0x1c9c06181469473 0x282c0d78caf13c6 0x14fc6e284ed075a 0x278a29fc5c31872)) (q (w 0x13b446a8dc5046a 0x161478942358626 0x11a606184690afa 0xda22c2c17304bd) (w 0x113c342853106e2 0x233a1b8c4a700ee 0x2ebc04148d5867e 0x86c0e688788107)))) (q (q (q (w 0x1ad2129c25304ae 0x1ad62a883dd1f2e 0x21e65fa898d0a51 0x18e464786f91275) (w 0x282e35a854c9277 0x17842238f730f5d 0x1786715834715d6 0x3f9406b83e3066d)) (q (w 0x41b468d8df51356 0xcde34f851d1a9e 0xb1c7c78f8504a5 0xd1c81342538d3e) (w 0x39c6d084911b96 0x38c887876d0e5a 0xd1c7ad8e8487c7 0x5411d4a458076))) (q (q (w 0x61a523c0bf0202 0x3f2252dc21102e6 0xefc1904a5f8cc2 0x10cc568432188ca) (w 0xb7c0a6818894ef 0x30d46d44a7b80ce 0x4545c04a838312 0x40a423786f301fe)) (q (w 0x2a5605e8dfa950b 0x2ec14a8391115d 0x1bfa1c8c129052b 0x10da457cc451702) (w 0x100c8b644378bfa 0xfec381876d0eba 0x288254bc05900aa 0x19740718a050b32))))) (q (q (q (q (w 0x2a660a08ce08b33 0x28d2558c0011f45 0x2ccc44488cf042e 0x3f6255ac69f1492) (w 0x24d634f8ae9126a 0x39dc7938ab10291 0x1c9c63c869f1492 0x251c3f48935075a)) (q (w 0x1f641f5862d117e 0x8341834ac18a42 0xafc20b87b90276 0x1f5c56089731e5a) (w 0x24d43ef8769162a 0x1b5424185211cae 0x1fa434f862d117e 0x24d63ec83eb128e))) (q (q (w 0x29246778ab11205 0x173c5af4ab18d3e 0x2ac659983eb1562 0x8f4318801d0715) (w 0x1be414b8cb1017e 0x292439c88cf07f6 0xe2c5f68ab48717 0xea488783e301c2)) (q (w 0x2ccc44484491562 0x1a7c1f5893511ba 0x251c45f87e90fb2 0xbc49e438b8c5a) (w 0x2a7a1f1c48314e2 0x97c13282bf0cea 0x1a2c0b98fe301b2 0x18c600c814887d7)))) (q (q (q (w 0xa3c10b8f270472 0x61249ac7210e6a 0x3b412f415582aa 0xa4c7a240ed82e2) (w 0xfc455c8588927b 0x1a245f8856f0c46 0xe408043f186be 0xb6c1834035806a)) (q (w 0xd8c0ba843c8b13 0x2a7e108818c887b 0xcb2558ccd719c9 0xb6c11f432d86be) (w 0x11ec4ab8242847f 0x6741138a8292af 0x62410181fb02b6 0x3aba0adc1730316))) (q (q (w 0x3d42541c91b1822 0x113c5584ab5839a 0x107e1dc841e9563 0x23d255cc1730315) (w 0x2e7a00dc01d0036 0x2b062e48c651e7a 0x123256ac28f1fbd 0x9fa247c48f07c2)) (q (w 0x6cc0c2427f8d0e 0x19454f4aeb84c2 0xb2430388e680cb 0x140588026953f) (w 0x9e340895e800b 0x2daa579ce2b07f5 0x1b7c46288dd1eca 0x2bf634f856b1516)))))) (q (q (q (q (q (w 0x20c219ec51d0679 0x16e42de88610052 0x1ea588c85f11de 0x44b4252407b87da) (w 0x2c6e0a58fb487db 0x357a590c6851c15 0x2e24365896f079a 0x18922f2c6ab0bca)) (q (w 0x17944b783b50c2e 0x164a59cc1ff0d0a 0x3240db89e193c2 0x14145bd881b1c46) (w 0x232426e85df0a6a 0x6de5ae8b391642 0x406447a827f1005 0x19540a0814f02fe))) (q (q (w 0xf3440d80c913c2 0x177c0db83b5190e 0x2c840ff88c909ba 0x2eca0bfcb5d1672) (w 0x15ac12c9013168a 0x1042f1905e836f 0xed429a8e4b1de2 0x1914006800911c2)) (q (w 0x3b616d80ec8013 0x10f212cc315113d 0x22ec0ce46458c1e 0xed245dc16d0086) (w 0x22432946258c4a 0x320412440898c2a 0x370c48e49e18606 0x292c2ef87f71202)))) (q (q (q (w 0x1ee03d83ec8fef 0x288c29a90111169 0x1e2a1f6ceb5139a 0xac46dc8a23092a) (w 0x113c355888b1faa 0xaa4805478b87da 0x1ed445a86cf07a6 0x380a154c6ab119a)) (q (w 0x386470b46cf92fe 0x19b480c858b1a8e 0x177c4808ccd04f6 0x1ed62978b3a84f7) (w 0x22d6410809d1fad 0x292e04e801f1009 0x206c04e801f100d 0x25fc71d8dcc9673))) (q (q (w 0x3c4a4bfc5310d0a 0x24042c882850616 0x406432845918186 0x171c79f8f2a9203) (w 0x20142c8822f101a 0xa7c5aa8648845f 0x2cee05e85918ba6 0x60459ed1271a8d)) (q (w 0x178c4a24b458822 0x14c47d98d828bc7 0xf6c2f049458d0a 0x191c64884870712) (w 0xf6e2b585bd068e 0x183c5ec89a503a9 0x86010806a83ab 0x17ba2f0c13b14c5))))) (q (q (q (q (w 0xed430e819d029e 0x1bac83486ed0d66 0x80c18145ef8ade 0x1acc30e819d13d2) (w 0x1b9a4d2c6eb0dda 0xfd44878621142e 0x129c1b489451f66 0x18862988685089e)) (q (w 0x243c23d8d3d1969 0x349c4bd83b4942f 0x3a042aa8a3e92f7 0x29f410180f1060e) (w 0x8a4113819d0dd6 0x39b42d5825f0ce2 0xb6c4bd868302e6 0x1ae0b6806a81e3))) (q (q (w 0x3df22aac8bb0309 0x268c1078bd914ba 0x17a432848bb8c1e 0x34451f442f885e) (w 0xfc48045e98452 0xb547da81bd0376 0x4ec21c8209060e 0x83c84487cf007f)) (q (w 0xc0c58d89ce8377 0x174a0dec20f1bb6 0x371a104c28509ba 0x12cc2b285610a02) (w 0x189a16ac95d0f2a 0x29f4376835f0ce2 0x1a1429882db049a 0x240be81848873)))) (q (q (q (w 0x14c4778820b0372 0x185c6bb8cff209e 0x26219820f0ca6 0x24e20dcc6ff1605) (w 0x3d343f28cd51a0e 0x1adc3ed87d90186 0x2412105c7d7026e 0x40842a842b38566)) (q (w 0x14063ec87e50826 0x2bc4159810f0639 0x201c04c8808863b 0x1f6c09b85008ac3) (w 0x82e3ef820b0fae 0x241218ec6ab0639 0x145435a8cf7050a 0x8843f484ed0a9a))) (q (q (w 0x1f5c18e87db0252 0x159614288b68a03 0x218c7a1885d021e 0x210442f883110c2) (w 0x1f54105831d0a02 0x14060d18f668417 0x2b1436982c117f1 0x187c189863d0b8e)) (q (w 0x13742948c8907ce 0x33545718551098a 0x4c420980991e9a 0x1f943f480850daa) (w 0x1f9427689f28c3f 0x82c3ed87d90c3e 0x6e2105c7df0fae 0x2a1438f41b996e2)))))))) (q (q (q (q (q (q (q (w 0xf84462461f941e 0x3d241e28ac51206 0xb1437885f90c7a 0x131428a82bf0582) (w 0x3554659849a8c4f 0x1a1437586ed0cde 0x6de5ba81b68ca3 0x1fa414b84ed1415)) (q (w 0x153414e86b49203 0x1c8c3cf490589da 0xc4c0db479f8292 0x171c1858af4836f) (w 0xecc2f283b49273 0x23c24aec68503fe 0x4dc4728f4d036e 0x265c4ae8853105e))) (q (q (w 0x1304105862d0d6e 0x24020dbc0990d22 0x432c82a48e59186 0x23960db88e49203) (w 0x30e477c89391019 0x16bc04c85291e5e 0x13b42a8854d07ba 0x24e408785f29273)) (q (w 0x153435a82850daa 0x1fa409b87d909da 0x1e0c78b86648be7 0x2f142d780990c5a) (w 0x13b42a8854d07ba 0x30449d87508ccb 0x29fc61c8ef90166 0xf7433288350a52)))) (q (q (q (w 0x16bc5e285510a9a 0x230c27680990c5a 0x239436a85f30fd2 0x2c2a060c20b036e) (w 0x178c6d5808d0a2a 0x2d740ff83b5079a 0xecc342821f1192 0x6de2de882e811b)) (q (w 0x21c6be808d10a6 0x2faa046c21f08be 0x6941e381c504e6 0x48c17882f7023e) (w 0x25dc14280ad136e 0x87c0f08129021e 0x275c123411f89da 0x36424f86770ce6))) (q (q (w 0x3214142873f154a 0x154428a83dd0d6a 0x2f242a685af178a 0x47c38c88c309da) (w 0x18b4342895d010e 0x1304046841103c2 0x18d2091c21f0d22 0xf220d2c073036e)) (q (w 0x84c26487050702 0xbd40f581c304a2 0xf74642873f058a 0x15342d78bc50aa2) (w 0x4dc0dbc4ed1792 0x694043811f0e32 0x78404684110246 0x1a4426080c1043e))))) (q (q (q (q (w 0x3dd2043c20b0c5a 0x21c3ed408d898e 0x3732043c7df0fae 0x3b441ec8b3b09ba) (w 0x40da060c6850a62 0x196c32f8a4919b2 0x42047c18239047a 0x1aec71f411f97c6)) (q (w 0x167a091ccd9086e 0x70c7ac83771322 0x427c78083bb0c7a 0x48c32484e50d76) (w 0x2f8c56a811f0542 0x30c06088291e86 0xe447d48823104a 0x2062060c085010e))) (q (q (w 0x20ec4c382bf117a 0x30475b8dcf105e 0x16c44c340c1810e 0x19f431e411f8fd2) (w 0x137405e85c70252 0x231c1ec85f90d9a 0x6963558ed1166e 0x43c43686ef0ea5)) (q (w 0x1e6a0d2c1a5102a 0x231c2fc8b73017a 0x6943f481e1966e 0x696042811f050a) (w 0x21ec18e81e11021 0x21408f8285034a 0x6c43f4411f8fc6 0x304043811f034b)))) (q (q (q (w 0x1f5408787e08183 0x407c77c83ba823f 0x78681481231cc6 0x3040f5c29d116d) (w 0x40a4091901e8183 0x1f5a105c4fb017a 0x3063ed87d90182 0x14c43f48b411b99)) (q (w 0x1f7404380c10d0a 0x38ec36942739b9e 0x24c218ec1ff0bce 0x185c1da819d04fa) (w 0x2cdc0ff87c3063a 0x1e7c4ec427d930e 0x9ce75b8272863b 0xb8c0ff8e3b04f5))) (q (q (w 0x9cc06080870fd2 0x21c14e88b7010f 0x3a4a043c7db11be 0x21c3eb40c1839a) (w 0x3f540958a02810f 0x21c3ea87df0fd2 0xb8e49487de84e7 0x80c1c9427384e6)) (q (w 0x5444b5816b031a 0x2bbc11f8aad01d6 0x5ae34282211bb6 0x408c27689370845) (w 0x1f8c3ef87d90fca 0xecc04387d502d6 0xdde13986910982 0x38fc2008bd30a95)))))) (q (q (q (q (q (w 0x8d46e880c30c92 0x427a11ac21509da 0xa8480f81e11302 0x225456a90290246) (w 0x78611a88611fe2 0x6c32e8c9d19b9 0x119c23184690b9e 0x13b406186fb1702)) (q (w 0x8540f088310fca 0x90c1428f8283c3 0xd2c1a28aaf0b2e 0x3e45ab83890682) (w 0x145449b80ad0166 0x13b420984231342 0x7843ec87df0fca 0xddc3f186910982))) (q (q (w 0xfa2059c08504e6 0x7863ea87e91642 0x4b43f4817f0fc1 0x1fa2096c5bd05d2) (w 0x7843f1812d12ba 0x178c406412d8fb2 0xffc328888f05b6 0x4ac62f8b990a2a)) (q (w 0x4b44948eb71e46 0x21c05986910982 0x1fa2059c7df0fb2 0x3adc36a8b7d130e) (w 0x44742db88b4825b 0x203c355898715be 0x14c4174816b102a 0x2f2c80f417f92aa)))) (q (q (q (w 0x49c07e81231c7e 0x2f402d88b709f6 0x5aa07ec8110f7a 0x3f4407412392aa) (w 0x4b42f0817f0246 0x187c44a40fd810a 0x4b68af84668247 0x9220b5c09d0fd1)) (q (w 0x38720bfcabb13ae 0xa1415686c1111e 0x82e10588b683c3 0x82c635816117d5) (w 0x22dc1528ba914d6 0x2f423386fb0782 0x49c3e5420b89f6 0x2f466d8f8b0416))) (q (q (w 0x3f40b58a430bc2 0x2cc04285310d0a 0x205207ec7d9010e 0x2c8413e416b8376) (w 0x6ec75b816a8377 0x82e04380b301fa 0x6ec1058a430fd1 0x6ee04380b301fa)) (q (w 0x2bdc73a80210305 0x52c2f0830313c2 0x21c107846b055a 0x840dd87d88043) (w 0x2cc29880fd1de2 0x2eaa010c7db010e 0x7ec74a89a90bf2 0x21e18081e90406))))) (q (q (q (q (w 0x2ce00d8f6b16ad 0x138427886bb15f1 0x6ee04c87dc81fb 0x3162010c02111d1) (w 0x9a43fa83891396 0x1f5a105c3470826 0x3f6c85e42359126 0x118c23284eb003a)) (q (w 0x9a609b82948487 0x1f5a139c27701fd 0x7cc78d42778722 0x440477689dd0582) (w 0x4dc7b68ae3042a 0x2b545f5908484fb 0x1a8c18e8f2686ef 0x31841bb80bf05a6))) (q (q (w 0x71449a874303f2 0x4dc7dc8eed05e2 0x13b435a4377852e 0x1f5216ecd7d05ba) (w 0xe063f4827707fa 0x1f7c1c9c1291209 0x3c3405343818702 0x17942b883b50a6a)) (q (w 0x29e34281ff138a 0x1f5a1d9c14b1281 0x6ec3ef89290702 0x841fe835c8703) (w 0xc2c33a86c28777 0x1fa21e3c5930b1a 0x171c1e343c983d6 0x18b41dd83c8878f)))) (q (q (q (w 0xf263eb82770702 0x9dc01080a70775 0x52c032800e879b 0x23cc5ac8ea1027a) (w 0x271c24f40658a62 0x494509843f017a 0xf243f28d1d1376 0x843428531095a)) (q (w 0x1aa409ec1bb0702 0x10440db87de8377 0x20520dbc8c303b2 0x23ba1c0c8631252) (w 0x1f540db85731252 0x27ec08241b78702 0xa1405683c985ee 0x764208810f12ee))) (q (q (w 0x1d5405388c3036e 0x8413b813d0376 0x13b44f68f94814f 0x29e05387d6836f) (w 0x11544848cfb048d 0x2c2c31585131b56 0x1a1420885e320fa 0x14c468e8433095a)) (q (w 0x1d544dd806503b2 0x84256813d04ee 0xe62032c0a7079a 0x237a053c9ef0616) (w 0x456a032c7db00ca 0x13f4047413d8262 0x97612e863a8377 0x2c9437481fb0739))))))) (q (q (q (q (q (q (w 0x1f521ccc6ab15be 0x271c56e42e385c6 0x4948118a870cde 0xd7429884ad1376) (w 0xb8c6e787dd0d0a 0x1a409f435d8042 0xbe634382f90732 0x164c2e389b70fd1)) (q (w 0x26f40a084670616 0x3adc43143998946 0xd7481182f90732 0x366a17cc02100ca) (w 0x2c947468ad3050a 0xb6c34386ab1116 0x3adc49f886c8733 0xbe43ef90230732))) (q (q (w 0x10e217cc35d00ca 0x8417c824d06b2 0x93646f835d00ca 0x1ef217cd11d20ed) (w 0xd6625189b91252 0x22dc37d8285078d 0xd6405e886309f6 0x1f9420882f9124a)) (q (w 0xd66032824d0042 0xc9c46689550a1d 0x19640568f9486bb 0x267c40686bd130a) (w 0x1f941c0892909da 0xd641ae87df049a 0x217a1acc065049a 0xd642dc88871252)))) (q (q (q (w 0x31747ca43598fca 0x2b425187e9023e 0x12ac2ff8a80823f 0x217427d88b7054a) (w 0x92408f885f10c6 0x43c0a8815d145e 0x376c1fe823f04c2 0xd6412582db0442)) (q (w 0x1a14032824d0fca 0x21d4462886c823f 0xbec37685f903c2 0x162c7f780930cd2) (w 0xf541e8834101de 0x15740c78add09ba 0x19bc6aa8439076a 0x2a1c4c58dc70cda))) (q (q (w 0x12b41dd89551376 0x84342811f0a62 0x1f6c46f8065049a 0x8e447c80fe823f) (w 0x2b541508d32831f 0x453a0f0c9dd11ea 0x18c0be424d8256 0x83c100818d030a)) (q (w 0x494061818e82fb 0xb6c1f48307050a 0x19408f820f05c6 0x237c15d8008831f) (w 0x18b40108375031e 0x263ed8065023e 0x83c1818c8102f9 0x5f61ba862d02a6))))) (q (q (q (q (w 0x185c3298ac30839 0x5f40c7ca9313d2 0x19408f8009041e 0x8d43ea40098042) (w 0x1960b989b28043 0x843eb80090d06 0x47e13987388043 0x3a0bed0e50485)) (q (w 0x2b1c63d845719d6 0x12b4737835f0a16 0x1e54103842e8403 0x16a433686e702ae) (w 0x8d6307868302e6 0x2624101814d0309 0x19d400788a10c3a 0x39b40768f092232))) (q (q (w 0x243ea82db02e6 0x17e476c42438042 0xbee8798ded0606 0x2de05b84452161) (w 0xc1e059841320e5 0x2b7c4c1864b016e 0x17142ca82fb057e 0x2401082430fd2)) (q (w 0x6da05bc7d90fca 0x145404382850186 0x104c2a881250846 0xc1a043c4ed0b8a) (w 0x260c32580c31702 0xafc04341b78b8a 0x840048595036e 0x2dc12187e509da)))) (q (q (q (w 0x39b2043c7df0fb2 0xd7c3ea80b79bd2 0x24a40048021010e 0xac44c440878fbe) (w 0x39b42d591190cea 0x34a20dbc2db02e6 0x1342684087810e 0x5cc16d825f016e)) (q (w 0x62a05bce6d0cea 0x3adc04342438406 0x1a7428a8d22810f 0x1fa427686bd0a96) (w 0x193425c83ff0b8e 0x83c30787df17b2 0x21e0108009010e 0xac6736867114f9))) (q (q (w 0x1b4c4e485c705cd 0x27347eb83970742 0x1b546ca90f31c76 0x22ec6f9853105d2) (w 0x8404388df0562 0x30ac2e042e78012 0x2d4c37b84030e56 0x119462584451c92)) (q (w 0x20ec10a86ef10da 0x740968f6c85f7 0x40a417d85730246 0x1ffc47a887b1076) (w 0x14c4173809d1d6e 0x8042ca86831176 0x24010808711be 0x1f541fe87e88043)))))) (q (q (q (q (q (w 0x59441040878042 0x207a091c3931032 0x7ac412412d83d6 0x1f54015812d0246) (w 0xae04380210012 0x163c2e3830b1119 0x48e2b784110b1a 0x1014207887918bd)) (q (w 0x1284091899f0aa2 0x2044401880b026e 0x29ec007412d8d6e 0x5cc78488f31b52) (w 0x21c015812d0442 0xae24180210012 0x21e0ff85e50c49 0x275c0ce82230489))) (q (q (w 0x15bc66f8411185e 0x3e84200853e825b 0x128409189c9101a 0x48e401880b100a) (w 0x3c0a88aeb139d 0x8840b98f0911e6 0x388415f8ddc82cb 0x2fcc3368c5f0a2a)) (q (w 0x200c4058123026e 0x183c04387e902ca 0x8400486830056 0x34a4015c7df1252) (w 0x4c414e82dc810f 0x59659885608247 0x30bc68f84590339 0x337c2088527065e)))) (q (q (q (w 0x7fe32286830ade 0x21c01581230fb9 0x39b2015c7df0fae 0x24a43ea40878442) (w 0x24010802b010e 0xf4c72082488057 0x10442c6858f13ae 0xac3ef40878ade)) (q (w 0xac4bf87e88057 0x7ac3eb41238012 0x48e6e787dd0246 0x4b634181ff0259) (w 0x278418480ad1f25 0x26944478203055a 0x237c2f085310402 0x1a0c010802b0246))) (q (q (w 0x153a004c7db0012 0x453c8b484050a36 0x18c2010c131027a 0x3eac7938ad50b92) (w 0x3ee40f687270e7e 0xa5c09b8eed19e2 0x1cb472686f88057 0x34847598cd48247)) (q (w 0x4f61e98d728263 0x65c17090e11d71 0x2eac08b825a83ff 0x19c40ff825f1226) (w 0x7fe2808ba0822f 0x106a100cb850339 0x88c4e1425ba0ea 0xb86835873885bb))))) (q (q (q (q (w 0x183c4d187b10769 0x127c06c8d9885cf 0x2422786850ca2 0x326c4808d1485f7) (w 0x45ba184c137042a 0xa1436985c7086e 0x1374262862705e2 0x1aac35b8cd50aa2)) (q (w 0x2d9c10e432f8826 0x3f9c39c86ff0e5a 0xb1437885f91e92 0x1cf210ec2bf0582) (w 0x161c37f81ed04da 0x8745b891011dea 0xcbc3cb805500b2 0x2422786850826))) (q (q (w 0x2f5a136c1370d56 0x1437f432f80b6 0x3a541d882eb1fce 0x2b8c15f86ed0bf2) (w 0x335428a82150372 0x13d43f442eb826e 0xd142b5916c86b3 0x3f9c294875b19b2)) (q (w 0x17e431e8f49078a 0x131436a82bf0dda 0x7b4652435d8a2a 0x4dc5b88ef50dfe) (w 0x45b21c0c05900aa 0x3f9c2e483e10eb6 0x34844d6863d0a52 0x1bb443a869d0bf2)))) (q (q (q (w 0xe0415f835d0dd6 0x14543cb87d504da 0x27cc2098cd5098a 0x1a14241845d0daa) (w 0x4dc0428009089e 0x1f5c3ef87d90fca 0x2c9c3fe849a86bb 0x12a42278685171a)) (q (w 0x1f8c14b827c8703 0x32ac14d43938fd2 0x113c63a847918fe 0xa6e1da83250952) (w 0xe043ea83930fc9 0xa6c3eb87df0012 0xd745c5838112aa 0x9a41fe435d8012))) (q (q (w 0x172454b426986ba 0x14a40588437068a 0x1fa414b8d210f5a 0x104c26287970fc6) (w 0x117436a8cd51342 0x120c004844f0d0a 0x2c7a1c9c7d9026e 0x8844798cf7121e)) (q (w 0x9a43f280090726 0x1f62134c08506ba 0x1f9409b851519aa 0x9a63eb87df04d2) (w 0x2e2c4aa82770535 0x9a600482690702 0x1ad213bc6851e75 0xd7614e8e9909ea))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c00b8005065d 0xc2200bc4011912 0x4dc7b689dd050e 0x1fa413b80088613) (w 0x12c252439384d2 0x4dc1ae43979dfa 0xe4e3ef839306bb 0x3f21cccb231759)) (q (w 0x31da07ec9dd15aa 0xe7610181fb111e 0xdbe1b78efd21f5 0xdbc25283971f11) (w 0x3a5421d80b48743 0x1040c581e9041a 0xd9c252804b008e 0x214004844f0d0a))) (q (q (w 0x376c5a6823e816b 0x2c143eb423f8442 0x9a40048a2901b2 0x22640b0856886cf) (w 0xec6414881510ea 0x2a5c12386a11381 0x312404882250822 0xec462787bb01de)) (q (w 0xe141c3840d00aa 0x295418580d908ba 0x113c253847b09ba 0x1f943ec80850732) (w 0xfd44b48367121e 0x25147d983690682 0x1a141348a29094e 0x1fa21b3c009089e)))) (q (q (q (w 0x28dc3ea43999906 0x25c45a489428763 0x1f8c56081ff02c6 0x28840e482150826) (w 0xec41cc4163810a 0x1294052822c8733 0x15c416b83f50cf2 0x1aac75a8b6512d2)) (q (w 0xe643f4844f0d0a 0x2682052c00906ce 0x3dc07a8e4301fa 0xd0475e83890c86) (w 0x36423784a50eae 0x24227845d0d0a 0x22ca07ec0b30826 0x1b543f180fd02c6))) (q (q (w 0x1f7c1b3808505d2 0x1f643f280a50faa 0x194417d8b7c814b 0x2436a80a5094e) (w 0x3f543f440a586ce 0x3f450887de81fb 0x98a07ec367014a 0x3f208bc685022e)) (q (w 0x3b408b80eb06e2 0xd9c00480a505b6 0xabc2398896814b 0x1a1417c8c831b9a) (w 0xd9c05287e9089e 0x24bc3f040ed8012 0x91414281410822 0x3f60668225121a))))) (q (q (q (q (w 0xe741b783a117cd 0x45e004844f0d0a 0xfd4156888f1755 0x544252824918d2) (w 0x2d400780ef019e 0x113c34280fd022e 0xd9c0528621010a 0x18843ef80ed0012)) (q (w 0x2d60048367014a 0x1f92076c685047d 0xd9c05280ed016a 0x36468940a58fb2) (w 0x2ef403b87df016b 0x3b600480a50d0a 0x238435885710749 0x3b463a829b008a))) (q (q (w 0x2e2c1c08d410936 0x1a1405280770952 0x6e2052c009089e 0x104c09b8d97043a) (w 0x1a143ea87d70166 0x2edc3ec86ab0b2a 0x3b605287e50012 0x1f7a077c2951005)) (q (w 0x2a740c840ed81da 0x16434e82d3000a 0x1e5c71081ed00aa 0x4dc15f8eed1f72) (w 0x200c2098d3f052e 0x1b544088805102a 0x2940048bb7089e 0xbaa002c0ed0d0a)))) (q (q (q (w 0x3f605981371b2e 0x2dc44c1864b060d 0x3f607e87d6822f 0x348416080171205) (w 0xa5c0e281a10f32 0xebc09b8b191a7e 0x1a1407e882510f6 0x2a7200bc009089e)) (q (w 0x3ee4710889d0d3a 0x277c09b82bf017e 0x206458c8d3f052e 0x1400b88371076) (w 0x3b40528009176e 0x6d40c240058fbe 0x8ac0ce814f0b1a 0x1874372800f1a12))) (q (q (w 0x57425285a906d6 0x1a14459898301b2 0x15bc0048dd7089e 0x15bc45385ef057e) (w 0x1a1400287931cb2 0x1600480a5176e 0x29400486cf0fd1 0x163ef80051422)) (q (w 0x157200bc12901dd 0x25ec2838cb90796 0x29cc3ea88b3057e 0x364052844f094e) (w 0x1600480051452 0x12947e0836b1245 0x3b60b98685175a 0x140b986851365)))))) (q (q (q (q (q (w 0xe1a077c7d7014a 0x1b6408140fd87f6 0x5340c180511946 0x187406c89890406) (w 0x3c247b0825f0cea 0x3bc16d8e6d01da 0x140528173089e 0x1943eb40ed8012)) (q (w 0x29400280ed0562 0x9b43ea40058d0a 0x2945db87df0fb2 0x3b63eb87e50012) (w 0x1f643f2835913e5 0x345c2b440ef8fbe 0x2945db80ee829b 0x3b607687d70012))) (q (q (w 0x1b3c2098c0d0fd1 0x2edc3ec8009014a 0x3b43ef8009014a 0x29cc50b40ed8fca) (w 0x3be22784a71f66 0x34241128eb1001d 0x229c2c790ff0d62 0x39646eb84110ade)) (q (w 0x1421080ef01da 0x113c34280a5176e 0xe4c3eb40058012 0x2413b81fc814b) (w 0x2882076c7df000a 0x134c60b40ef96ce 0x2384487838f044a 0x31d46a0849b0ae2)))) (q (q (q (w 0x113c34284a90052 0xe5c0c1416384ee 0x3c373805f0c2a 0x90409f80cf0ce2) (w 0x52c565890d13c2 0x2941078c3b055a 0x140b1844f0d0a 0x1f5a02fc00901da)) (q (w 0x9dc1e787e906ba 0x1f7c004800500be 0x296790853a80bf 0x15bc66f816f0401) (w 0x406404440ed984a 0x251430a86e70d66 0x1a142538077089e 0x24002805f1d2e))) (q (q (w 0x17e5e18b9e800b 0x396a044cd970149 0x1f5c0b1c7df1186 0x64600285310a2a) (w 0xed40c88c870fd1 0x2400285370a6a 0xfb42b882a88323 0x1a14643850d0d9e)) (q (w 0x240c887e9089e 0x1429b8535076a 0x89c3d98e608323 0x124c24a8d910cea) (w 0x14d41da850d05a2 0x17a46c841ed8a6e 0x5cc0f68d0d175a 0x14343c582d104d2))))) (q (q (q (q (w 0x14c4004844f190e 0x1429b8535076a 0x58a0c8c1910fd2 0xed464385310a2a) (w 0x2400285370a6a 0x14d41da83270fae 0x6443f480050a6e 0x14c41ae87de82c7)) (q (w 0x6460b187d7000a 0x14c43ef8a1102c5 0x49463141ed800a 0x1f940958cd483fb) (w 0x2a4a100c0050a2a 0x58c28a820103fa 0x58e0f68191000a 0x1f6400285310fbe))) (q (q (w 0x2b44a981048323 0x153c26e83ff0902 0xc9425485150a9a 0x1429b8535076a) (w 0x1f7c09581910012 0x3352002c0050a62 0x143f5419198aa 0x26f40d585d283db)) (q (w 0x193c00080c913c6 0x315c3928ff90a8a 0x146428f8f4d0ed2 0x1f643ed8a0703da) (w 0xb3451886e28193 0x119c4f182588357 0x17ec08b41fd9706 0x1b8a100cf910596)))) (q (q (q (w 0x32210ec6dd13b6 0x15bc24540c98256 0x15c404f42278bbe 0x34e45c68cf5076a) (w 0x405c74080d11562 0xc5418e409f889e 0x8ae5368e2281a3 0x3e741fb87b50769)) (q (w 0x8fe0f78640845b 0x9661a2834b1435 0x434212fc01d0645 0x5cc131c15b1e12) (w 0xfec5b3810284d3 0x27400f881284db 0x14ac2978ea884ef 0x3c6d181548537))) (q (q (w 0x169478485a906ca 0x1a342b781730f56 0x3c240b98cd082ab 0xabe1a285248553) (w 0x74a158c4fb0fb5 0x72e16681cb1cce 0x74e14782a10e71 0xb1c6b780df0371)) (q (w 0xb463648c088373 0xaa216bc03b0711 0x129c2278ca301d6 0x30146c640eb8d1a) (w 0x19e0078067031a 0x129c284829b0459 0x386463889f48537 0x31f2154c4ad07ee))))))) (q (q (q (q (q (q (w 0xd7c7fe41098212 0xbae34c8b9e85b7 0x3f217ccd2b0fcd 0x28d46e9821904be) (w 0x3f627e876d0eb2 0x2fc4ee8ad5059d 0x1d3c599888919de 0x2ccc467425f8e96)) (q (w 0x3aca17dc5211112 0xeb2183c5471c12 0x277407391751a6e 0x854853431d81c6) (w 0x56a191c2a101c6 0x56e736822921a2 0x342192ca59193d 0x2d8c795823d035a))) (q (q (w 0x32da068c297210a 0x9dc41343278052 0x80c2fa435990fe 0x1f921aec18d0b1a) (w 0x1f7c3f58ead0f1e 0xd9e3f382f90fba 0x20aa17fc5bb05fd 0xbe43ee436f80f2)) (q (w 0xd9c49387e686e3 0x205425888d286cf 0xd9c1b887e7222a 0x9c849884a8703) (w 0xe3e3f38d7d05f2 0x37467686f91ffd 0x1f6a06ed14f01c2 0xe3c1c04393804e)))) (q (q (q (w 0x205a1c0c37106ce 0x249c27a9115147a 0x4ac1b883810fce 0x1f9c52083928703) (w 0x1f7c1c0837106ce 0x35f46ff8b3886cf 0x1f9c1b387e906e2 0x2c121c0c9330762)) (q (w 0xbe61c082f906b6 0x1f9c57f8aab0fb5 0xbe61b382f906e2 0x18688980610769) (w 0xd9e20981371299 0x412a1c0cd7d0fb5 0x207c41188030a3a 0x9bc83d8da0871f))) (q (q (w 0x32ec40d426f8a3a 0x45721c9c1e31032 0xe5e75f88a3057e 0xdc41cb842d0fbd) (w 0xa043ea82f9041e 0xdc44cc838f0fce 0x18b41c987e70502 0x1f9a1c7c7e705f2)) (q (w 0xe3e468838f216a 0xbe410790b70fa9 0x1f5c3f3828106e2 0x38c58242f9871e) (w 0xa043ea82f906e2 0x30c06842f98fce 0x20f4014886e81a3 0x7342d04371924e))))) (q (q (q (q (w 0x199c238869a839b 0xb34699438f8d2a 0x1be416b82548727 0xb3439c8b6707f6) (w 0x8541008413022e 0x2cc100839285af 0x1562059c7e5022e 0x22fc05943938256)) (q (w 0x8541ba823b0352 0x140416b40b385f2 0xb5e05880bf0826 0xbe405987e50b8a) (w 0x3ba059c7df0fd6 0xce40e980ef9ea2 0x1f921cbc69f051e 0x2cc2e1839305ae))) (q (q (w 0x71474a42d785f2 0x104c08b81ff1462 0x2cc2e182d710fa 0x3bc39c41ff85f2) (w 0x3aec2e588ca81df 0x6ac5ca84cd1ede 0x6a414680ef110a 0x312c0d4839705af)) (q (w 0x85483190290476 0x2ec1cbc2f90b86 0x2cc0ff886110ca 0x6468a381908167) (w 0x72e10a8a310395 0x3ba059c0b31af1 0x71416081ff9b2e 0xbdc4b882f10342)))) (q (q (q (w 0x2e5413c43999eda 0x4dc163898f12fa 0x365c57180ee873b 0xa4c143839d10fa) (w 0xe6609b8f6d0732 0x232a1d0c9f70471 0x399c2668f6f081a 0x3d444428b950356)) (q (w 0x192c49e83a1050e 0x35b46b8898f06e6 0x218443285c5058e 0x2cc17c82150732) (w 0x17ec8448bde8167 0x16f413884130402 0x1fac3f282f9042a 0x9f465f887c8403))) (q (q (w 0x2c46cb86ff2012 0xc2464d8137017e 0x1a3a100c2150402 0x640588c9f035a) (w 0xbe410a89710472 0x15ac352844a835b 0x18fc56289031896 0x2f7c0fb8403081a)) (q (w 0x1d0439c8b732112 0x8542de82710dfa 0x28dc17c85fb1f22 0x85413887390c32) (w 0x17ec7c885bd16e6 0x68c82c427d85f2 0xc246ef827c8613 0x17ec1388f91035a)))))) (q (q (q (q (q (w 0x854100886110ca 0x2ce17c80b30b7a 0x4041c4803501d1 0x86450083fb0a3a) (w 0x6b638a84130472 0x2d5c09a81f71fa1 0x6b405883fb1e6a 0x1d0449687f10ed2)) (q (w 0x1cf439f86fd119e 0x7dc32141ad8e72 0xd5c003857d1a96 0x1bdc3b087430826) (w 0x20541f588748403 0x9c617c83e30a3a 0x8dc00c82011285 0x1132100c2390162))) (q (q (w 0x1c7c2b686631cca 0x39943a343738292 0x15e4321866303ee 0xe46a5830f0afa) (w 0x80402a8b570712 0x8e400c80b106e6 0x1a9c10b8e7b046e 0x1b7201cc413035a)) (q (w 0x97a100c6010a3e 0x3c441388cd309e2 0x1a9c10080390a3a 0xeb201cc413035a) (w 0x64381894315ae 0x97e11c80b1046e 0x1545ab857d1fa5 0x196c34f823704be)))) (q (q (q (w 0x3cb421285190a3e 0xbe401c86031762 0x2d2484c40398826 0x64201cc4130072) (w 0x2d5a0c8c73d0256 0x6421ccc059003a 0x104c01c8501051a 0x1d7c1ab43a58c06)) (q (w 0x1c5c0a483c10e3e 0x2b5c2be84d4875f 0x196c11d8399075e 0x2ec479685190a3e) (w 0x104c28082710322 0x9c617c826b084a 0x1a7c4738f2d119d 0x14041d2826b04e2))) (q (q (w 0xe605d84130072 0x9c611d81411931 0xe605980390fc9 0x20940aac15509ad) (w 0x17140428e590f26 0xbe4059803906ea 0x1d941df83568073 0x335459a8a150a3e)) (q (w 0x4dc20989f306ce 0x32f428a879686cf 0xd9e1b387e48733 0xe41b385c50fc9) (w 0xe2201cc7eb05f2 0x97a1b3c34b00aa 0x85c5348f290a32 0x3d2427181ad0d4e))))) (q (q (q (q (w 0x16f420983670bf6 0x9ac0c841ad85f2 0x17ec2718f49035a 0x1f9417c85bd0826) (w 0x10941e28a148323 0xbe42fd89f319aa 0x1fac0c887e5026e 0xe63ef80b30072)) (q (w 0x2ce05d902d1e25 0x4e1ab80130ecd 0xbe400480050285 0x41402c80dc8323) (w 0x1fa206ec0bb1a26 0x1f720c8c0390322 0xd6c07f80b1060e 0x6446908cd51342))) (q (q (w 0x6b617c8039000a 0x45c0718dd100bd 0x4dc20985c5042a 0xc7202fc2f90d32) (w 0x293427084f10646 0x1f743ea805f0a8e 0x1436a81ad026e 0x17e0c882f90072)) (q (w 0xbe408bc0050fb9 0x1f8c05b87d6835b 0xe400281ad0056 0x17c17c819106ea) (w 0x4dc48f82ea8057 0x39c6b28ca70a8e 0x2c40e48e85148a 0x38c75f8255017e)))) (q (q (q (w 0x1f9202fc21520c6 0x18d443a402b8056 0x1406e87dc81cf 0x37609582f90072) (w 0x37442a802f10f5 0xbe401c80050012 0x4c407b8ca681bb 0xe2428b8af30416)) (q (w 0xbe42de84131b82 0x146c04540f7868e 0x1f7407b87e48263 0xac01c800501ba) (w 0x3f2015c7df05f2 0x1fa201ccc6709d2 0x3eea06ec4a7021a 0x2eb440a40f78d12))) (q (q (w 0x3fc0568e1b0666 0x339429780d9076a 0x3f62538a7506d2 0x3c240bd8d670305) (w 0x1f3c5398173041a 0xc2c7348875102a 0x241c1c4838500a2 0x37407b80fd0682)) (q (w 0x113c25382f90b8a 0x7c05087bc821b 0x1c40bd40a1894e 0x4ec075807d1e12) (w 0x20543e7836b02e6 0x34e41da80a110ea 0x3f468880d91c26 0xffc20b80dd01ee)))))))) (q (q (q (q (q (q (w 0x113c2538375021a 0x3db40dc87ea80e3 0xdac82d407d8fae 0x15402c87e3000e) (w 0x3ba4056810501fe 0x3dc07e87e91c36 0x1f5a038c07100fa 0xc2c55e407d81ba)) (q (w 0x1f43f48e690142 0x4a417c85c50fae 0x1c601580710056 0x30c24b83971129) (w 0x27459c882b00fb 0x1f442540dd8a86 0x150c7b680dd1106 0xac00f87d480fb))) (q (q (w 0x1984106827081d7 0x1bbc83384650f9e 0x212c0b981550186 0x1f5c0758875102a) (w 0x1c4015837500fa 0x6c059407d852a 0xac3f48b3901ba 0x1fbc0df83b481bb)) (q (w 0x2ca075c56f0152 0x164207ec01f1392 0xf64297856309ba 0x122c05485eb076a) (w 0x203c07e856f01d6 0xdd459c801f0186 0x1f5c3f480f7024a 0x1f4094802b01ba)))) (q (q (q (w 0x2e5c2c5407180e2 0x1f6345856f1686 0x2072038c0710fb9 0xf847e540a98aea) (w 0x2ec15187ac81bb 0x2ebc7b788ca81d7 0x410421888cf11ba 0x319c56a85cf09d2)) (q (w 0x3f634f80bb16be 0xbe42e2869f1492 0x4363f58543146e 0x277481482a101dd) (w 0x3ac094810c82ab 0x3ddc6d988dc81d7 0x1d6c31b86330e7e 0x294c5ff899312b2))) (q (q (w 0x292414b8b151962 0x3ac015410d8d3e 0x2b54170407180e2 0x1c04889fe81d7) (w 0x9f402a80590fd2 0x2ec14a8d11020a 0x2b470d87e88123 0x171404883090f5a)) (q (w 0x246a048c5fb05f2 0x2214201840d171e 0x5ee2e284e31156 0x2f7c749837d0b45) (w 0xa347a58295014a 0x17143d690670bf6 0xc2417c810500aa 0x2443ed80c30f5a))))) (q (q (q (q (w 0xbe42e2854302f6 0x2b8411e40918bf6 0x2ec0c8c2f91c86 0x17ec17c85c50612) (w 0xac04887dc8373 0x1a3404f409180e2 0x2842848ee91006 0x129c22787e915f6)) (q (w 0x28659c884a813f 0x6fe73d8d330479 0x9ac324840317bd 0xc5418981bf022a) (w 0x9f404f80a10166 0x16542e290890252 0xbe42a1817b0bf6 0x3abc35282ae813f))) (q (q (w 0x5ee2fd82c71f1e 0x6fe2ce8ec70b3d 0x195c11c82ed1149 0x5ee0bd81bf0cbe) (w 0x30c3f48e1b0fb5 0x27e0dc809f015a 0x1e342e2817b0439 0x17ec17c8f370e7a)) (q (w 0xd2c5c98e0482f7 0x2fc05880f90dfe 0x1cf43ad817b0186 0x17ec17c8f370b8a) (w 0xac04f87dc82f7 0x2162048c09100e2 0xc240c8409f8152 0x30c70d884c8153)))) (q (q (q (w 0x7c40b4191815a 0x2443f541b9813a 0x138c1be8fcc8123 0x1eb414b827d119e) (w 0x35642e28ad5020a 0x72617c869f1492 0x9640898a970711 0x1a7c7aa8cc31196)) (q (w 0x17142fd8f410b92 0x82e05880c305f2 0xd2c1be80070205 0xa3c46784e31f9a) (w 0x43413e820b1f2e 0x72406180bf0162 0x29246618d590b8a 0x3f2086c2f90d3e))) (q (q (w 0x171434f8a4904fa 0x2a7c0bd41c985f2 0x724086869f1492 0xac04885430fd6) (w 0x17ec054407180e2 0x27c70d80a08123 0x1c60d680708153 0xdd417c838b0fd5)) (q (w 0xcfc7e688ce821b 0x1c20bdcad51ab2 0xe54702410d821a 0x43481c8008835b) (w 0x1ef20e4c2f900e2 0x42243e5420ba112 0x2410580f1043b 0x16243ea425985f2)))))) (q (q (q (q (q (w 0x418c12c813b041a 0xae015810d00e2 0x9664078ce11019 0x97e3e590e71045) (w 0x9c640190e70f79 0x105c55e830b00f9 0x1f2203ec7bf1042 0x439c11e85c71532)) (q (w 0x171403e8297210a 0x7bc306407d85f2 0x241c572863d0686 0x319484287bf082e) (w 0x97c138807d0b92 0xbe48318ad50b8a 0x17240a0825880fb 0xa5c842823d0b8e))) (q (q (w 0x8143d0425f9006 0x340bb84511312 0x1344771861b1d8a 0x15bc6eb8b431b76) (w 0x8e2006c1730d06 0x42143eb41778d7e 0x97c00687e10b92 0x418c015807d0fc6)) (q (w 0x1b54038848306ea 0x72417c810d0012 0x5c401400d8176 0xae07a81ac802f) (w 0x197c2e48cd90071 0x26405d8a3502ee 0xa8c17c83470b8a 0x1f9400681c900e2)))) (q (q (q (w 0x30c70d8846801b 0x3f344734039815a 0x2ba419f8a8b1206 0xd1c2de834d1e62) (w 0x2ec038c2f915aa 0x3ba45d688b080fb 0x22140df40f58d1a 0x4362fd865b0cbe)) (q (w 0xe620d6c3930fbd 0x6b20dfc135082a 0x32441f41ad8176 0x4120e4c2f91082) (w 0x1f5209ac05b026a 0x73c3f44205835a 0x3433f87e884bf 0x6c60d8885884e3))) (q (q (w 0xb1c6b782850741 0x85412f87d704e2 0x6c600682050362 0x20842338e711885) (w 0x1ee2138c0a11336 0x439c0ae81850422 0xdd483f827112b6 0x2774142825f042a)) (q (w 0x612138c8f50282 0x256c3e7815d0422 0x9c44258829080e 0x97c10a88f50282) (w 0x340d887e31be2 0x332c00b41b1840a 0x5e25385090416 0x137448e89c908cd))))) (q (q (w 0x5c40380c3045e 0x6c44048815101e 0x6c60068375040a 0x217c43b816310a5) (w 0x9c60f682f88417 0x1440b427d8fba 0x6c413e42959012 0xabe01187d68363)) (w 0x3940a08a5b0f71 0x14402a8059000e 0x92c09a810501fe 0x26b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114521721),(3,3173083187703512612868),(4,17114497145),(6,16106725429),(9,2109623164542644893753822012416018),(11,5132046384832818583192523225088053),(13,37936842579973),(15,139103321989303),(16,508960090045816887),(17,1085494518219284663),(19,136903493492919),(20,132506520821961),(21,2109618213084866758569318961815556),(22,990910679572586548),(23,139102516093015),(26,4764893191),(28,76473413541208797059915797),(31,8892344059559316684945),(34,8449577176790337634356),(36,1031441424938221620),(39,959364588171845684),(47,311998672595351474470547546165),(48,626462949731893429312716677255),(50,1108012514207604789),(51,72846082639502609317249158),(53,7379485851237496201348),(56,38388006922701498959175700),(57,16979255381),(59,123709488275657),(60,594280739471172763566899650624),(61,4990069520931802880668626459164822),(62,4686036001306335322165),(65,38387896282753508818911248),(66,1080990367828877417),(67,72544072604080680618958900),(68,222656004022304),(69,20937612838342158098752098853233999890),(70,53882311630898),(71,27203930345656096844718084),(72,38387564205356124308086804),(73,1080990369707925609),(76,66527433515093),(77,14430150776),(78,139103321989175),(79,1013427572224737344),(80,1013426472713093184),(81,9076811512392852299977),(82,1823997984950714374),(83,8449347444823514849340),(84,76472859792059384942198848),(85,4685801793233313259552),(89,46733808017441),(90,10134233141),(91,9408879926766961434807),(96,4095438422831675006982),(98,55528894382085),(99,1148557009375518903),(100,7933054824775393484853),(101,55531041890309),(102,117107988783156),(103,117107988668468),(104,37783433372961039249317941),(105,1013428127551529143),(106,8781519478279179124878),(107,69825297080375),(110,29017724939481407306653716),(114,3557064723),(115,1035945570361876582),(117,309501634506926831462602833924),(118,77078097884011394145861684),(119,252557299467982552382476173316),(120,77077544409621690800594997),(122,9335083949321189236919),(123,135804115271734),(125,9371815287538842992813),(126,21104030014091880433119059882289831980),(132,5132014198392018537763210515841225),(134,21104009731682277039748085664711073836),(135,125906699345972),(136,572025873629356040),(137,69827377635407),(139,17113751638),(141,118478567708927282362368006),(143,17531453764976303055044628),(145,14647174209519822618628),(150,9408924972111030288436),(152,1405099412452957890651952283650797028061331474),(154,4888632698090137720927579036450836),(156,4686035998007196393489),(158,1135039063399112893),(161,139102583955577),(165,11611185204),(166,34154847921512251216101382),(168,11074052148),(169,7121267437711665987636),(170,2535553762289509298576138229153796),(171,1148555359906357420),(172,9076662876008936013876),(173,77077544423125892612939829),(175,571987392802971655),(177,1148536110600429641),(178,68916667879370495026470966),(181,623994625882367536028935700533),(187,563009331076177940),(188,8892371079507343696007),(189,21104030014091880691301419320185626644),(190,17448085048883167358334246910855258132),(191,8449563658843757772852),(192,76473450416678704055296052),(199,77077913236405778549964852),(200,76776124611458371741458453),(202,220455974060076),(205,1139543211641364532),(210,15101247612),(211,572025878662881333),(213,572008833413980207),(214,1008876140418752565),(215,468429891147636781),(216,55010700053426349529440309),(217,12819341489),(219,1148557008704118967),(220,1144053408674095230),(221,309513120667443387375297273860),(222,1108018012437798964),(223,609131486839312320218980818952),(227,572014334193311791),(228,8265096218099816497205),(229,38387564205343480058650671),(230,4095645615356193062959),(231,9335137992515239993397),(233,1783494176009527342),(234,1148555909863891152),(235,15101255800),(236,126459139006569),(237,1040401340360745015),(240,37782621459499023270576132),(241,136902150586440),(242,563003285440168001),(243,139104865656919),(245,8389304385),(246,14429438073),(248,68723839180817),(250,572019279445549073),(254,227806659595640131184985538566),(255,2068986536349659813739057958354948),(256,572024230469443663),(258,1008906380612542517),(260,995399427202392084),(261,69521499336706279772700745),(270,1035907085978116149),(271,1035953272043544681),(272,12282388532),(273,12550823988),(274,12013690932),(275,9335137995816191041589),(277,1144019871287713845),(278,76473450434700800018809047),(279,5132046383321107766697556873494581),(281,4686017986907825840183),(282,1148550411634614455),(287,4169459613797343158289),(288,103366039732276),(289,106114483273864),(290,97867541938228),(291,846774597487591476),(292,103365100077108),(294,7584096333),(297,314474553042879642188718202902),(300,8707682948089889194038),(301,55829868002678163399809617816247992336),(302,7047507517102942773384),(303,8892344059555356270645),(305,571997214854569002201716670517),(307,1031448024021803060),(308,69823878766426880151576629),(309,69826370838587),(310,14647043587536899424260),(311,4685936918815998140438),(312,14429438005),(313,1787959292192882708),(315,1139547060267655288),(316,252558508504491642501588156455),(317,76473450452716847795699912),(318,8456421429),(319,1148520721599004838),(320,2039991),(325,1842040971433844782),(330,819724409534857270),(332,69825498456119),(333,9335137994716412043477),(339,106115557187636),(340,9335137992516717584560),(341,1031441424602669108),(342,106115557072948),(343,1085494518219202624),(344,14228103261),(345,139100503253044),(346,33249297426088228964261943),(347,130300651741281),(348,1148556456263917743),(349,1013416031312281672),(350,252558508393802167011315433476),(360,227806962269821401157798535174),(361,4648863265240792809516),(362,1148541614333436064),(363,95044010363627623982217506355693881406423842269741060),(364,1076456529350393992),(365,8523409190731657060485),(366,9076816018191838306356),(367,140200551833772),(369,15033876565),(370,8707894651365021622478),(371,9408924972111030395086),(375,4169459613796336648237),(377,31435871794158843229233184),(380,983093),(381,314474552268048816757071593516),(382,1139516820543406132),(383,4685981958110806876215),(386,9334921800491002626198),(392,38085000704551694606344247),(396,68726255427661),(397,18777455061154226196095022533789687814),(400,802215372033894032627111985156),(402,166074910855755261218143567635769282887684),(403,77078319244936979655860425),(404,490925348289355796),(406,69823436044575708728975496),(407,33852616394546051947839497),(410,4686036000755103023157),(411,38388006963242143553609783),(412,572024226576769071),(414,572013784035155975),(415,572025875709927444),(422,572025879065714767),(423,56630687752199),(428,1117016410968490048),(429,14362787863),(430,623994323798635247737540739208),(438,8449626716382547722292),(439,628946083992553156790731857984),(440,9187564033323997888584),(441,1360484308933389308520851645801663812128096260),(443,311998672964299872240641949749),(444,10133602312),(448,14228095063),(449,3800421132488084480022),(453,7379269653164534194229),(454,9335065933273412214944),(455,1139547611097506005),(456,532533),(457,572010483889397780),(461,8302016736099055485124),(462,314467601165847879033293283372),(464,2398355985748044693527),(470,224306412503116),(473,132502762094644),(475,35738087759892),(484,738626077043458068),(491,495453140528324615),(493,2555893131644070396427414712950838),(495,10804690952),(497,1139477233024032821),(498,55313042265361691200700503),(501,1040432127760121943),(504,628946084029577262529404018834),(509,218257957208073),(520,15369281588),(527,33853465129440271045009424),(532,12281937972),(533,4685981958661636341798),(542,130857387499655),(548,6308945939),(553,132506655170733),(557,8892303538159263228040),(566,8855464081656862548032),(574,468429893160804397),(575,9335011883480209981461),(579,468429891483254789),(581,1062975421308117045),(583,47834259382294),(587,3763586197732421181444),(588,14905541237433698803765),(590,999917878962077846),(593,138552692973661),(597,309519165813126863473942577196),(599,16711950551),(605,572013781216280623),(606,1139516820878655560),(620,1085494519158989007),(621,314474552969038610054706028588),(623,486445941138726917),(625,4685981958661636489263),(641,117661972742198),(648,9408924972110559502391),(668,292767513970909190),(672,3173159765939943784452),(682,837766298721116212),(683,9408979020804251197601),(687,68010268698601747599925408),(690,12684599381),(691,1121506265894813760),(694,213861857525859),(699,4501496501875354517541),(703,9187442423493500772404),(704,5639163528150468754710649362259974),(706,127006345191574),(712,3394583758416736854036),(716,463925193283657781),(722,1040455773166428295),(727,563003285440143392),(742,21103725755664602350500046195415957548),(747,4686036001857030864941),(749,53332152868884),(752,1148541612990799924),(758,72846488431829686724542526),(760,90169886793780),(773,2535568621801959056138523656634372),(774,38085258954455229361668140),(776,1085494518219399334),(785,76775645059170552631640265),(792,1315106069726666773),(796,544992186538917895),(803,31435871780660139847499785),(805,34088551882759),(829,16711139430),(831,9335137992516717682876),(841,16711868629),(843,136905708282069),(844,68725651234869),(860,237713202851774116047855476780),(866,1013428127551528980),(868,46732801024005),(877,1967626491485306554722645574828038),(889,213856219611140),(890,436884902143975441),(891,216055242866692),(892,218254266122244),(894,213858904293420),(895,222652312633348),(896,3318039),(900,4685941425715099918383),(901,3350793),(902,544997684231725141),(903,3318029),(904,3186959),(905,3186967),(907,37480722248671019093557292),(909,3350807),(912,3219749),(913,3252517),(915,3350821),(916,3186983),(919,3285287),(921,3350823),(922,216057927548972),(923,14646976032994075500562),(924,217707194990636),(925,30226466282644251840389124),(926,222105241501740),(927,224854020571180),(932,563016480653484105),(941,3318085),(943,3187015),(945,1139533865389334624),(946,3318087),(948,222657145061452),(949,14942268070955837972498),(950,217709342736460),(951,14647120165776485146642),(952,14757823148216879308818),(953,15052948535398095282194),(954,1130522268155822230),(955,9335016377178527531072),(956,84023517546402781887266822),(958,218259904036963),(959,224307217989731),(960,216060880781411),(962,3187055),(966,3318111),(978,3556909064),(981,127008761233591),(982,3173168776439746789396),(987,9076870067985173897271),(1001,1139534415212912800),(1014,139096341798996),(1016,572019281593229374),(1017,1062975420436652196),(1019,9335137995816192082113),(1020,9664208929),(1021,1148550411633352743),(1024,33854018585813373099032620),(1090,4686031508153813434415),(1092,69827377741886),(1095,140200686117036),(1096,314470925601283958557255327788),(1098,46733271162933),(1101,46732801212438),(1103,3689546993467687747588),(1105,47832447057940),(1106,572024230469492798),(1108,1148555906574876724),(1109,572025328839942191),(1110,572017630178107414),(1111,1824008432324231172),(1113,34088551882774),(1116,38388006891179600975142974),(1117,1148550411634614465),(1119,131954818097257),(1120,1139543211641413806),(1121,15032918049),(1122,495453140528439366),(1125,3542202753600629358668),(1126,1148557007965921332),(1127,2361467000100808409132),(1130,2576175524018721153735848651767828),(1131,1040457422434017463),(1132,1040457422434017446),(1133,8523368657784919367830),(1134,69827377872990),(1135,1753173),(1136,968384434159108228),(1137,571994192466255506777087483968),(1139,69827377872958),(1140,1753300),(1141,88255274419400942658158596),(1142,572025878461554743),(1144,1139536064412590180),(1145,118209782014004),(1146,30240126828564),(1147,1139543209829204020),(1149,8412616123098266935360),(1150,255033179546553311831286497284),(1151,16711876662),(1153,3320765255823988736044),(1155,508963937397030929),(1157,1139528365683712054),(1158,117110606028852),(1159,117107988676660),(1160,1139548159443738676),(1162,8486403099393105141824),(1163,123709488177236),(1164,2147663877),(1166,76473450461726246140805320),(1168,136905708183624),(1171,2089209),(1172,6510256183),(1173,76472675126447619791462453),(1174,69825498669118),(1178,14499703846868267417644),(1185,3689619059859966492678),(1187,16979533911),(1188,55313042229327946379411543),(1189,968374536339898420),(1191,508963389520404559),(1192,69827377766453),(1195,534854480019612990823908458548),(1196,69827377725500),(1197,571992890495352870),(1199,136905708183753),(1200,15101239416),(1201,33854018585810625662386222),(1202,572008834085085206),(1203,572008834085085222),(1205,103363288014900),(1206,76775645023141755612676297),(1207,139100905914420),(1208,32989040255012),(1209,572024230469156911),(1210,1148550411634630846),(1211,125906363514932),(1212,572010484829143110),(1214,571992890495336480),(1217,34088551882790),(1222,69827377856604),(1223,571992890495377446),(1225,572025876515356719),(1226,76775866424604137023193254),(1228,2040039),(1230,572010485164728385),(1231,8855464076159572877366),(1233,1148550411634614491),(1235,9408974517204422500559),(1237,572010484829044791),(1238,563017031214440493),(1239,4686036006802416959543),(1240,508960090515578897),(1241,1107986124787687477),(1242,2140029502323630850052),(1247,9298244511516996272300),(1253,68727664648261),(1255,103366375276596),(1256,9076667379610039926836),(1257,46732935602212),(1258,563017031214735452),(1259,8449626715836416032917),(1262,32989040254996),(1266,135800693096500),(1267,38387379737914290452594750),(1268,106115557081140),(1269,9371594577066536345673),(1272,12885696545),(1274,76473450434696950452895920),(1276,46732801359908),(1278,139103590695085),(1282,47834259308599),(1284,6510329948),(1286,572025879736918108),(1288,8389402677),(1292,9999482902),(1294,5132058762721205508667359676776501),(1295,1148550411634647175),(1296,30240126844950),(1297,139103053717710),(1298,117112149426308),(1299,30240126795795),(1301,47833453879334),(1302,40135731445765),(1304,61026586763311),(1305,68723168157716),(1306,8389042226),(1307,8389058613),(1308,125909249589300),(1309,9224480046622218576019),(1310,572010485164728352),(1315,29140413759493),(1316,563017031214342189),(1317,1139534414206214216),(1319,125908376657972),(1320,9298023809293376192564),(1323,8389140528),(1327,247613700187312731283102154756),(1328,4058752127208035762198),(1330,116558367203460),(1331,534854477731978015660810477628),(1333,8389304402),(1335,15053106167432971141196),(1336,139103723774005),(1339,8892371098751414640776),(1340,972895730301067411),(1344,495453140528439334),(1345,534855082268683806469490794558),(1348,1144046262788087982),(1349,38387490413869084560539692),(1350,453124442385452955703035224137),(1351,1035927981665927332),(1352,572019281996062758),(1354,5704392712),(1357,1085491219684565152),(1359,572025879065534511),(1360,4612194982366663966756),(1361,544994935452770372),(1362,292764215503224854),(1363,2398355982998661496854),(1364,463922444504735766),(1367,999917878962077875),(1369,1139548160853319868),(1370,4095636583414302564358),(1371,463918595878494230),(1372,127005875372168),(1373,124807187562548),(1375,124805576818740),(1378,37480722248663321169739820),(1380,1085473625350602804),(1382,138551351550127),(1383,563017027993190445),(1384,8523409190181431484552),(1386,68723436593172),(1387,4169459613798752854093),(1388,8449626697142906290228),(1389,76775645023129110087983270),(1394,4464621031974131597329),(1395,4685981958111478079561),(1396,4686036001855420047430),(1397,9076649365211933098148),(1398,139104060145787),(1402,129757741613108),(1406,2576175536109455283082613892792364),(1408,117657878831238),(1411,16711950537),(1412,1135007166018068534),(1414,1135033556780195901),(1415,9408947485154249990166),(1416,8486511197329034125408),(1417,135802303709236),(1419,1139533859148005463),(1420,562985691240636452),(1422,34155881069802362142638084),(1428,8855464076159304409142),(1429,9371972920119112179817),(1430,125357748330601),(1431,1026930674324349033),(1438,1139543212245352612),(1439,534854477731978009061391564837),(1441,1108016365720871095),(1442,76473450452714647967096884),(1445,98410451886102),(1446,103366039478324),(1447,68725986951233),(1448,4612172464368527310884),(1456,9335165022361691324468),(1459,218256749289476),(1460,1837530776884428881),(1464,4161200147),(1465,4058752127207096115207),(1466,53332421550148),(1467,69825498669088),(1468,572010485097603104),(1473,50583239565331),(1478,1139528917520589001),(1480,27179261958),(1481,572019281996062790),(1482,69822679752751),(1485,572025879736918076),(1487,4648867771589467684908),(1488,4648867771589669011500),(1489,990910679573217301),(1490,990910129817329812),(1491,139652339761278),(1494,118209782145156),(1498,33853243727977340482420752),(1499,1040453574143418569),(1501,3099395317541934112774),(1503,1139542110049198132),(1504,69823436044574059461533828),(1507,90169886015539),(1510,2454426608217461897916756739112964),(1511,544994935452770340),(1513,3837386691975651647561),(1514,1139516820878950452),(1517,486445941273698372),(1518,14610393316862055751712),(1519,279807698175818434919547650064),(1520,468429892825489444),(1522,787368252881775604444546121774),(1528,1071983720276877513),(1530,68726725288027),(1531,1085478024404041873),(1533,572024229395554336),(1534,563007134804353069),(1535,572025876515348512),(1536,37782953708079925550268453),(1537,4612172464368527114300),(1538,108312969494662),(1541,1040449725718405270),(1543,74357129229057801099329671),(1545,88255274419400942188396548),(1551,21104030036376312445122396702735024172),(1552,972888033719287889),(1553,132505111232621),(1559,1108018014988288175),(1560,2250750504112216006660),(1561,959370085729984564),(1566,21441953300487),(1567,34088820334614),(1568,53332421566486),(1570,222656809050118),(1571,8523368657784785150088),(1573,454892702778163205),(1574,2515298598248603998723620597235756),(1575,4612194982366664163396),(1577,74357129233564152391712914),(1578,1824027674583752780),(1579,1783495277937418316),(1581,7423673909982550660257605573017646),(1583,563003286044188704),(1587,8389361717),(1588,137999716352052),(1590,8523395679381877866535),(1593,3984965149814424215629),(1594,968391031362986036),(1596,572025880273887333),(1604,3837359659931050475552),(1605,963875879145414709),(1606,562985691509088288),(1608,4612154448320548937801),(1609,1067478469435760772),(1610,8892371098751414640836),(1611,104465886683271),(1615,255033179546539802133392408580),(1616,468430992672694351),(1617,9799082121),(1619,67625804152854),(1622,88255422209552704338296836),(1629,16711852233),(1630,53332622778385),(1631,572010483352567863),(1632,4686036006805034360880),(1633,572025879736934494),(1634,4686036006804967432240),(1635,38388006967750141697253431),(1638,1139548160853319900),(1639,1148524020133584948),(1642,508960090515644448),(1647,1085494519158644788),(1648,129757876101284),(1649,129757876101316),(1650,9076770979996407218326),(1654,224855966539780),(1655,28413077566733106960474116),(1656,15053106176229332672544),(1660,216057591799814),(1664,508966138433806372),(1665,563003285842878496),(1667,52232909922324),(1668,9224480049372071608498),(1669,563001085946994734),(1671,68727060832329),(1672,3557031958),(1673,6509994006),(1676,69827377668161),(1677,572025878663061551),(1678,8892344075504718635209),(1680,563003284903239712),(1681,1148555360108077278),(1684,14362312789),(1685,2040023),(1690,1040457422299799716),(1691,436896997912944662),(1694,972894631594926228),(1695,563003284097843253),(1697,11073986613),(1698,314474552378742799696000426038),(1699,1139543212245663908),(1702,12684107838),(1703,4686035998007800373303),(1704,62128917299217),(1705,139102986592444),(1706,1130525566757953671),(1707,4362584124),(1708,572025879736934462),(1713,69827377766487),(1718,571992890495352854),(1719,571992890495377430),(1721,1135039063399170237),(1724,4026982453),(1726,8322211925),(1727,1013430327111753876),(1728,67405584369311056089612424),(1735,59927746158624),(1736,7932955736241568268438),(1739,40135865663495),(1742,8449586183988720205876),(1747,132506654728328),(1748,1040435979809603750),(1750,1787963140617584644),(1755,38386715538020300621275180),(1757,127008962560183),(1758,4612231016111485501508),(1759,37783433377475084505653318),(1763,123709689569481),(1764,1080990362527146057),(1767,712789),(1769,8389042212),(1771,127008962683013),(1772,463918596079820822),(1773,1107991623890296884),(1776,68727060791341),(1777,130857387352164),(1778,9371981942711529709673),(1779,76473634929166983102111922),(1783,1148557009375518910),(1786,572025879535558743),(1791,16711950549),(1792,38083524775852071021019158),(1794,802216581217963555740656402436),(1802,122609573044256),(1807,544996034964398118),(1810,1026930674324136021),(1813,56630687899667),(1815,4058752127208774099017),(1816,495452590638293065),(1817,47832446959624),(1819,990910679572701236),(1821,139103322218702),(1827,4649011904371877331020),(1830,1324114371378864147),(1833,1076457079710187656),(1834,2292169807571923790407420531515447),(1844,1139534415213011140),(1845,572025875844210733),(1847,1040455223679312073),(1848,55531981676597),(1849,572017629976780822),(1851,38386900045993434027507756),(1852,4464566973385440542788),(1853,46733271195701),(1857,136905774383158),(1858,3763342978061292322820),(1859,564565947767651436612748869685),(1860,64685390401004481809137736),(1861,563012082741321796),(1863,2656412220204165152772),(1865,2140065532221906542598),(1868,68725987065921),(1871,572013781216305199),(1873,77077913371533560258347208),(1877,4686022496006420889679),(1879,4685981958661636407358),(1880,1108012517094514823),(1885,4685981960860726591535),(1887,47832917008437),(1888,130857387729079),(1891,2619698896935045136423),(1892,46732801130504),(1894,9408307908583805755447),(1895,572018181410316326),(1898,1040401338749927479),(1899,51682885427238),(1902,572010484829003831),(1903,69825498677335),(1904,110621398517234025747955790),(1905,1148544913941913775),(1906,391851654649405462),(1907,47833453936695),(1908,1139534415213011077),(1910,53330676514864),(1911,436900846203641888),(1913,116556286443604),(1914,53330676531248),(1917,135802303840308),(1921,69827377856572),(1923,4686036006804967137335),(1924,118209782268051),(1927,4058752127208505663561),(1930,34156176249234388490338350),(1934,2140070035821533782020),(1937,37783396429939893804277812),(1938,549493033964593171),(1939,68723436593188),(1940,572024229798355023),(1943,563005484866117705),(1944,572013783632502857),(1948,68726725271643),(1950,68726724976693),(1952,4686036006805437251688),(1956,508967238012370989),(1959,47832446869511),(1960,3763397025106856566790),(1962,4612235519711716900941),(1963,1819524072808636460),(1965,40135731363845),(1969,261234070107889670),(1970,468430992672546863),(1972,91813382119477),(1974,30240126795781),(1975,508963938873499696),(1979,69827377619015),(1980,572025877991931983),(1981,1148518522239320087),(1983,1026935627428962436),(1984,8892371100951109099721),(1986,563017030409134125),(1990,68726724984891),(1991,572024230267854903),(1992,69826370822199),(1995,68725852823612),(1997,6752310062980900307046),(1999,436896997912944672),(2001,4686036006802014248966),(2003,9076667379610442629286),(2008,441397847553171511),(2010,106115691372716),(2011,9076667379610442629270),(2012,562985691106353184),(2015,1148550411634647238),(2017,13429788191944442880044),(2022,468430990793498671),(2029,10810242428942808555524),(2034,563017030140936269),(2036,44734867556757390949580852),(2043,1139547609687924788),(2045,9113723013288842002484),(2048,4362256404),(2055,76170812890164860013027398),(2060,16174760113),(2061,279803768539697356875224891396),(2062,562985691710447648),(2066,2576175538829759720132764454305838),(2068,40135865565191),(2070,382843355815747604),(2071,127006882062436),(2074,972888033719779463),(2076,117106310848599),(2078,4685981958111276572727),(2080,38388006891177951707627582),(2082,4058752127208774164559),(2083,11006173193),(2084,4686036006804967399511),(2086,4686022496006420889647),(2088,136902620463176),(2089,1121519466880598216),(2091,4686036001855554265096),(2094,743156068171702373),(2096,110621398472192531379216462),(2097,459414994439020564),(2103,4169432591651031146543),(2111,1139543212379906212),(2115,4685981960860726730799),(2119,1085498366711414960),(2121,16980295892),(2123,135805055565988),(2126,797199263834374224),(2127,37782363340203724858834988),(2128,1031432077814431796),(2129,98417969037364),(2134,1035875748755873814),(2135,4888625283148014007216858866434224),(2137,12214525975),(2138,2039934),(2146,1139543212245614756),(2147,132506252427473),(2152,13490077833),(2154,16710942774),(2157,8855464099249048592480),(2167,9076838540033634934916),(2175,1031444175731146949),(2176,53330676531260),(2177,4169459613797410512944),(2181,1040401338749952055),(2183,69825095983126),(2190,139101174472756),(2196,819734301918019593),(2203,4899127313),(2206,8486511133005321936967),(2211,53331481927712),(2212,4685981958111276752969),(2214,14905478154053365456928),(2215,62128917159968),(2219,110621398472192531379150926),(2220,88859885128365020432375862),(2223,51130982113313),(2224,1837530776884461600),(2225,572019281995980887),(2226,824228557643063383),(2234,224853684822022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb860818541070d 0x1ea43b68c5720c1 0x4c20582e107f6 0x2c423f830b1912) (w 0x18b409b8135017e 0x113c15787df0496 0x1fa43f181730c22 0x1f7a09ac1b1001a)) (q (w 0xbe41ba81350192 0x8ac50e41358fba 0x19fc2848ee91d0e 0x129c006837501ea) (w 0x1b543f480f5889e 0x8c12580f702e6 0x1f82115c00d0fc6 0xdd413d87db1256))) (q (q (w 0x340b986111c76 0x4d43f1822b0fd2 0x216a09ac7dd0362 0x82c1388859018e) (w 0x1442940c785f2 0x24ac437420b90ee 0x3d471d827b109a 0x216c44180230c22)) (q (w 0x82c11a868b02e6 0xdd40d88135018e 0x338a063c2f9001a 0x41fc11485a5180a) (w 0x23ec6f3856f0bbe 0x26cc344837511c6 0x5cc01187e90c22 0x1f8c17c8689040a)))) (q (q (q (w 0x3d63ee800d018e 0x4d6431822710b9 0x32442c822710a1 0xdd407a81c9026a) (w 0x31c3f182f90b86 0x1abc80c40c9801a 0x324c7bf86cb0caa 0x39a42848ee90536)) (q (w 0x1fa407ac3750fba 0x81648e827a8363 0xbe42e183750fc2 0x1f8c06481b10fd2) (w 0x3efa064c0c7001a 0x21446918ea307e6 0x6c63f580050d56 0x218c441816310b1))) (q (q (w 0xbe42e183750362 0x220c002885882c7 0x141028b2a8363 0x58c0d887dd01ea) (w 0x3241ba82f90416 0x1fa2063c00d018e 0xbe406380c987c6 0x182428c84da818f)) (q (w 0x1a7c6908bfb1dc2 0x2c42a4837281eb 0x27744b88959017e 0x58e73582150d3e) (w 0x1dbc3b883ab22ad 0xc0588154840b 0x6543be8663040a 0x3d40b1828f03a6))))) (q (q (q (q (w 0x39ac10a89350f4e 0x9ca0aac69f0672 0x365c3d387a919f2 0x1a7c19c8e6b01ea) (w 0x58e079839281eb 0xe2462a81131dc1 0x11740aa419595d2 0xec3d7819482ab)) (q (w 0x12647a8873f00aa 0x58c4598a210596 0x39ac0aa85c301ea 0xee34f82f90672) (w 0x274c276902903f9 0xdd401d81c90186 0x3db40ff403b9cd6 0x31c01d87de81eb))) (q (q (w 0xee3ea800d0c5a 0x69c3f182af0fb9 0x31c006803b0fbe 0x1f5451b80c68077) (w 0x8c01f821c82ab 0x343ee87d7041e 0xde20b1c1550076 0x84c10c8d9107f6)) (q (w 0x2e8c19f82390e72 0x5cc19a82bf0586 0x264c3f1844f094e 0x65614b895909ba) (w 0x1f6a068c69f01a1 0x1f7431680d1032a 0x31c006815502c6 0x2004444403b8076)))) (q (q (q (w 0xcfc56a88cf11ce 0xec8b287de81a3 0x350c0c2403b82aa 0x83c01f821d02e6) (w 0x31c0aa803b0fae 0x1f7201dc391001a 0x1440e415583da 0x16c0df41639056)) (q (w 0x69e01d827c832b 0x34fc16082c501e9 0xa5c58c8eed0342 0x17c3ef40f5826e) (w 0x1fac05b88bb0faa 0x341ba87e30fae 0x69c241803b018e 0xcbc242838680bf))) (q (q (w 0x2c459f8c0119de 0x3cf434c8a2d015a 0xb4c10b8ad51e4e 0x34841bb81c50b86) (w 0x3bb46818f9f1f72 0xa5c09b80f51a7e 0x1fac00487df05f2 0x18b41ba8691097e)) (q (w 0xec06382f9001a 0x17e02f81a70906 0x25d201dc03b0fd5 0x1a0c75f87b7057e) (w 0x81c0ab40b78c1e 0x16a44d3866d211e 0x2dc3ea81731686 0xec341860f1346)))))) (q (q (q (q (q (w 0x1adc006805f0fc6 0x2bb201dc0c7034e 0xafc7da86df0bce 0xa7c14683051516) (w 0x2ddc3d680d9050a 0x2ec0958d13228e 0x3410787e90faa 0x1f7c0d687d70076)) (q (w 0x38ec1ec859080bf 0x284061822f09ba 0x16f41ba801f002e 0x5ac00682f90076) (w 0x17c3ee800d04be 0x129c284822c802f 0x9f400b87d680bf 0x2de3ef8951002f))) (q (q (w 0x3ce42e390c70bd9 0x1e3430285250986 0x233c39e88e71112 0x28d2063c5430d3e) (w 0x181c4738f650cbe 0x16f419f8ad5018e 0x2ec51b820f05f2 0x5c01d800d016e)) (q (w 0x5e1c8827d0fae 0xfec1a586391c09 0x2de39c875b0dfe 0x1d6c37f834b1c09) (w 0xb0c7ab832f179a 0x16f417882f71156 0x16f405b873c818f 0x71c45582f4816f)))) (q (q (q (w 0xa1c17c85bd016e 0xbe40028190816f 0x191c095810481eb 0x8cc2de89790cba) (w 0x218a0abc2f9068e 0x5ac4144191962e 0x5ae0c880a1005e 0x16f404c807102ae)) (q (w 0x1b6a0abc2f90466 0xcf47878aa90c0a 0x3cc471585bd0a3a 0x5ac17c419185f2) (w 0x2640ab819100fa 0x55e17c82330b7a 0x1fa20b5c90b1029 0x26403881a78fda))) (q (q (w 0x31a038c2f90b7a 0x2ada05bc2f9016e 0x8dc5e786610056 0xa4c6c782f70342) (w 0x1f405f8e2b016e 0xd1c2de80990322 0x148c20f407d85f2 0x3e455483870712)) (q (w 0x64403e813301e6 0x18b4798815700e2 0x1c617c83470b7a 0x381203ec7771051) (w 0x1c94379875b00aa 0xdc06040b78e3e 0x198471785a1156e 0x16f40a4823b0cbe))))) (q (q (q (q (w 0x23f201bc2f9068e 0x23d44ee8f5b0352 0x31e56a8e2b01c6 0x197c71780c10b41) (w 0x7411e823b0542 0x16f40008059070e 0x16617c8ad5068e 0x306150832902ed)) (q (w 0xf6c02c80b7006e 0x2641a38ad5018e 0x69c17c8e2b0b7a 0xbe42de80990c5a) (w 0x2f4c045403780e2 0x2aa45308fcd088e 0x38c75f8599140a 0xbe471583470b7a))) (q (q (w 0xf9c0e6808a80b3 0x2adc530865d088e 0x38ac1a385bd1552 0x33e408d40b785f2) (w 0x16405b80e10056 0x18b40388037017e 0xbe42de8099068e 0x3601d800d002e)) (q (w 0xbe40d880f50fbd 0x31547778768802f 0x23d2015d14716ee 0x230201bc9dd0352) (w 0x177c61782e50a0a 0x1fdc34484d90ade 0x25c431889dc8077 0x20245f8880c80b3)))) (q (q (q (w 0x1f22038c805101e 0x1f043e287cb17e2 0x8540468a08816f 0x190c5b4892d119e) (w 0x2b1462a8d5103ee 0x1d0c39f877f0e7a 0x378c03840c78e6a 0x31e12680c681c3)) (q (w 0x1e04233876b1f61 0x2fc39587310a8e 0x3a140b48f6d0036 0x14645b889830c96) (w 0x3d606b82cb1af2 0x153407c80f30079 0x31540b38351011a 0x1d7c2b68b6900ea))) (q (q (w 0x106420787110e52 0xdcc38f87250e4e 0x250c00c80b10292 0x85c73d82370472) (w 0x3d414686a70402 0x96c3214019818e 0x440c5ef403d958a 0xea43b986630dae)) (q (w 0x119c7a88983007a 0xc000801b03ee 0x9cc0a4812722be 0x1dec10a80bb11ea) (w 0x1cd43a1873f0efe 0x1de201ec7390e46 0x52410c8001002a 0x1d605d823d0472))))))) (q (q (q (q (q (q (w 0x23642e801f10d9 0x1c40468ec10fc5 0x240c3528be4818f 0x18f431f81f70812) (w 0x1cd43a68743158a 0xb3c29286e281eb 0x17e407a83a70752 0x1e443a6803d018e)) (q (w 0xf600c873f0e6a 0x198c29284430ee1 0x1cc439787810f1a 0x260c32581690e56) (w 0xb2c7c883e716e2 0x35e353821701ae 0x213c42e88d71015 0x2b405487e31062))) (q (q (w 0x9ac73d82390fd2 0x85c06b80c70bf2 0x1c5a00cc019007a 0x1a9428f863f081e) (w 0xce40d58b950396 0x40bc3ea403d8c06 0xf43f180e11512 0x640e086d50c5a)) (q (w 0x3dbc1de88ca807b 0x180c5ca81cb0c7e 0x3860748a4681af 0x1c6c0a480030002) (w 0x14943c487910e42 0x18a41ec80bb0476 0x1a9437180d7018e 0xf444288ab0cb6)))) (q (q (q (w 0x18b400c81c10c06 0x30c44ee40198daa 0x85405d8d13018a 0x31e15e8982807b) (w 0x35e10b828d0471 0x1cfc39e8c5522c1 0x2ec095824d01ae 0x37c61e8a2081d3)) (q (w 0x31447a89dd05ae 0x1de207cc2150176 0x514065865f0636 0x46e00180011896) (w 0x344408e80950df1 0x7dc3d2812700a6 0xefc1e183b90c86 0x3c5429289e70176))) (q (q (w 0x1d0c39f87911206 0x2ec06b87390e6a 0x55e0188104828b 0x8ea0b3c0bb1a22) (w 0x8c42c141698aee 0x190c09081690cbe 0x1be20d81f700de 0x20410c81690c85)) (q (w 0x14c08e86f900fe 0xc7c03787a5024e 0x341c26584c5099e 0x5141d486a50dc2) (w 0x1dec3ae87390236 0x1cf4380870f0e7e 0x2ec06b87350e86 0x1be05d80d7119e))))) (q (q (q (q (w 0x1ba040c15701fd 0x2a4418411b8c02 0x27c42740a99076 0x6407c811a8243) (w 0x47208dc0e9001a 0x119437c84ff012a 0x15f4029807f1a22 0x7dc31e87a5024e)) (q (w 0x3dbc1ee80c50476 0x1b7c371865b0cb2 0x1d0c46783ab074e 0x1cfc39a87390f0e) (w 0x2102029c06f01ae 0x2ec029406f8142 0x6407480f90236 0x36b462b407f801a))) (q (q (w 0x6ac166815f1896 0x106411f4095842a 0x1c2c625805c818b 0x1fc44b983ad0cb6) (w 0x1c2c38d858081f3 0x3e40e2864116d2 0x344c5bb810502ce 0x2b5c04a80c50256)) (q (w 0x3e605d80958c06 0x1bc3f18bb70fb1 0xf7431e857d08ca 0x18f208dc5150242) (w 0x232a0a2c5cb18e6 0x46e00c823b0236 0x2a40378bb70fc5 0x51408d80ad0186)))) (q (q (q (w 0x196435286e30a2a 0x22ac090865b0cae 0x1fc30180f9110a 0x458200cc00d0032) (w 0x35c39f860d07ce 0x10640fb407f8256 0x1cd431e863f0e86 0x2a612680d7158a)) (q (w 0x216c41e88d910dd 0x2a207cc1b702e6 0x177462d407f80fe 0x1e143d1874503ee) (w 0x1c8c20c8405081e 0x25c41b9871f0e4e 0x2e7c5d0827500b2 0x30c05f80b1018e))) (q (q (w 0x3e414a821500fe 0x16617c81b10416 0x5cc42d82631079 0xf414a407f836e) (w 0x82c02c857300fe 0x219202cc2f90362 0x6c409080050372 0x4147b68e8e8153)) (q (w 0x37c06d812b0163 0x28c44ee80c51c02 0x3e405fc295042a 0x2a402c81b10416) (w 0x1fc05f40c585f2 0x6c410580c50ae6 0x2ec17c80a900b2 0x663eb800d0032)))))) (q (q (q (q (q (w 0x1661638279131d 0x21747378dc715a1 0x1c476088511066 0x3b04034883280ff) (w 0x1c6038807f016e 0x260a03fc3b7023d 0x277403f82ed04f2 0x14428407f876e)) (q (w 0xc07040b790de 0x661c880188007 0x59c7b68a27113d 0xf647a812b007a) (w 0x41c279806d0239 0x9cc058871d18ae 0x57c3528b710256 0x64c19c81ab059a))) (q (q (w 0xf600680bb007a 0x1b640c80231009 0x12f440440b19816 0x2d405840bf903a) (w 0x343f2803d017e 0x1fa43ed80190fc6 0x14546368982807b 0x1f5425e87d68163)) (q (w 0x2052062c929017f 0x31442c88290046 0x1f943f1803d1252 0x1f7a01ec019001a) (w 0x73c41840c58cfe 0x2fdc3e340c79032 0x49c059830b192a 0x2c40d540e186be)))) (q (q (q (w 0x3fc39c80d91156 0x31403780e104e6 0x2ec06b89dd050a 0x1fa43f180c706be) (w 0x208c25e880e8163 0x8c40540c590ea 0x83c8574023903e 0x1dc21987d71f02)) (q (w 0x1b41af8023095a 0xf409080b1018a 0x55400c800d0fca 0x13745d2403d85f2) (w 0x145407f854d015a 0x2c66058bb701b2 0x354c1cf8e150949 0x119426e82850616))) (q (q (w 0x86404b8b830472 0x14436480d9000e 0x30c08280ff0102 0x1fa41af80b10fb6) (w 0x1f8c3ee80f70fb2 0x412062c1370532 0x2b4402880690ff2 0x218401c8e6f1b8e)) (q (w 0xe641b887b10aa 0x1f3c3e2838d0f8d 0x5040c282110f82 0x49409980f311ea) (w 0x6ac5ca851505ea 0xe840ae828700b2 0x854163898f1ade 0x1dc3ef4059801a))))) (q (q (q (q (w 0x29dc53c90d0818f 0xd7c3ea87df095a 0x1643ee80390fb2 0x3406287e30072) (w 0x21f201cc03d0032 0x3a3a02cc855000a 0x20451382c50dea 0x2134061810500fe)) (q (w 0x20f409b8f6d0162 0xa5203fc2f9000a 0x82c344807f00ca 0x322c880406585f2) (w 0x19442d8def057e 0x19617c820b05d2 0x29dc3e9805107bd 0x1f7c0028017107a))) (q (q (w 0xb5200bc2f90362 0x20bc42d80090aae 0x16403287df002e 0xf401c820b0362) (w 0x5e00c800d05f2 0x119c27585471121 0x6c7b68b7508ca 0x3da200cc0c3092e)) (q (w 0x5f201cc187059a 0x1c10c80e5012e 0x302a01ec0310d92 0x643ed4065816a) (w 0x6603282f90b7e 0x1fe1af8dbb0fa9 0x1fc23682691651 0xbe431687d90032)))) (q (q (q (w 0x20ec01d8b2c8033 0xe203fc2f91032 0x50402880ef041e 0x3db408280df1036) (w 0x35c689892911ea 0x206a01cc0bb0256 0x201a01dc03b044e 0xb4205ac81b097a)) (q (w 0x344c082803109de 0xe405a80bb0256 0x1fc3f487e500ca 0x3400b80190fca) (w 0xa1c6bc40198fc6 0xf40824039873a 0x1f6c09b80c31136 0x4dc01c87d90162))) (q (q (w 0x1f8c00680170032 0x6c8168f6c8033 0x1bc0618895092e 0x29e41f84039818e) (w 0x1dc254880b21b6 0x3f6a01ec35f000a 0x2e0c0a4846509f2 0x1b2400380e5012e)) (q (w 0x30c07f81050062 0x11b40468b2880cb 0x36ec362880a80ff 0x30c03f8bf10c46) (w 0x16fc01c803d00de 0xd7c17c80050c5a 0x27441040398fb2 0x37c077403d826a)))))))) (q (q (q (q (q (q (q (w 0xce406b811501fe 0x15ec23284670cb2 0x22544e9803d0196 0x31c037803b0186) (w 0x27d410787d68077 0xe43f2803b0046 0x236a01cc7d906be 0x14421f8ec901b2)) (q (w 0x30c1858ad108ca 0x39bc037839b1b8e 0xe443184ad00ee 0x641c887d906be) (w 0x55400680170fc6 0xbe406487dd05f2 0x6600687d8802f 0xe600b80bb006d))) (q (q (w 0x404028832d0fa9 0xee60580d90952 0x1eac33a8fa70fad 0x1a240cf87d502e6) (w 0x641c887e306be 0x2f0200bc039002e 0x1f7200cc7ab0ce6 0xbe400b80e714e2)) (q (w 0x9fc771819c802f 0x1fa201cc17302b6 0x12f44104017802e 0x3db44da403d901a) (w 0x35c01b80df01b6 0x12ec05d8d130256 0x1de17c8155042a 0x71c04a8c4d1d75)))) (q (q (q (w 0x2ddc04880e909c6 0x16e405d812b229e 0x2fc006801705f2 0x554006801700ee) (w 0xe4417c894705f2 0x2064525883080ef 0x2e0c64f407f818e 0x9cc05981150036)) (q (w 0x35c39c8895042a 0x85401b84bb0186 0x6e03f806f0186 0x3a4c45580dd0dc5) (w 0x2a2c0328a81118a 0x8e427384f90352 0x1c10c80e51706 0x1b240408d1101ae))) (q (q (w 0x27e201bc0c3020a 0x1960618a5f1826 0x24407a83b917bd 0x1c5a040c0c30bf6) (w 0x195c3528ca10772 0x71c44284e31d76 0x20606180910102 0x14c2be81c31d75)) (q (w 0x4344fc80811502 0x49c05f85fb0122 0x6c24180370166 0x1fc03780c301ae) (w 0x2acc1048ccc806f 0xf42ef848b0cda 0x30c2da85b90fca 0x25c190403d85f2))))) (q (q (q (q (w 0x1c94379875b115e 0x14e06180650e3e 0x1bc00d803d006d 0xbc050401b80fe) (w 0xde3b181211b9e 0x58a00dc2f90036 0x120c00d803d8152 0x411200dc2f9006e)) (q (w 0x3e3c2e686e30cae 0xe4400d4065858e 0x5e00b800d00ee 0x414364803100a5) (w 0x1fa200dc0c301fe 0xcc5104017802e 0x2b5407780eb16ce 0x1f72019c9dd03a6))) (q (q (w 0x2b5446a403b8076 0x56c0a78d3480a7 0x284400b40398072 0x1fe004884c80ef) (w 0x3f2040c4f114dd 0x427c3ed4091946e 0xce19c8032812b 0x343f1803b0fb1)) (q (w 0x1a7c7b680328077 0x86479240338182 0x6c3648e71000e 0xc4019803b0fb6) (w 0x5c34f80ff020a 0x1e17c800d02aa 0xf6431480710fc5 0x237402988cb0382)))) (q (q (q (w 0x18bc2e784e911ce 0x2440938f0312b2 0x1b541518c79146e 0x18b417c81550182) (w 0x1c0068077002e 0x1c4c39380748037 0xc62ec879d0f46 0xce417806d1069)) (q (w 0xcc01184330abd 0x41040e888dd0a2a 0x3441e284dd09d2 0xa8c51b8f0312b2) (w 0x1f743f287e302aa 0x1c092801b05f2 0x1e0068077002e 0x1f7c00dc9170fb9))) (q (q (w 0x30c03b800d0fb2 0x3ddc1a94007800e 0x291c3b2824f0b46 0x12ec0f084990002) (w 0xc0a44001842a 0x1d9c11d87210e36 0x3d941a9865f0ec2 0x5ec0298f77006a)) (q (w 0x17246ac80c10002 0xbe42dc85fb1e82 0x2bf2000c2f902aa 0x13a427e80310b6a) (w 0xa8c51989591e06 0x417c8ad50182 0x1c05d82f902aa 0xbe2000c017001a)))))) (q (q (q (q (q (w 0x161443340038716 0x140a003c2590fe6 0x36400388450b0a 0x1c8c0a480150202) (w 0x1a7c60f876d057e 0x13f47bc85c70282 0x25647818b9b0cc2 0x120c1518a351ba6)) (q (w 0x30456a906305f6 0x22001c0031b9e 0x207c432880b0072 0x1e17c885f1062) (w 0x206441e80f11009 0x3c44374015906a 0x17243f9825910ce 0x374c0bb81410b8e))) (q (q (w 0x1fc00a87d70546 0x418c00180071b9e 0xaec402400385f2 0xaec3ea40079032) (w 0x8e3ef80158fae 0x3405d800320c6 0xe0008077002e 0x39ac1658a470649)) (q (w 0x3afc07185991d3e 0x23aa018c69f042a 0x3d94244865f148e 0x1c8c8ba873f02f6) (w 0x17243b683ad1f46 0x29247a08f5507ae 0x35648b185fb1986 0xbe41a6869f0b72)))) (q (q (q (w 0x17545ed40338062 0xcc01140359396 0x391c24640238062 0x13a427e8f7b091e) (w 0x28d463382130cc2 0xce41e88050063 0x1fcc4378031133d 0x5042e385c90066)) (q (w 0x18b41518dd302ee 0x28dc17c870d00fe 0xc440540338046 0x28dc019801510ca) (w 0x400180bb0046 0x603b8017001a 0x2001c20f0ca5 0x243f540018722))) (q (q (w 0xfc422b80a2801b 0x56256868912da 0x39e200bc1d51a45 0x5a011cf770226) (w 0x5e17384270a66 0xc60ba804d0b59 0xb72015c12f0055 0x43fc019c19d0002)) (q (w 0x337c26c8c2f1472 0xe600086890ade 0xad47158c410115 0x16f41a38ee7058a) (w 0x3b201dc0e31a6e 0x287c3418dd7144a 0x4a4055404d8002 0x17c40074053858e))))) (q (q (q (q (w 0x634021806d921e 0x10441078a4f030a 0x243487740438002 0x28e41e98d7306ba) (w 0x1a242b78ce11bae 0x40d2038c0010822 0xcac02284a906c2 0x36454140458002)) (q (w 0x1d62fd82c7115a 0x3d2439e802b17bd 0x104c2fd84e31f22 0x12647980488057) (w 0x342203bc477048d 0x22e1128c330d8e 0x1b42048c0450fb1 0xbc203bc00100ee))) (q (q (w 0xa6c3eb82c71186 0x19d403b911d050a 0x177c57a8d470cda 0xbc0aa80010822) (w 0x22e000808a80ef 0x33840458eb106d9 0x10446e486890ade 0x552045c001089e)) (q (w 0x2443f4802f00a6 0x147c39d8012812f 0x2ddc66a80b9015e 0x4ac12683930056) (w 0xbc22e88250826 0x92405683928027 0x10442b98013223a 0x1f5a009c0010116)))) (q (q (q (w 0x4c3ef802b813a 0x25c04887e900ee 0x36460781828027 0x3fc1068ca30a2a) (w 0x4ac3e8800f19aa 0x9240ca80ad019e 0xf488e8c331df6 0x25c009816300b2)) (q (w 0xbc04880770116 0x1422784110fd2 0x402440138002 0x103426188ca807b) (w 0x4c01e87d48093 0x26c009c7e90286 0x420890c4807b 0x4e00987e680b3))) (q (q (w 0x1de51590470711 0x1044195909712bd 0x774575408b8002 0x43c4bb857f12de) (w 0x420886810442 0x206426e8ff68123 0x20c44028edd1dbe 0x26ac40840978002)) (q (w 0x26e28e9149068e 0x4ac04d8cd510e1 0xbfc405409b8a3a 0x25c04d886110be) (w 0x26641c7808b0122 0x4c6ff803d0fba 0x3b7440240978fd2 0x22c828409b9062))))))) (q (q (q (q (q (q (w 0x16ec20980768143 0xe3c208892710fa 0x205a03bc001068e 0x28403b89270122) (w 0xf43ee87e9012e 0x249c432403d8026 0x4c04b8dff007a 0x4e00980970cf6)) (q (w 0x1aa01ec079103d 0x614547818d0276 0xe41078a9b149e 0x1ae00080450822) (w 0xa142e38abb0b19 0x1e6000826680ef 0x1adc670813d0b1d 0x24600084110026))) (q (q (w 0x2b3c09c901d0105 0x1a7c1638ef5026e 0x28601487d8812f 0x28442a8045106d) (w 0x3d0410090248147 0x3d02054c69f1062 0xb3405487f30b8e 0x35642fd8cc30596)) (q (w 0x2a600084110026 0x20d414c80711031 0x4c35b80451062 0x10442b980a91d12) (w 0x2a600080a30c5a 0x16e47448045117d 0x18b420885730152 0x1160aa80010146)))) (q (q (q (w 0x25e00980970fad 0x1b2027c225009d 0x293c0c28a8f02da 0x10441258097041e) (w 0x3ca43f2806d8002 0x1f7c2ca80130d3e 0x1b40958bfa812f 0x1b6009869f0072)) (q (w 0x21c414c80711049 0x25c00986b700da 0x217c01c886080db 0x338201cc09700da) (w 0xe44278853056e 0x40098411012e 0x343c009403982aa 0xe601c80450fbe))) (q (q (w 0x116071826f066d 0x1f92036c0130fbe 0x48c3b640718142 0x3e7c081891900aa) (w 0x310401d81371a42 0x3f34098403b81c6 0x38ac1c18aa9056a 0x13448a8823068e)) (q (w 0x38c620882b104a 0x4c036803b06ea 0x9540568bc68077 0x614028815d1c66) (w 0x38c208820f031a 0xec3f280558002 0x217a01dc03900e2 0x20c40268b110622))))) (q (q (q (q (w 0xec43288610052 0x406a014c03900da 0x2e408180af1e9e 0x38c095824d0bb6) (w 0xa63ef80290072 0xa746ab82c702a9 0x1f9201cc7d70026 0x92c01c87dd00d6)) (q (w 0x1e441b40398052 0xd2455a403b8142 0x3b9456782570436 0x8cc1638f8f1ada) (w 0xc42026c0e30d3e 0x5c3f1406b8b7a 0xec026806b0fd6 0x672026c5430026))) (q (q (w 0x228a035d01902f2 0x88c12380ad022a 0xa14619800f00d6 0x171c15f898d1e06) (w 0x33846eb84531daa 0x104400982331046 0x3b34411406b8002 0x1ac4158017122a)) (q (w 0xec1ba8055009a 0x5e01480390fca 0x2c3201cc0790fb1 0x149479c85c719c2) (w 0x25cc14586010f22 0x26bc4768f8f1ab2 0x104435b869f058e 0x453201dc0010026)))) (q (q (q (w 0xec0aa404d8112 0x80c851403b8a86 0xa14180824103f6 0x7dc66086b91f2e) (w 0x2943a18125024e 0x3d042e8873d0e6a 0x3d5416682cb057e 0x15600085c50d3e)) (q (w 0x17ec6618b730fae 0x150c00984111ab2 0x401d80390b8a 0x41347558d0a8077) (w 0x33842e3898d1e06 0x4c34f803b0fc6 0x420880390b8a 0x4a4026403b82aa))) (q (q (w 0x4c03c87d9053a 0x1f8c0ed8cc6809b 0xec01c85c50466 0x7ec72940398026) (w 0x27944f482b90dd2 0x2b4028824918d2 0x1f0409388a30206 0x38c41e88190bc2)) (q (w 0x6d42aa406b8002 0x30cc2fa836d0332 0x33840488a3907a6 0x104400986b70ade) (w 0x391a036c0010c5a 0x329c6df84470bfa 0x2aa41c18ab7056a 0x1c62e280e3068e)))))) (q (q (q (q (q (w 0x21dc41185e10f95 0x1ac036913700e2 0xec071804d0072 0xa42a1801700f2) (w 0x420880130d6e 0x402740178fce 0x38c0888e328053 0xee00085e08073)) (q (w 0x1ccc4b185bd22b1 0x3e7c68d808109c2 0x14746fa8fe50a9a 0x5c3ea404d8d3e) (w 0x147466a804c802f 0x6240d98c96809b 0xaac0078171030a 0x884208810f0052))) (q (q (w 0x5e00b804f8002 0x1b600b86930fb9 0x1632038c69b002d 0x428455f83311ae6) (w 0x1e600080130d6e 0xa9c4f481fb0aa9 0x26c89e8ee48103 0x22607182c7197e)) (q (w 0x2a3c10889eb169d 0x249c1b88865159a 0x266400986b70ae6 0xba403884b51b3a) (w 0x24600080170822 0x2240488a1900f1 0x22c036899901c6 0x367425a88c3050a)))) (q (q (q (w 0x400b80710822 0x25e28e8e988113 0x25c0488d0f1021 0x12d404488051016) (w 0x1b4009808b00e2 0x9bc4154013802e 0x266402189271046 0x5c03680e30026)) (q (w 0x11d484b86948087 0x10440388d9d00f2 0x10e0008043002e 0x12d40078081103d) (w 0x1c40148d9d149e 0x10c00080170822 0x4e02787d50026 0x44c68077014d))) (q (q (w 0x10e00487e6802f 0x24a4027c0130fb5 0x4c0bf406d8faa 0x34ac3ee40718002) (w 0x10447fd869480ef 0x90203cc0010026 0x412240818002 0x22e00082ac8113)) (q (w 0x922048c001048d 0x406640978002 0x28e00080ce8143 0x882052c001028d) (w 0x411140a78002 0x2ae000911c8153 0x27a2058c001139d 0x44b540b38002))))) (q (q (q (q (w 0x2ee0008a50816b 0x2d8205fc0011575 0x445440c18002 0x31600087368187) (w 0x2332063c00117a9 0x45df40c98002 0x3360008b4c8197 0x31d2067c0011221)) (q (w 0x458940d18002 0x36e0008efa81af 0x3fa206ec0011e45 0x456440e18002) (w 0x3a60008ff681cb 0x38da075c0010335 0x448640ed8002 0x3c60008cce81df))) (q (q (w 0x32b2079c00102b1 0x456c40f58002 0x3e6000890e81ef 0x252a07ec00113a1) (w 0x447b41018002 0x4360008152820f 0x12aa016c0010059 0x40c041118002)) (q (w 0x4560008a388227 0x10a208dc0010821 0x417e411d8002 0x48e0008150823f) (w 0x43a097c0010295 0x44bb410f8002 0x4ce000818e8263 0xeca09ac0010565)))) (q (q (q (w 0x44ab413d8002 0x5160008b448287 0x23ca0a3c0010379 0x46ed41498002) (w 0x21e00080868297 0x1f7a000c0010259 0x109c0a2412d80da 0x212c0a2c0591c76)) (q (w 0x44c71d414f8026 0x10cc3f48059167a 0x353459e40598236 0x164029811b1076) (w 0x21fc24181b1058e 0x16609684af028a 0x4c3ed88b9002d 0x16400bc2c700da))) (q (q (w 0x1f9a02cc4830236 0x4b4257805903da 0x44e009909280b3 0x1f6c6e7811b002d) (w 0x245d381130fd2 0x53a089c0590026 0x1ce3f487dd00e6 0x21220a7cb070fcd)) (q (w 0x4c0a780791a32 0x4b402c811300e6 0x455b887280e7 0x20e444080e30882) (w 0x53c03c884910ae 0x16408980730026 0x77c0c24001825a 0x1f5c1078003151e))))))))) (q (q (q (q (q (q (q (q (w 0xe08d8f810866 0x13c3f4856500e1 0x51408d80010006 0xac3f44001825a) (w 0xae00988e88007 0x63ea87e50002 0x16c0f890571205 0x111418a8c9e80b3)) (q (w 0x29ac2338de10cc2 0x3f0c230407189f6 0x1034186879d0c7a 0xd140b089030dfa) (w 0x3abc21586590d4a 0x3e4416382ef114a 0x2fc2c640738bf6 0x1af436085c7050a))) (q (q (w 0x1f8c2dc807480f3 0x4b40018075895a 0xac403c41138002 0x46c089869f0026) (w 0x44e0eb812c80f3 0x1cc032407980f2 0x10ac17787db02c2 0x4c2b982c71e0e)) (q (w 0x4b2032c0010bf6 0x18b404280650006 0x1ce24180790002 0x206c4168b7300a9) (w 0x17ec46e811b00da 0x15600080131ab2 0x1cf45b98c4500e1 0x3e447a085d10fb2)))) (q (q (q (w 0x1546ac82cd0bf6 0x214241806500e6 0x1f8c03c80010c5a 0x2a404840558226) (w 0x1244b34065833a 0xd940ae8385076a 0x18042d385a90682 0x12634484830bf2)) (q (w 0xbbc4568f911e39 0xc16390870092 0x171c03687d90b8a 0xf4c19d80110616) (w 0x54009811b0b1a 0x4316812d0daa 0x4602a856f022a 0xd940b780330769))) (q (q (w 0xce34485a70b52 0x126065816f00c9 0xcc02482d91329 0x12bc008887f13fa) (w 0xcec01289d70d12 0x4c08d858d07a6 0x18b409686d5002a 0x1542b781150002)) (q (w 0x3aac6db82508023 0x206427b84e50b8a 0x4c00b898d1036 0x209a00bc0010d3e) (w 0x84c0ae801712b6 0x65c0cf80f7132a 0xf4c00886b70bea 0x21c2c681150b8e))))) (q (q (q (q (w 0x15bc344801513ae 0x4c08d84af00aa 0x4b436a80010c5a 0x2122000c02b0906) (w 0x4c006401180fe 0x485a87e70002 0x46c1e440018faa 0x4c4056810f050a)) (q (w 0x1f5a009c0010252 0x4087868d0296 0x602788df0026 0x412009c2990fa9) (w 0x1d0429c81f900ae 0x1ce437e80df16ce 0x2e540d18289154e 0x56163897d05e2))) (q (q (w 0x451c05c826d17b9 0x5e1c980af0726 0x9607780cd001d 0xae05181230111) (w 0x2eb400780a101e5 0x1a3405381490056 0x1f5c00987de8067 0x4e3ee87db0066)) (q (w 0x12679783192081 0x472027c2e30025 0x2ed202ac12918be 0x16bc09c8a0d01ba) (w 0x4743f084ed03ca 0x4a45bc80550a3e 0x1f7c02780130002 0x13e06e87e88027)))) (q (q (q (w 0x4e3f380130fad 0x33c23b8d811445 0x339424e877501ae 0x2ac07788e121a2) (w 0xfe406a405581a2 0x1abc6aa853d033a 0xc0202bc0cf0d5a 0x67403081fb027e)) (q (w 0x355406b828308ee 0x23842278c53155e 0x3c02a804b0486 0x141408590d101a2) (w 0xe8a030c0ab01de 0x15c511806107de 0x12c121804711c2 0x4344068800f00aa))) (q (q (w 0x25a023c0ab01de 0x3bc07c800f0246 0x5240a580248097 0x47a012c0a70d1a) (w 0x4ac07f80ad1696 0x11c06c82bf0faa 0x1b542548b8d00aa 0x4ac00b4047804a)) (q (w 0x11c3ea80178fb2 0x11e00980250fd2 0x4d40668a651f6d 0x2ac053868d018e) (w 0x11e02387da80ab 0x1cf43f181d90e11 0xa442ea8bb70ed2 0x145428c851f054a)))))) (q (q (q (q (q (w 0x15344ac898d0fc2 0x427a812b002e 0x11c3ed80250faa 0x62a00bc7df0026) (w 0x10f40ba85f9213a 0x24a400b404780c6 0x18608687d480af 0x43f08a0d0fd1)) (q (w 0x19622e84a300c2 0x194000804f0fc1 0x13c02a87d4809f 0x4c00b805708ba) (w 0x4e3f387dd0fbe 0x4a00bc0010fc1 0x13e6b1801380ee 0x1560098d4f0fad))) (q (q (w 0x35f42418edd00f9 0x19676e882680af 0x4c032804500ad 0x120c08e816a80af) (w 0x19600980570fce 0x13409c84e11769 0x3f945fd899d0a9e 0x1a7c009851d026e)) (q (w 0x13603280570fae 0x13402bce99104d 0x136009851d00ca 0x38c28e89650fad) (w 0x17e471840658026 0xffc3de82110ca6 0x203404d854f197a 0x4ac3408e831976)))) (q (q (q (w 0x4c28e86950fae 0x13403287e50002 0x1b4140880680db 0x4c2418d2900ca) (w 0x27c451e404d809a 0x136026801309ea 0x1b6413802f1051 0x1fa2038c16b1025)) (q (w 0x13c039c01303ce 0x1e64a387e880ef 0x1dc0098d7d1092 0x1861ba806080fb) (w 0x1fe0008e251085 0x1fc06e83eb1089 0x5940868a8d0a3a 0x1f9c000848300c2))) (q (q (w 0x4c03b807d008a 0x11cc08f4045809a 0x1a6c33587e901d2 0xdd424190530d2a) (w 0x13402281e30026 0x206a022c0131ac6 0x35f402280730042 0x23c443640218026)) (q (w 0x39a026c00110d6 0x21fc030c3e507d6 0x16cc4a440778906 0xfac439407d8a3a) (w 0x147403b802f00fa 0x84038804d008a 0x182026c0130906 0x1c402688490906))))) (q (q (q (q (w 0x14742418d7d0042 0x154010c0450026 0x2fd47f28d44809b 0x14742df8eab1736) (w 0x5c02b85c90d3e 0x114009851d009a 0x1a461040218042 0x9c5738832809b)) (q (w 0x44cc880d10ce 0x1ef4026854e80ab 0x4744024027804e 0x2b9c4d88027009b) (w 0x147402a8b930682 0x1561408802804f 0x15e4cc811d101d 0x2b9c01384b70099))) (q (q (w 0x194095805500ae 0x9e00980450042 0x4c6a78cbb0079 0x18b401380211332) (w 0x335441a403d808a 0xdbc09b9049009b 0x147436a88ff096e 0x9c01e89990c5a)) (q (w 0x9e01080450026 0x3bcc40d851d2079 0x11401086911a52 0xf601380130906) (w 0x147401e8949100d 0x34a477988430b66 0x120c02280210d22 0x9e00080270026)))) (q (q (q (w 0x4c032904921a9 0x8602280270042 0x1fa405580c11241 0x9e000862d15ce) (w 0x304095895f0099 0x147401388750156 0x1cc00089990c5a 0x13c01080450026)) (q (w 0x21240608694804f 0x35f43f480ab00f2 0x84022862d0026 0x4c6b18001004e) (w 0x42468e40138fbe 0x402f84ad0866 0x5609480148043 0x40642978e3b01d5))) (q (q (w 0xd2010c2a90042 0x1d243ec40278b6a 0xf604580fa806b 0x3c245e08341201d) (w 0x19c005845714f2 0x12b415488150292 0x5408e87d48017 0x13648b8012808b)) (q (w 0x13a402c404f83d6 0x264c5ff808309fa 0x2c240948a5712b2 0x1a7c7c286b7100a) (w 0xcc3ed4055802e 0x240a02ac2e900aa 0xc4c79782c90046 0x4c2a187d90092))))))) (q (q (q (q (q (q (w 0x2ffc18c869f1f0a 0x5c02780550252 0x62011c015008a 0x76425682db06be) (w 0x5401180130faa 0x40118b2d0002 0x660098003002b 0x13ec1078c231319)) (q (w 0x8e00984330fae 0x11600a8019009a 0x19ac2fb855b00f5 0x50c69e847b076a) (w 0x41406c80ad1afe 0x4ec3dc805b226e 0x129c54d803d024a 0x1f5c3ed820f089e))) (q (q (w 0x1a7c35b80130daa 0x1143ec824b0002 0x5a024c019002a 0x11400c8049006a) (w 0x206c01988028033 0x1f6c01287d4806b 0x9600c8015006a 0x2c010820f1051)) (q (w 0x4ec89481048017 0x205408380bd024a 0x1f3c02d8a948043 0x83c010801f007e) (w 0x4c00580070fae 0x9400b8019002a 0x2c00a80228017 0x1d240034021804a)))) (q (q (q (w 0x6400a80130042 0x1f7401280170016 0x1440f48ab8800f 0x364094810305ea) (w 0x5cc13082bf04ca 0x1f92005c0a70d16 0x4c25787e7000e 0x166c77340078fba)) (q (w 0x22b41638ecf04a6 0x42cc00b87d5002b 0x1c3eb8079000e 0x166c88580e68033) (w 0xb1c73982571dce 0x86241816b01c6 0x5c00380e30029 0x1c08e8020802b))) (q (q (w 0x112406286628043 0x240c73b8739088e 0x15ac0138a9f069a 0x4a40058bff0fc6) (w 0x3e1400a82e90032 0x8400b80070d3e 0x5601b87e88017 0x30fa010c4830a86)) (q (w 0x5c38489031b6e 0x9c1a685d70faa 0x5c887869f0ad6 0x2cc1814023800e) (w 0x14415f8da7004b 0x83c3f180391daa 0x1c85980230faa 0x184c01240238032))))) (q (q (q (q (w 0x17e447387e3057e 0xf401185b5137e 0x5c36a8019041e 0x40a00cc0010d6e) (w 0x49424383ad19da 0x39432383471e62 0x1c00987d70576 0xd3400b856b0496)) (q (w 0x1c00b869f004e 0x1f8c34581468047 0x8e01180258fae 0x6401185b50049) (w 0x2c010800b002e 0x239a005c0070026 0x38c77282570b36 0x1f9a00cc007058e))) (q (q (w 0x120c0d2400b8016 0x201c6ec88048047 0x1f8a012c28121aa 0x42b43ed40198032) (w 0x9400c8567004f 0x12d458389992166 0x2c01182810d36 0x1fa2003c013000e)) (q (w 0x2e010806d04ee 0x3562003c0070fc9 0x2a040ae8261057e 0x203478388668033) (w 0x311a010c001000e 0x12b403a843500d2 0x7d43dc80070026 0x14c3ec4023800e)))) (q (q (q (w 0x8e3f387d50046 0x2b6c6d44025823a 0x24c069817306be 0x1c31680130daa) (w 0x6a01ac001014e 0x28347559087213e 0x2ffc4d680170b92 0x4a40038013006a)) (q (w 0x6e01180250d3e 0x283475590870129 0x2ffc4d680170b92 0xba4019801b165e) (w 0x1a7c0118129000e 0x6e3f38001004a 0x1a011c4af0025 0x8c00d40259ab2))) (q (q (w 0x1f8c16380248037 0x6e00d87dc8047 0x2084046809d1019 0x96000854310da) (w 0x1f54009801b0005 0x3f405a82428007 0x4045d687d70296 0x17ec70f40338d1a)) (q (w 0x7c43a4035800e 0x5740b980350fae 0x941ac80030066 0x12bc00d8013013e) (w 0xe009801b013e 0x6e00b8c79000d 0x1f7400981d70006 0x6e00d80790007)))))) (q (q (q (q (q (w 0x1f9a00fc01312c2 0xe0400140258036 0x8e4cc80230067 0xb2416181f31d8d) (w 0x2e4c6ac8cc51522 0x26640108023101e 0x7c0038033004a 0x120c0d28012803f)) (q (w 0x37fc03740218006 0x4c2a18d7d06b2 0x1a00dc01b0006 0x417406d40239736) (w 0x5c2e48023050a 0x4c00d80070d2e 0x26643f1801f004a 0x9c3ec401b804a))) (q (q (w 0x4c583800301c6 0x9400d87d51332 0x4e0a5804a8007 0x29c2fd85b30031) (w 0x1c00180250d02 0x266400b87e30042 0x1e0aa8003804a 0x1f9c001800d2072)) (q (w 0x6600387e6801b 0xbcc646847d1ec5 0xa740948a572002 0x38c1a785b50ad6) (w 0x6400b800d0faa 0x30c51d400d8fce 0x3200cc0f9001e 0xc3f5401b823a)))) (q (q (q (w 0x663438018803f 0x98406c8a190175 0x1a1c00c817104ca 0xac00d86b7003e) (w 0x29c2ca857105d2 0x36000800d0252 0x246f2809902a9 0xc2ca800d0022)) (q (w 0x974058400d8002 0x98402082df025e 0xac00c817104ca 0x1f9a00cc687014e) (w 0x1fec248400d801a 0x38c28885151dae 0x8679c8e468037 0x219c0a6801b10d1))) (q (q (w 0xd541bf837b01ea 0x197c3308a05091e 0x3a14392876104aa 0x2bc7a78b910dee) (w 0x40040818aa51232 0x1c00680e30252 0x1f9c3ea8001003e 0x9658789d48047)) (q (w 0x15c443b80190011 0x2d2013c0010006 0x29c091818915d6 0x3e2019c1730d16) (w 0x204044825d0082 0x7c00482df025e 0x9c0b98f9b1b52 0x8c053800d05d2))))) (q (q (q (q (w 0xcc5d640098006 0x29c43981731f36 0x10412e40278006 0x29c0148081001e) (w 0x2fc0188b008053 0x4bc0138687012e 0x3e6c6d4888105be 0x8c053887302e6)) (q (w 0x2bac001800d0012 0x5cc6d482df025e 0x2444088730d0e 0xc0068023014e) (w 0x24493801e8013 0x223a006c7d70013 0x12c1818063027a 0x8e3ec820f0266))) (q (q (w 0x1f94008801f001a 0x7405240278006 0x313c6f08b510e4e 0x172409584f519e2) (w 0xbc3f480170b7e 0xc0138011000e 0x3b343f140078fce 0x1f543f2801b004f)) (q (w 0x143ee80170b86 0x1fa200dc7e7003e 0x154426e84f50192 0x104c00f800d0256) (w 0x116a003c0070036 0x154c1da80ed21a2 0xc9c16a85330a5a 0x2440f88190966)))) (q (q (q (w 0xbc00387e50046 0x4400f80050fba 0x3b34433401b8006 0x41ba821f101a) (w 0xdd410f80268047 0xf6c40740278002 0x1f7c45d8023004e 0xc00f80050fba)) (q (w 0xec89b87cc8047 0x8c408886101c6 0xbc00d800d0fd2 0x4400f80050fba) (w 0x363f38003000e 0x6ea00dcde10221 0x2f3c00e801b09d2 0x15ac4a78e8b20de))) (q (q (w 0x46453340238b92 0x3932013c0ad01c2 0x17474787070e52 0x38cc0938f4f09be) (w 0x12cc01180271146 0x1b440c846d0b92 0x207c40e88031042 0x18b400380110012)) (q (w 0x400f8005001a 0x1c3ef40238006 0x2e0058120805f 0x23c65085fd0c79) (w 0x7400d84e909fa 0x15ac5518d0120de 0x11a00dc5bf0b92 0x3c86883631842)))))))) (q (q (q (q (w 0x92007c02d01da 0x1a0c00784dd0aa6 0xb54259801b10a6 0xa5441785bf06b6) (w 0x40018005016e 0x49401380fe801f 0x6e2df82d50966 0x2a845f08f4f1775)) (q (w 0x50408180ff16a2 0x6c3e0806b024e 0x17242df86b701c6 0x2401d800f002e) (w 0xbc00587d50006 0x1c00880090046 0xc00f8005001a 0x324418b860a8017))) (q (q (w 0x38ac551834f068e 0x17242e2856b129e 0x6bc32f8e00801f 0xc2e48c031b7a) (w 0x6e2018e54802f 0x2c7400d830f0041 0x38c0078017062e 0x200c410806d0b92)) (q (w 0x1c0088009103a 0x2c2e2801f000a 0x3e0008003001a 0x38c01d91370f91) (w 0x5e000880d10ba 0x1ee200dc2911f19 0x38c89b87df0076 0xd1c1a1860c803b)))) (q (q (w 0x241c31e8bfd03de 0xec3de841715ca 0x172400e880b0036 0x3c00a8117002e) (w 0x24002800b0b8a 0xc0068007003e 0x4bc01440058fce 0x5cc6d4826505be)) (q (w 0x1e053802b0d0e 0x15c400c80f10025 0x440028687000e 0x60018001003e) (w 0x7c000845d0085 0x3216a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h15 h20 h28 h44 h58 h59 h64 h76 h79 h92 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1217,Z2016,Z2814⟩,⟨⟨Z366,Z4166,Z366,Z366⟩,(R u85 Z1490 85),(R Z2169 u122 122),(R u121 Z3029 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1653 u92 92),Z2356,Z3326⟩,⟨(R u84 Z1027 84),Z1830,(R (R Z2563 u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),Z2042,Z2852⟩,⟨(R u65 Z441 65),Z1518,Z2220,(R u57 Z3111 57)⟩,⟨(R (R u14 Z696 14) u142 142),(R Z1735 u33 33),Z2394,Z3489⟩,⟨(R u21 Z1077 21),(R Z1868 u116 116),(R (R Z2618 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1336 u92 92) u122 122),(R u57 Z2067 57),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u12 Z474 12),Z1554,(R Z2275 u76 76),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z883,Z1765,(R Z2434 u79 79),Z3545⟩,⟨Z1129,(R u37 Z1911 37),Z2659,Z3906⟩⟩,⟨⟨⟨Z174,Z4137,Z174,Z174⟩,(R Z1389 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R u12 Z521 12),Z1597,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z954,Z1800,(R Z2484 u128 128),Z3644⟩,⟨(R u85 Z1169 85),(R u37 Z1969 37),Z2791,(R (R Z3973 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1222,Z2021,(R Z2829 u53 53)⟩,⟨Z402,(R u14 Z1503 14),Z2188,(R u121 Z3039 121)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R Z1658 u92 92) u128 128),Z2367,Z3352⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R Z1843 u44 44) u164 164),Z2586,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1277 121),Z2046,(R Z2856 u117 117)⟩,⟨(R u65 Z449 65),Z1530,Z2251,(R Z3129 u53 53)⟩,⟨(R u14 (R u12 Z789 12) 14),Z1751,(R Z2408 u15 15),Z3498⟩,⟨(R u21 Z1081 21),(R u37 Z1875 37),(R Z2642 u116 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1340 u92 92) u122 122),(R u57 Z2080 57),Z2901⟩,⟨(R u14 Z478 14),Z1562,(R u37 Z2284 37),Z3204⟩,⟨(R (R Z906 u17 17) u20 20),Z1774,Z2450,Z3557⟩,⟨(R u21 Z1140 21),(R Z1931 u166 166),Z2764,Z3910⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4144,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1393,Z2144,(R u121 Z2937 121)⟩,⟨(R Z538 u15 15),Z1606,(R u14 Z2339 14),(R Z3259 u128 128)⟩,⟨(R (R Z959 u17 17) u20 20),Z1810,Z2488,Z3661⟩,⟨Z1182,(R u37 Z1974 37),Z2795,(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4061,Z35,Z35⟩,(R u84 Z1227 84),Z2026,Z2838⟩,⟨Z406,(R u14 Z1510 14),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨(R u14 Z683 14),Z1725,(R Z2379 u78 78),Z3382⟩,⟨(R u21 Z1046 21),Z1848,(R Z2592 u122 122),Z3757⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4105,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1293,Z2052,Z2862⟩,⟨(R u12 Z462 12),Z1541,Z2257,(R u121 Z3143 121)⟩,⟨(R u14 Z793 14),Z1755,Z2414,Z3505⟩,⟨(R u85 Z1103 85),(R u101 Z1891 101),Z2646,Z3854⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R Z2909 u128 128)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1577 u15 15),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨(R u84 Z923 84),(R Z1786 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3611⟩,⟨(R u21 Z1144 21),(R u101 Z1936 101),Z2768,Z3917⟩⟩,⟨⟨⟨Z286,Z4150,Z286,Z286⟩,(R u21 Z1458 21),Z2154,(R u121 Z2941 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2343,Z3263⟩,⟨(R u84 Z970 84),(R Z1815 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668⟩,⟨Z1196,(R u101 Z1987 101),Z2799,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1245 57),Z2031,Z2842⟩,⟨(R Z429 u137 137),(R u14 Z1514 14),Z2215,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R u14 Z690 14),Z1729,Z2385,Z3428⟩,⟨(R u85 Z1062 85),Z1862,Z2610,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2057,Z2875⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1550 u78 78),Z2266,Z3166⟩,⟨Z797,(R Z1759 u97 97),(R Z2430 u79 79),Z3521⟩,⟨(R u85 Z1109 85),(R u37 Z1906 37),Z2652,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4131,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1379,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨Z512,Z1584,(R u101 Z2316 101),Z3227⟩,⟨Z929,Z1796,Z2474,Z3635⟩,⟨(R u85 Z1158 85),Z1958,(R Z2776 u53 53),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z336,Z4162,Z336,Z336⟩,(R u85 Z1481 85),(R Z2164 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z576 12),Z1634,(R u14 Z2347 14),Z3321⟩,⟨Z981,Z1821,Z2551,Z3694⟩,⟨(R Z1205 u20 20),(R u101 Z1998 101),Z2806,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4050,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1219 84),Z2017,Z2815⟩,⟨⟨Z372,Z4167,Z372,Z372⟩,Z1496,Z2170,(R u121 Z3036 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1654 u92 92) u128 128),Z2358,Z3327⟩,⟨(R (R u84 Z1036 84) u92 92),Z1834,(R (R Z2565 u58 58) u178 178),Z3704⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),Z2043,(R Z2853 u117 117)⟩,⟨(R u65 Z443 65),(R u14 Z1519 14),Z2221,(R u57 Z3112 57)⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1737 u33 33),Z2399,Z3491⟩,⟨(R u21 Z1078 21),(R Z1869 u116 116),(R (R Z2619 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1337 u92 92) u122 122),(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u12 Z475 12),Z1557,Z2276,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z901,Z1770,Z2435,Z3546⟩,⟨(R u21 Z1130 21),(R u37 Z1912 37),Z2661,Z3907⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4139,(R u84 Z177 84),(R u84 Z177 84)⟩,(R Z1390 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u12 Z522 12),(R Z1600 u79 79),(R u14 Z2333 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z956,Z1801,(R Z2485 u128 128),Z3645⟩,⟨(R u85 Z1170 85),(R u37 Z1970 37),Z2792,(R (R Z3974 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1223,Z2022,(R Z2830 u53 53)⟩,⟨Z403,Z1504,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1712,Z2369,Z3359⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R Z1844 u44 44) u164 164),(R (R Z2588 u116 116) u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),Z2048,(R Z2858 u117 117)⟩,⟨Z455,Z1533,Z2252,(R u121 Z3132 121)⟩,⟨(R u14 (R u12 Z790 12) 14),Z1752,Z2409,Z3500⟩,⟨(R u21 Z1082 21),(R u37 Z1879 37),(R Z2643 u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,(R u57 Z2083 57),(R (R Z2906 u116 116) u128 128)⟩,⟨Z479,Z1566,(R u37 Z2287 37),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u84 Z920 84),Z1775,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u21 Z1141 21),(R u101 Z1932 101),Z2765,Z3911⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4145,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1449 21),Z2148,(R u121 Z2938 121)⟩,⟨Z554,Z1608,Z2340,(R Z3260 u128 128)⟩,⟨(R u84 Z967 84),Z1811,(R u57 Z2490 57),Z3663⟩,⟨Z1190,(R Z1983 u167 167),Z2796,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1235,Z2028,Z2839⟩,⟨(R u1 Z408 1),Z1511,Z2201,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R u14 Z684 14),Z1726,(R Z2380 u78 78),Z3422⟩,⟨(R u21 Z1050 21),Z1851,(R (R Z2593 u116 116) u122 122),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1296,Z2054,Z2863⟩,⟨(R u12 Z463 12),Z1544,Z2260,(R u121 Z3144 121)⟩,⟨(R u12 Z794 12),Z1756,Z2416,Z3506⟩,⟨(R u85 Z1104 85),(R u101 Z1895 101),Z2648,Z3866⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4126,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R (R Z2910 u116 116) u128 128)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1579 u15 15),(R u101 Z2310 101),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u84 Z924 84),(R Z1787 u33 33),Z2465,Z3612⟩,⟨(R Z1154 u151 151),(R u101 Z1937 101),Z2769,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4151,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1461 21),Z2156,(R u121 Z2942 121)⟩,⟨(R u12 Z566 12),(R (R Z1630 u64 64) u160 160),(R u14 Z2344 14),Z3317⟩,⟨(R u84 Z971 84),(R Z1817 u97 97),Z2541,Z3670⟩,⟨Z1197,(R u101 Z1995 101),(R Z2802 u117 117),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1248 57),Z2033,Z2849⟩,⟨(R u65 Z434 65),Z1515,Z2217,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R (R u14 Z692 14) u142 142),Z1730,Z2387,Z3430⟩,⟨(R u85 Z1066 85),(R Z1865 u116 116),Z2613,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2062,Z2878⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1551 u78 78),(R Z2271 u76 76),Z3178⟩,⟨Z823,(R Z1760 u97 97),(R Z2431 u79 79),Z3522⟩,⟨(R u85 Z1110 85),(R u37 Z1907 37),Z2653,Z3901⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4132,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1381,(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨(R u12 Z515 12),Z1586,Z2325,Z3231⟩,⟨(R Z934 u81 81),Z1797,Z2476,Z3639⟩,⟨(R u85 Z1159 85),(R u37 Z1959 37),(R Z2777 u53 53),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u79 79),Z4163,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1482 85),(R Z2166 u122 122),(R u121 Z3026 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1635,(R u14 Z2348 14),Z3322⟩,⟨Z982,Z1822,Z2557,Z3696⟩,⟨(R u84 Z1213 84),(R u101 Z2000 101),Z2811,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z1220 84),Z2019,Z2823⟩,⟨Z397,Z1500,Z2181,(R u121 Z3037 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1655 u92 92) u128 128),Z2361,Z3328⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R Z1839 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),Z2044,(R Z2854 u117 117)⟩,⟨(R u65 Z446 65),(R u14 Z1520 14),Z2222,(R u57 Z3117 57)⟩,⟨Z777,Z1749,(R Z2404 u15 15),Z3495⟩,⟨(R u21 Z1079 21),(R Z1870 u116 116),Z2639,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1338 u92 92) u122 122),(R u57 Z2074 57),Z2888⟩,⟨(R u14 Z476 14),Z1558,(R u37 Z2278 37),Z3192⟩,⟨Z903,Z1771,Z2437,Z3547⟩,⟨(R u21 Z1131 21),(R u37 Z1913 37),Z2664,Z3908⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4140,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1391 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z528,(R Z1603 u79 79),Z2335,Z3252⟩,⟨(R (R Z957 u17 17) u20 20),Z1808,(R Z2486 u128 128),Z3649⟩,⟨(R u85 Z1171 85),(R u37 Z1971 37),Z2793,(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1225 84),Z2023,(R Z2832 u53 53)⟩,⟨Z404,(R u14 Z1506 14),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1723,Z2372,Z3375⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z1845,(R (R Z2589 u116 116) u122 122),Z3755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1282 u81 81),Z2049,Z2859⟩,⟨Z459,Z1537,Z2254,(R u121 Z3137 121)⟩,⟨(R u14 Z791 14),Z1753,Z2411,Z3501⟩,⟨(R u21 Z1083 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2644 u116 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1352,(R Z2086 u33 33),(R (R Z2907 u116 116) u128 128)⟩,⟨Z495,Z1571,(R u37 Z2290 37),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u84 Z921 84),Z1782,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u21 Z1142 21),(R u101 Z1933 101),Z2766,Z3914⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4146,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u21 Z1452 21),Z2150,(R u121 Z2939 121)⟩,⟨Z558,Z1609,Z2341,(R Z3261 u128 128)⟩,⟨(R u84 Z968 84),(R Z1813 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩,⟨Z1191,(R u101 Z1985 101),Z2797,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1239 57),Z2029,Z2840⟩,⟨(R u1 Z417 1),(R u14 Z1512 14),Z2203,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R u14 Z687 14),Z1727,Z2382,Z3425⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1853,Z2594,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4107,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1305,Z2055,Z2869⟩,⟨(R u14 Z466 14),(R Z1547 u78 78),Z2261,(R u121 Z3150 121)⟩,⟨(R u12 Z795 12),Z1757,Z2420,Z3517⟩,⟨(R u85 Z1106 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2649,Z3868⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4129,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2102 121),(R (R Z2911 u116 116) u128 128)⟩,⟨(R (R Z508 u76 76) u78 78),Z1580,(R u101 Z2311 101),Z3211⟩,⟨(R u84 Z925 84),(R Z1788 u33 33),Z2468,Z3613⟩,⟨(R u85 Z1156 85),(R u101 Z1939 101),Z2770,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u15 15),Z4152,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1462 21),Z2158,(R u121 Z2943 121)⟩,⟨(R u12 Z567 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u14 Z2345 14),Z3318⟩,⟨(R u84 Z972 84),Z1818,Z2547,Z3689⟩,⟨Z1202,(R u101 Z1996 101),(R Z2803 u117 117),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1251 57),Z2034,Z2850⟩,⟨(R u65 Z437 65),(R u14 Z1516 14),Z2218,Z3105⟩,⟨(R (R u14 Z693 14) u142 142),Z1732,Z2388,Z3445⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1866,(R (R Z2615 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4113,(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2063,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1552 u78 78),(R Z2272 u76 76),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z824 u76 76) u78 78) u79 79),(R Z1761 u97 97),(R Z2432 u79 79),Z3524⟩,⟨(R u85 Z1111 85),(R u37 Z1908 37),Z2655,Z3902⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4133,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1384,Z2117,(R u57 Z2926 57)⟩,⟨(R u12 Z516 12),Z1588,Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z936,Z1798,(R Z2482 u128 128),Z3641⟩,⟨(R u85 Z1166 85),(R u37 Z1960 37),(R Z2778 u53 53),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4164,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1487 85),(R Z2167 u122 122),(R u121 Z3027 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1640,(R u14 Z2349 14),Z3323⟩,⟨(R Z988 u81 81),Z1825,Z2560,Z3697⟩,⟨(R u84 Z1215 84),Z2009,Z2812,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4054,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u84 Z1221 84),Z2020,Z2824⟩,⟨Z401,Z1501,Z2185,(R u121 Z3038 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1657 u92 92) u128 128),Z2366,Z3351⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z1842 u44 44) u164 164),Z2574,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1274 121),Z2045,(R Z2855 u117 117)⟩,⟨(R u65 Z447 65),Z1527,Z2250,(R u57 Z3118 57)⟩,⟨(R u14 (R u12 Z788 12) 14),Z1750,(R Z2406 u15 15),Z3496⟩,⟨(R u21 Z1080 21),(R u37 Z1873 37),(R Z2641 u116 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1339 u122 122),(R u57 Z2076 57),Z2889⟩,⟨(R u14 Z477 14),Z1560,(R u37 Z2281 37),Z3193⟩,⟨(R (R Z904 u17 17) u20 20),Z1773,Z2439,Z3551⟩,⟨(R u21 Z1133 21),(R u37 Z1915 37),Z2753,Z3909⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4141,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1392 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z532,(R Z1605 u79 79),(R u14 Z2336 14),(R Z3258 u128 128)⟩,⟨(R (R Z958 u17 17) u20 20),Z1809,(R Z2487 u128 128),Z3651⟩,⟨Z1180,(R u37 Z1972 37),Z2794,(R (R Z3978 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4058,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u84 Z1226 84),Z2025,Z2837⟩,⟨Z405,Z1507,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3050⟩,⟨(R u14 Z681 14),Z1724,(R Z2377 u78 78),Z3378⟩,⟨(R u21 Z1044 21),Z1846,(R (R Z2591 u116 116) u122 122),Z3756⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,Z1288,Z2051,Z2860⟩,⟨(R u14 (R u12 Z460 12) 14),Z1539,Z2255,(R u121 Z3138 121)⟩,⟨(R u14 Z792 14),Z1754,Z2413,Z3503⟩,⟨(R u21 Z1085 21),(R u101 Z1889 101),(R Z2645 u116 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1358,(R u121 Z2093 121),(R Z2908 u116 116)⟩,⟨Z505,(R Z1574 u15 15),(R u37 Z2291 37),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u84 Z922 84),Z1785,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u21 Z1143 21),(R u101 Z1934 101),Z2767,Z3916⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4147,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1456 21),Z2152,(R u121 Z2940 121)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u14 Z2342 14),(R Z3262 u128 128)⟩,⟨(R u84 Z969 84),(R Z1814 u97 97),(R u121 Z2516 121),Z3666⟩,⟨Z1192,(R u101 Z1986 101),Z2798,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),Z2030,Z2841⟩,⟨(R u1 Z421 1),Z1513,Z2214,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R u14 Z688 14),Z1728,Z2383,Z3427⟩,⟨(R u85 Z1060 85),Z1855,Z2606,Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2056,Z2872⟩,⟨Z469,(R Z1549 u78 78),Z2263,Z3158⟩,⟨(R u12 Z796 12),Z1758,Z2425,Z3519⟩,⟨(R u85 Z1107 85),Z1905,Z2650,Z3872⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4130,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨(R (R Z511 u76 76) u78 78),Z1583,(R u101 Z2313 101),Z3226⟩,⟨Z927,(R Z1791 u33 33),Z2470,Z3632⟩,⟨(R u85 Z1157 85),(R u101 Z1941 101),Z2771,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z333,Z4153,Z333,Z333⟩,(R u85 Z1475 85),Z2161,(R u121 Z2944 121)⟩,⟨(R u12 Z570 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2346,Z3319⟩,⟨Z980,Z1819,Z2548,Z3690⟩,⟨(R Z1203 u20 20),(R u101 Z1997 101),(R Z2804 u117 117),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1256 u17 17),Z2035,Z2851⟩,⟨(R u65 Z440 65),(R u14 Z1517 14),Z2219,(R u57 Z3106 57)⟩,⟨(R (R u14 Z694 14) u142 142),(R Z1734 u33 33),Z2390,Z3488⟩,⟨Z1076,(R Z1867 u116 116),(R (R Z2616 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1331,Z2064,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u12 Z473 12),Z1553,(R Z2274 u76 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z825 u76 76) u78 78) u79 79),(R Z1763 u97 97),(R Z2433 u79 79),Z3525⟩,⟨Z1128,(R u37 Z1910 37),Z2658,Z3903⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4134,(R u84 Z173 84),(R u84 Z173 84)⟩,(R Z1388 u92 92),Z2135,(R u57 Z2927 57)⟩,⟨(R u12 Z520 12),Z1592,Z2330,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z953,Z1799,Z2483,Z3642⟩,⟨(R u85 Z1168 85),(R u37 Z1961 37),Z2790,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z365,Z4165,Z365,Z365⟩,(R u85 Z1488 85),(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1646,Z2350,Z3325⟩,⟨(R u84 Z1016 84),Z1828,(R (R Z2562 u58 58) u178 178),Z3701⟩,⟨Z1216,Z2011,Z2813,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
