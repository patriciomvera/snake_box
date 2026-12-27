import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2720997 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 1630403) (lf 130307497435301)) (node (node (lf 10268778629) (lf 16644177936) (lf 10268778629) (lf 10268778629)) (lf 1532079) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 29139004465157) (lf 16644571200) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 1531274456545771588) (lf 17114800375)) (node (lf 87971199107220) (lf 139100906021021) (lf 121510330736797) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 14027448519) (lf 140203907735759)) (node (node (lf 117110136316053) (lf 15772319828) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 8523833435)) (node (lf 51131384569883) (lf 1564735) (lf 69825364451415) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3506535) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 8486466157489704943750) (lf 15638257833)) (node (node (lf 82209907429036952849072140) (lf 1925283) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819243183) (lf 12396644407632502292496) (lf 13577312605488510992432)) (node (node (lf 5838675991) (lf 16108052592) (lf 5838675991) (lf 5838675991)) (lf 11437260579116744491030) (lf 6376087635) (lf 1720444884832075870)) (node (lf 4228079639) (lf 8523341871) (lf 1144037465621479638) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 1794253) (lf 1958123)) (node (node (lf 12013723795) (lf 16107503728) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 8855446076609906966672) (lf 1007667)) (node (lf 118209782145159) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3260675)) (node (lf 4362346513) (lf 1441187619047604256) (lf 1013431976714698912) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (lf 123708011454617) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 11342585993) (lf 100065759117336) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 15906480269) (lf 62129856897103)) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959873587) (lf 1531274456545656852) (lf 17114783975)) (node (lf 1946378259) (lf 106115557073053) (lf 9298167940976811278492) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 12027664488512300269574) (lf 9076843046387410583718)) (node (node (lf 1171471) (lf 139648446742556) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 16040714439) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 139652204838996) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 135804653068439) (lf 16980598971)) (node (lf 85837127663781805736280084) (lf 35738356211759) (lf 6376054863) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (lf 10847144907794593103878) (lf 15637995657) (lf 16712016101)) (node (node (lf 7674638247921714299016) (lf 2064547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 14027448465) (lf 132507192107217)) (node (node (lf 3691175955) (lf 17047576702) (lf 3691175955) (lf 3691175955)) (lf 855784546461073558) (lf 14967070875) (lf 14093884496544365527102)) (node (lf 10551816850932691550222) (lf 140200686117047) (lf 1843297) (lf 3408183))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (lf 128104984289417) (lf 1794243) (lf 62129722662989)) (node (node (lf 15944596496403) (lf 13087703092) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 5704933395) (lf 1666398938913718322)) (node (lf 1253401) (lf 33539064504349) (lf 139103322218715) (lf 3375365)) (node (lf 53328528777241) (lf 106115691323553) (lf 6913040483) (lf 3260741)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (lf 1008911880453062808) (lf 14295867589) (lf 61029942616103)) (node (node (lf 24740957921293) (lf 117657945423896) (lf 24740957921293) (lf 24740957921293)) (lf 4094009381) (lf 6376005711) (lf 62129856700463)) (node (node (lf 99516339626131) (lf 2031683) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 120960574963860) (lf 16577781943)) (node (lf 120407060603027) (lf 139100905971885) (lf 69825498701915) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 13893165191) (lf 62129454243941)) (node (node (lf 9961593105863934074886) (lf 12215148598) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243495) (lf 16040714383) (lf 8855513644349823500462)) (node (node (lf 7822230220957683957892) (lf 16644751446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 99517749035156) (lf 1108003719927611542) (lf 139105067180221)) (node (lf 121506840682651) (lf 69823350956079) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 1044949476048404616) (lf 136905372803241)) (node (node (lf 1812111379) (lf 12886278208) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 15101206733) (lf 1085498367919587536)) (node (lf 5838921751) (lf 1107989974220062870) (lf 53332555816989) (lf 1148555360443547838)) (node (lf 1318945) (lf 864796144299327662) (lf 1585320401457348640) (lf 3522871))) (node (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (lf 1044928033423917192) (lf 6241787981) (lf 132507057823949)) (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 14698586323) (lf 2023603)) (node (lf 1261021641035644936) (lf 33538661785629) (lf 139103053766813) (lf 3547567)) (node (lf 35736342700049) (lf 106115624304800) (lf 59930430971941) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (lf 1351843) (lf 14295801989) (lf 128108608643271)) (node (node (lf 112709673787525) (lf 11275567132) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 1761367) (lf 2040054)) (node (lf 119859250946194) (lf 9298023808194401697948) (lf 6510338135) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 127008023109831) (lf 16175145191)) (node (node (lf 113259362508934) (lf 14362632278) (lf 113259362508934) (lf 113259362508934)) (lf 7449600047) (lf 53331750412305) (lf 62129856913489)) (node (node (lf 30238247673875) (lf 16644833376) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711974) (lf 6376104027) (lf 139104999932092)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 140202699612375) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 745549) (lf 893035)) (node (node (lf 10403094675) (lf 14362673238) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 132505178579089) (lf 1085498367650955440)) (node (lf 100615582834823) (lf 4094124059) (lf 53332555702301) (lf 3162371)) (node (lf 6509830173) (lf 11806208975238779502624) (lf 123710025212065) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 10939924496) (lf 84122371432581) (lf 84122371432581)) (lf 876591) (lf 14027432133) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 16644489270) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 14698569875) (lf 1859795)) (node (lf 88520954929289) (lf 106115557187741) (lf 139103322218701) (lf 3211535)) (node (lf 88521223381137) (lf 565315) (lf 13134568226422340206628) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (lf 123708011454621) (lf 1728707) (lf 1062977070778040516)) (node (node (lf 11342520453) (lf 85772107743256) (lf 11342520453) (lf 11342520453)) (lf 1532067) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 3691421747) (lf 1531274456545771540) (lf 16712130791)) (node (lf 84122707067016) (lf 106115557138605) (lf 139103053717661) (lf 3408153))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 1630279) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 14966989007) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 131955623329876) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125460) (lf 12617996332616565440534) (lf 8523833403)) (node (lf 51129505521685) (lf 35738356244535) (lf 6376087639) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3539303) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 13356277897) (lf 136905372803301)) (node (node (lf 82209907429036952849072136) (lf 16107462768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040468655) (lf 12396716465226540220432) (lf 13577312605488510795824)) (node (node (lf 30238247673863) (lf 2031723) (lf 30238247673863) (lf 30238247673863)) (lf 105015642841239) (lf 14967087323) (lf 1720444884832075838)) (node (lf 6375563287) (lf 106115691405495) (lf 1144037465621479630) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 1695939) (lf 1925347)) (node (node (lf 14161207443) (lf 2031784) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 1728595) (lf 811091)) (node (lf 819738705199775878) (lf 1548349) (lf 12839352759550854397980) (lf 3293443)) (node (lf 6509830161) (lf 1441187618913386528) (lf 123709958095008) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 55531042021381) (lf 1062977070777794724)) (node (node (lf 11342651529) (lf 105563317338136) (lf 11342651529) (lf 11342651529)) (lf 4094042157) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 117112149942421) (lf 17114783959)) (node (lf 3959660571) (lf 139101174472877) (lf 9298154428528259072156) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 12027736546106338197510) (lf 9076870068535266164902)) (node (node (lf 1140973575) (lf 1376291) (lf 1140973575) (lf 1140973575)) (lf 4228259887) (lf 13893165199) (lf 140203773255855)) (node (node (lf 6641530511650192507012) (lf 123159664394326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 1108007568553951430) (lf 17114816731)) (node (lf 85837127663781805736230924) (lf 4362592311) (lf 8523604055) (lf 3195179))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 15637979273) (lf 136904835899561)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 5838659603) (lf 16644964464) (lf 5838659603) (lf 5838659603)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 10551960982613844508694) (lf 140200686117039) (lf 53332690051153) (lf 3424567))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 792726454291169416) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 29138736029715) (lf 16644472884) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 6107619411) (lf 2056439)) (node (lf 10330320810210796666888) (lf 35738221977645) (lf 123709890977949) (lf 3416479)) (node (lf 35736342732817) (lf 106115557105825) (lf 15504023779) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 1008911880453062800) (lf 15369609413) (lf 13208364209916567371846)) (node (node (lf 42333143965709) (lf 16644243480) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 7449747535) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 2031811) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 117112082825364) (lf 16577650871)) (node (lf 102265051635858) (lf 139100905971869) (lf 6510338139) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 15503909063) (lf 197919610052710)) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (lf 3154436111) (lf 8781650092566125265038) (lf 9372026984762365821102)) (node (node (lf 7822230220957885309060) (lf 16913186902) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846776247694688404) (lf 1108007568553853078) (lf 139104127525053)) (node (lf 121506840682645) (lf 8523358271) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 127556637982856) (lf 16175145129)) (node (node (lf 1812127763) (lf 1376323) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 16174948557) (lf 1085498367919587504)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 51133398294557) (lf 1148555359906676926)) (node (lf 2214830105) (lf 1144019871287689390) (lf 12986944728738600452128) (lf 3277117))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 6241755205) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 117659958689846) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 14295916691) (lf 2056419)) (node (lf 1261025489527685128) (lf 11658630518499585654812) (lf 123709890928845) (lf 3383707)) (node (lf 53328528744465) (lf 869299194305052832) (lf 57731139018789) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 15369543813) (lf 131407277777095)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 5302181903) (lf 140203907735783)) (node (node (lf 117108525703317) (lf 123159530176596) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 1540282755446358086) (lf 16712122600)) (node (lf 1286173) (lf 9298023808194401632412) (lf 69825498701903) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 118211393151111) (lf 132506789404841)) (node (node (lf 113261375783055) (lf 15033720928) (lf 113261375783055) (lf 113261375783055)) (lf 7449468943) (lf 62128917192781) (lf 62129856716849)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036711958) (lf 6241869907) (lf 1139548160517701820)) (node (lf 8117414155484147122316) (lf 4228309039) (lf 140202699579599) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 12013707411) (lf 15033761888) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 16175079633) (lf 1085497268139327664)) (node (lf 118207768879239) (lf 12819341499) (lf 51132995575837) (lf 3187075)) (node (lf 2214797329) (lf 1441187619047702576) (lf 123710025113761) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 14832771277) (lf 139104127590573)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 8043744303020015894674) (lf 1859763)) (node (lf 88520954912905) (lf 139101174472891) (lf 123709890863261) (lf 3457297)) (node (lf 106113677893785) (lf 581699) (lf 13134550210374361710628) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 1859779) (lf 1062977070778040484)) (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 15906611405) (lf 1957999)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 1531270608053633044) (lf 16712130775)) (node (lf 87971199107208) (lf 106115557138589) (lf 139103053652125) (lf 3424537))) (node (node (node (lf 78582687194285503361908741) (lf 3408225) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 56630687948871) (lf 9076870068535266394278)) (node (node (lf 918828892453732493) (lf 123155772080156) (lf 918828892453732493) (lf 918828892453732493)) (lf 8707709976289488437388) (lf 16040730831) (lf 132507191861423)) (node (node (lf 117108525670533) (lf 16644735060) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 122609976631495) (lf 17114833147)) (node (lf 51131384602653) (lf 4362592315) (lf 8523604059) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 15638077639) (lf 16175145189)) (node (node (lf 114910844690577) (lf 2031651) (lf 114910844690577) (lf 114910844690577)) (lf 12819226791) (lf 15101206735) (lf 13577312605488242360368)) (node (node (lf 47830433718279) (lf 2031851) (lf 47830433718279) (lf 47830433718279)) (lf 105015642742935) (lf 14967070931) (lf 1720444884831944766)) (node (lf 6375530511) (lf 140200686117051) (lf 1144037465621446862) (lf 3522869))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1794255) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 2064552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 5839167571) (lf 811059)) (node (lf 963853893275631750) (lf 35738222026805) (lf 12839366271999003951132) (lf 3326211)) (node (lf 6510092321) (lf 106115691421873) (lf 123709957996704) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (lf 864779649611399312) (lf 11953868503918561476612) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 13087473688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288702989) (lf 1695823) (lf 69826572574799)) (node (node (lf 99516071190675) (lf 1597547) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 121510330671253) (lf 17114783927)) (node (lf 6107144219) (lf 139101174472861) (lf 1826911) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 14430101703) (lf 9076870067985174806694)) (node (node (lf 3154255887) (lf 1376419) (lf 3154255887) (lf 3154255887)) (lf 3288719375) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 7822122132367603810436) (lf 15772336214) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241173668) (lf 999917328870719638) (lf 17114816699)) (node (lf 88521223397525) (lf 69823350956087) (lf 8523604047) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 127557309087940) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 12080971828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 123709085573265) (lf 132507191877809)) (node (node (lf 3691175943) (lf 2064632) (lf 3691175943) (lf 3691175943)) (lf 1107989974220161174) (lf 1810525) (lf 1148555360443678942)) (node (lf 10551960982613844508686) (lf 140200551866551) (lf 1585320401457348688) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915957412) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 46730922074131) (lf 139650057355316) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 5839151123) (lf 2023651)) (node (lf 10330320810210796666888) (lf 35738221977629) (lf 139103053766869) (lf 3449251)) (node (lf 53328528777233) (lf 869299194305052832) (lf 8634112179769926238370) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (lf 303139) (lf 13758931077) (lf 13208364209916567371814)) (node (node (lf 86321394720901) (lf 139648178307096) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 5436465167) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 2064579) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 990909030104334484) (lf 16712122600)) (node (lf 119857237680274) (lf 139100905906333) (lf 53332690001999) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 14430036103) (lf 15638257893)) (node (node (lf 113809185431687) (lf 1597603) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 9076798001593970114710) (lf 139105000063196)) (node (lf 121506840682637) (lf 4228341815) (lf 140202833862871) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 127557309087880) (lf 16712016041)) (node (node (lf 82814444134824463330082835) (lf 1597608) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622097) (lf 14027432081) (lf 8892402629997261095088)) (node (lf 100615582834835) (lf 4228358203) (lf 53332555767885) (lf 1148553160883421374)) (node (lf 2214830097) (lf 1144019321196298414) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (lf 1044931881915941000) (lf 7315497029) (lf 139104396091597)) (node (node (lf 15944596496389) (lf 123157516910646) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 14698602707) (lf 2056403)) (node (lf 1261025489527668744) (lf 11658617006051033448476) (lf 139103322218709) (lf 3178761)) (node (lf 53330676293657) (lf 106115624206496) (lf 59930162274341) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3195229) (lf 2483101701) (lf 2483101701)) (lf 1466531) (lf 125908377247941) (lf 131407277777063)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 7449862223) (lf 132507192058063)) (node (node (lf 99516071190661) (lf 126458065109076) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834773) (lf 1540282755446358038) (lf 2040040)) (node (lf 51129237069845) (lf 9298010295745849426076) (lf 6510338127) (lf 3522847))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 127007486173319) (lf 16712016103)) (node (node (lf 113261375774854) (lf 15436374118) (lf 113261375774854) (lf 113261375774854)) (lf 91277957943850287122137102) (lf 53331750395921) (lf 62129722499121)) (node (node (lf 1677910023) (lf 16644866148) (lf 1677910023) (lf 1677910023)) (lf 1396146124410372118) (lf 8255152219) (lf 139104060407996)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 9371954918371161194702) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 1695949) (lf 1007723)) (node (node (lf 14161191059) (lf 1376363) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 15101206673) (lf 1007715)) (node (lf 118209782161559) (lf 12685107355) (lf 12839366271999406669900) (lf 3227907)) (node (lf 4362346521) (lf 1441187619047702560) (lf 123709890896033) (lf 3473729))) (node (node (node (lf 9731907717) (lf 123154966773776) (lf 9731907717) (lf 9731907717)) (lf 1433773) (lf 15906513101) (lf 139104127393965)) (node (node (lf 46730922074117) (lf 116561118134336) (lf 46730922074117) (lf 46730922074117)) (lf 8855234388183685070992) (lf 1744981) (lf 1728691)) (node (lf 720660063086346376) (lf 103916399665309) (lf 139103322218653) (lf 3522835)) (node (lf 123705863938201) (lf 680003) (lf 130307766132933) (lf 3342667))))) (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 10268844169) (lf 11275534360) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 14832738445) (lf 69826572574823)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 12544200348022960848916) (lf 16712130743)) (node (lf 87971199090824) (lf 139101174472885) (lf 8265136760400524181660) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 56630687883271) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 16644276252) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 14966972615) (lf 140203773452495)) (node (node (lf 117110136348821) (lf 16913170516) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 122609976533143) (lf 16980599003)) (node (lf 51131384569877) (lf 69823350956091) (lf 69825364418639) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (lf 10846928735012479320070) (lf 14027382921) (lf 132506789388457)) (node (node (lf 6493974569610265067656) (lf 2031779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 16174948559) (lf 13577312604388730732592)) (node (node (lf 47832447000599) (lf 2064619) (lf 47832447000599) (lf 47832447000599)) (lf 135801968320663) (lf 16846151899) (lf 1720444884026638398)) (node (lf 6375858199) (lf 106115691372719) (lf 1144036915530088654) (lf 3359031))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (lf 128104984289445) (lf 1925327) (lf 1941613)) (node (node (lf 1220629) (lf 17047027838) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 6107603027) (lf 679987)) (node (lf 963870385950048390) (lf 35738222026781) (lf 123709890978005) (lf 3350935)) (node (lf 35736342732825) (lf 106115691421857) (lf 123709823778976) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 1008894837687255184) (lf 11953940561512599404548) (lf 57731273482279)) (node (node (lf 15944059559941) (lf 116558433779736) (lf 15944059559941) (lf 15944059559941)) (lf 7315267629) (lf 5436465223) (lf 69826572574767)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 120960574963908) (lf 16577781975)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 53332690034775) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 15503843527) (lf 1908841)) (node (node (lf 5301739535) (lf 12080930868) (lf 5301739535) (lf 5301739535)) (lf 7449485359) (lf 14966972559) (lf 9372026984762366017710)) (node (node (lf 7822230220957885309074) (lf 131955757547606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241173652) (lf 1108007568553951382) (lf 139105067180253)) (node (lf 103914654638235) (lf 4362592303) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 114362498449544) (lf 16712081641)) (node (node (lf 7674638256168252833928) (lf 12215189558) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 132505178595473) (lf 132507057660081)) (node (node (lf 5838659591) (lf 17047683198) (lf 5838659591) (lf 5838659591)) (lf 1107986125593821334) (lf 53332555817045) (lf 1148555360443678910)) (node (lf 10551960982613844475918) (lf 140200551833775) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (lf 8560081976655523119240) (lf 5436448837) (lf 139104396091621)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 14430150867) (lf 2023635)) (node (lf 1261025489527685140) (lf 35738221912093) (lf 121510733455517) (lf 3514795)) (node (lf 53330676293661) (lf 106115624304816) (lf 1876069) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 319523) (lf 15369674949) (lf 13208337187768711561254)) (node (node (lf 95117487743109) (lf 10940022812) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 6375989319) (lf 69826438094895)) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 120960574849172) (lf 16712122600)) (node (lf 119859250954395) (lf 7084401006900703232156) (lf 69825498701911) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 15503777927) (lf 128108608659625)) (node (node (lf 113811198713999) (lf 14228414548) (lf 113811198713999) (lf 113811198713999)) (lf 4228243471) (lf 62128917192783) (lf 1974385)) (node (node (lf 1677910035) (lf 131956428636256) (lf 1677910035) (lf 1677910035)) (lf 1499191) (lf 1794139) (lf 139105000063164)) (node (lf 121508719763613) (lf 69823216705591) (lf 140202833862863) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 127557309071496) (lf 9150666052579048063144)) (node (node (lf 10134659219) (lf 14228455508) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 132506252353741) (lf 1085498367919390896)) (node (lf 118207768879251) (lf 4094124083) (lf 53332555767837) (lf 9408965512754617893054)) (node (lf 4362346525) (lf 1581121) (lf 1585320401323032608) (lf 3375425))) (node (node (node (lf 11342520455) (lf 85771570872336) (lf 11342520455) (lf 11342520455)) (lf 385069) (lf 7315628109) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 12214689846) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14430134419) (lf 2056371)) (node (lf 88520954929301) (lf 106115557187765) (lf 123709890928797) (lf 3326217)) (node (lf 53330676293649) (lf 106115489988768) (lf 13134568226422340206660) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (lf 1859747) (lf 125908377182341) (lf 131407143526599)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 7449731087) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 14227955796) (lf 117108257235077) (lf 117108257235077)) (lf 29140480991253) (lf 1540278906820018198) (lf 2056315)) (node (lf 51129237069837) (lf 9298023808193998979228) (lf 8523620447) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (lf 8412526040113556504708) (lf 127008023044231) (lf 136904835915945)) (node (node (lf 44533509398537) (lf 1335403) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 3691192343) (lf 16644882534) (lf 3691192343) (lf 3691192343)) (lf 1396149973036613654) (lf 6241869851) (lf 2089087)) (node (lf 6375858209) (lf 8523341879) (lf 1008928926708973774) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 1679555) (lf 1941739)) (node (node (lf 10403111059) (lf 1925288) (lf 10403111059) (lf 10403111059)) (lf 11216124826914795126800) (lf 16174948497) (lf 1007699)) (node (lf 118209782145171) (lf 12819325083) (lf 12839366271999406669852) (lf 3252619)) (node (lf 6509830169) (lf 11806208975238779502624) (lf 123709958095056) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 125353990062096) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 14027432077) (lf 8855504637150434525356)) (node (node (lf 46732801155093) (lf 117660629778496) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320592) (lf 51132995510293) (lf 1126035161941164210)) (node (lf 720660063086346376) (lf 139100906021045) (lf 139103053717709) (lf 3277077)) (node (lf 106113677893777) (lf 1614019) (lf 130307766132901) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25460eb83ab07b9 0x254e21285950a35 0xd261a486f106a1 0xd463c28861104d) (w 0xcd2413c30d0699 0x14724aac1230462 0xf2c142495789ca 0x1b7c3a24959878a)) (q (w 0x2576320845092b7 0x214c4afc8671065 0x1dcc407852090a7 0x258e0b989618f02) (w 0xc8a4b2c5990a41 0x25a6181896781fe 0x25ae38585bb0a55 0x1f1a4b6c86b101d))) (q (q (w 0x25c63c0896f90d6 0x25ce181816f0676 0x1bec312497581fe 0x51c0b749778de2) (w 0x25ee343874292f3 0x11ac05380b50191 0x1bbc37a874c816b 0x6b406c819292fb)) (q (w 0x6f41ae8198835b 0x25b43c041998372 0xcea4bfc51d0373 0x260e3a289818dc2) (w 0x1db43b7886f0f9e 0x14723b6c813102e 0x1bd428849858dce 0xcea4c4c735130f)))) (q (q (q (w 0x26360a8898b8606 0x14ba4c7c7250e69 0x21ac43449918e16 0x16ac3b6851c9327) (w 0x14ca4cac4e502a2 0x10b4296c52d0dde 0x3e40b545338b66 0x1064289499783ce)) (q (w 0x1bd44cdc1291333 0x25960a08964933b 0x1ce24cfc5e90c25 0x48428849a18e4a) (w 0x269632a871c9347 0x200a4d3c8eb119a 0x1e424d4c80f10d6 0xc840d587c110c2))) (q (q (w 0x1f0643387d88643 0x116c3bc88650fe9 0x1fd61c389a08ef3 0x21a44d5c86b1045) (w 0x14124d7c5d5135b 0x174a4d8c51b1352 0x20ac2ea49b3904a 0x18a4dac7df0ede)) (q (w 0x215c40a49b7886a 0x25bc3de49b9907e 0x26f643388049377 0x193430149bf904a) (w 0x26ae4d5880e9383 0x20143b588250bad 0x1dcc43487469387 0x10cc31449c59046))))) (q (q (q (q (w 0x20ae416882a938f 0x1f043df49c98fbe 0x174a4e6c3d91397 0xd324e7c8731056) (w 0x10cc29849d18e26 0x1e44430880693a7 0x27560d58507100f 0x1d124ebc6df0e81)) (q (w 0x104428749d9935e 0x2776392873693b7 0x1d124efc4350a59 0x21ac3eb49e1875a) (w 0x27963eb83e093c7 0x1d0c4f3c8690ee6 0x27ae4b787d693d3 0xcba4f6c64f0e39))) (q (q (w 0xbac14249ef8de2 0xadc159833893e3 0x27ce2088516856f 0x1cea4fac2f907ed) (w 0x136c2f349f78912 0x27ee181832493f3 0x1c6a4fec86b10a1 0x280632a89ff8e0e)) (q (w 0x280e47581211249 0x1cda502c66f0e79 0x27ac1f04a078dee 0x1dbe3b787929413) (w 0x116c3d888210ff5 0x1c1438c479384f6 0x2836128834e9417 0xcba507c7070e31)))) (q (q (q (w 0x284e08a8a118622 0xfba50ac6550e35 0x10d400a4a1785f2 0x286e1c387389433) (w 0x1ece13d87670f65 0x1c6a50ec95b0a0d 0x13bc2884a1f8e0a 0x288e386834c9443)) (q (w 0x9441a44a258792 0x8ac4ac83ee944f 0xc541a64a29870e 0x28b61c987389457) (w 0x1d1a517c7290509 0x160c2884a318d0e 0x28d6186832e9467 0x28de229847908a9))) (q (q (w 0x1efa51cc2950509 0x244c00a47bf90ce 0x19d439e4913918e 0x1f0a51ec5851477) (w 0x29064058a3f905a 0x141441a88571011 0x44c28b48098bf6 0x290e2088581106b)) (q (w 0xd22522c393065d 0xf341424a478496 0x278e4f188689493 0x14224f3c9e70e8d) (w 0x20b44054a4b9386 0x293638087149017 0x9d250cc4011431 0x86c1384a4f85f2)))))) (q (q (q (q (q (w 0x199c39e4a518432 0x29562d789de94a7 0x1d1241cc86b1071 0x1bf41a74a578e42) (w 0x1c9c2a54a598dde 0x29762bc85de94b7 0x141252fc70d069d 0x1ec413d4a618dce)) (q (w 0x298e38087188f63 0x21a2532c5751341 0x95413949fd93fa 0x15f45164a678c82) (w 0xbfe14a82fe94d3 0x129c2a1848108d5 0xbfa535c5e50bce 0xd241398271079e))) (q (q (w 0x1904536c25305ff 0x13e40c8854a94df 0x29ce342874694e3 0x29d6175822b04e9) (w 0x29de33b82ef0db5 0x21a453cc95b0a39 0xd3a407c773101e 0x87445888698e26)) (q (w 0xa7c3694a7b8436 0x291253ec65304ea 0xbe41394a45861a 0xe341fb4a7f8ca6) (w 0x27ac1ee4a8183f6 0x1dcc3e3833c9507 0x27ca3b9c3230f7a 0x272c19147c78b02)))) (q (q (q (w 0x2a1e043817e950b 0x6120f6c1ed0ba5 0xeb419c4a89810e 0xeb454183389517) (w 0x2a3e08b8186951b 0xc8a548c4170c0d 0x1c0c38d4a938dce 0x204e4308812952b)) (q (w 0xecc1f04a9790de 0x1c943a64a9983ca 0x1f2e43087ca9537 0x217c3ae4a9d90de) (w 0x2a8600087ad153f 0x180c303829f0d01 0xa6414f82749547 0xe441424aa58d02))) (q (q (w 0x2a7c3fb4aa786fe 0x1fda54fc45b0002 0xc341984aa990be 0x2ab62cb851a9557) (w 0x180a557c9bf0a01 0xd8c1ef4ab18cf2 0x2ad61d683e09567 0xc5e18b87290dfd)) (q (w 0xce255bc6e50671 0xe541424ab98606 0xb1c05e4abb8702 0x2af64d68744858f) (w 0xecc0f2859f13b1 0x1d963b3876493b3 0x20cc28086e30bed 0x1bfa3b3c76b100a))))) (q (q (q (q (w 0x20ac2e6476b8626 0x205e41688169067 0x4445084abf8f9e 0x2b0638f87449423) (w 0x2912561c3130509 0xeb455c4ac58246 0x2b2639386fe958f 0x2b2e2ab81050a05)) (q (w 0xcfa566c2210649 0x26fc2e84acf8f9e 0xc8c4e583dc95a3 0x1b6414c86d095a7) (w 0x2b5e4d585d095ab 0x2b563688ad50d05 0xcf256cc72d0509 0x1dc43c54abf957e))) (q (q (w 0x2b6e25f85d48f17 0x244dc0f91135 0x25a23aec75f0eba 0x26a4556475f86c6) (w 0xfba56ec4e50a06 0x1a0a56fc2c5057e 0x1a0e36986d908fa 0x1f42570c30d0659)) (q (w 0x93c14247d18ee2 0x27ee07f89fa95c7 0x9ea3b8c7710f89 0x1eb413d47c59542) (w 0x1fde3fb845a8f5b 0xa12550c3770509 0x2152572c38f06fa 0x2b9e414885590ae)))) (q (q (q (w 0x292a574c27f07a1 0xa6c1974a4b8aae 0x2bb607f832495d7 0x2bbe09f83bf12e9) (w 0x28261d68a091515 0x278244dc0ff1135 0x77c5774a8b8dc2 0x2bc604a81bc95df)) (q (w 0x1812579c7db07c1 0x7a444f4af58cf6 0x1b843a2489f83ea 0x2be64de878295ef) (w 0x1d663ad87590001 0x51c4bc81b90a3d 0x17423adc4e50373 0x2afc28f4afb8aae))) (q (q (w 0x2bfe09a852095fb 0x5ba332c66515b1 0x140a56cc50315f2 0x21843c24b0195f2) (w 0x5bc581c7db0f0b 0xcfa583c3e1160b 0x2b5c5564b098756 0x1c943a74b0b8b2e)) (q (w 0x2c3e2728aac961b 0x17523e0c7c11009 0x107c30346bb8d76 0xf8c58181729623) (w 0x2c4e07d81749607 0xf7258ac5990ba9 0x28fc1914b178fb2 0x2c660b78a3f8f12))))))) (q (q (q (q (q (q (w 0x2c6e29089ab0ba9 0x1bfa58ec41f0a2d 0x175a58fc4f3062a 0xefc4ca49c99392) (w 0x2c8e1d58ab89643 0x13942ab89c31595 0x2c9635e83e29387 0xf7a593c08b030d)) (q (w 0x7942e84b2985ba 0x2a861c18aa09657 0xe661cc827f073d 0xf8a1cfc9bb0645) (w 0xecc3a24b2d960a 0x11f43694b2f8b56 0x1b743a44b318db2 0x17fc19647498c26))) (q (q (w 0x1c6437586f10e6e 0x35c0964b338e3a 0x1bdc14a832c966b 0x1d0259bc2990e6e) (w 0x6343c94b398d0e 0x21844374b3b8316 0x9f413f83d2967b 0x140018164967f)) (q (w 0x2d0e2d9852a9683 0x2d1627a85af0a55 0x57c5a3c4f70a61 0x57c4894b498e26) (w 0xf242da87509697 0x26a42814b4d8e26 0x251c55049a992ae 0xe241424947870e)))) (q (q (q (w 0x2c040b6437986f2 0xc3c11e832c8713 0x219c41d4b0184fe 0x17c030834e9077) (w 0x2d4625486b2969f 0x2d4e34986950f25 0x1c6a5aac5eb0c49 0xb1412f4b578c7a)) (q (w 0x2d6e02a818496b3 0xd3c1a68b4f16b1 0x1b025acc15d0a62 0xba41fa4b5d90a6) (w 0xfdc1e3837896bf 0x1b743094b6187ea 0x2d9626885e696c7 0x2cf441e4b678af2))) (q (q (w 0x20fe42b883e967b 0x29ea402c83b1009 0x29ee5ac883b82ba 0x2d6626585b30bc9) (w 0x2cea5b4c081151d 0x108c3164b6b815a 0x6025b7c68516db 0xcd25b8c1850052)) (q (w 0xafc1fa4b738232 0x2dde37b832e96eb 0xf0c1e382f30509 0x4b25bcc3f107ee) (w 0x2c39c85750afa 0xf0c1424b7b8006 0x2dfe203844e96fb 0xd2a5c0ca9712ad))))) (q (q (q (q (w 0xcd25c1c70d0792 0x9725c2c0290056 0x976162834500ba 0x28e25c3c66f0e6d) (w 0x15c3144a398582 0xcd41878a389713 0x144a5c5c3f7065e 0xb43034b8d8242)) (q (w 0x2e4637d832c971f 0xfd25c9c6fb0661 0x13bc5c64b958586 0x2e66161874e972f) (w 0x2e6e32284db0db1 0x25cec489014d 0x24459d47658eca 0x2e7e0ea81a90356))) (q (q (w 0x14b25d0c5af0a59 0xba45504ba38b6a 0x2e9e12d834e974b 0xfdc1fa83c71541) (w 0x2eae1ad83d29753 0xd2a524c3cf1491 0xf3c3a78bad8592 0xd3a5d7c70d0e4a)) (q (w 0x2ec61868827058a 0xf7c5d9c9e30e8d 0x2ec41424bb58d0e 0x18525dbc6eb0e52) (w 0x2ec45d54bb98bd2 0x10dc22a4bbb904e 0x2bae5758330977b 0x59a4c8c5b51321)))) (q (q (q (w 0x2ed25dfc0050006 0xd225e0c5ab0766 0x1d5a5e1c2410742 0x1f8c3f04bc58d0a) (w 0xd225e3c3df0fc3 0x2a5c28e4bc9857e 0x2f2e2d58b2f152f 0x2eee1868bbb065d)) (q (w 0x2ebe1868baf154d 0x11525e6c6650e9d 0x1d1a5e7c4db0c72 0x218441e4bd1967a) (w 0x20ee19b883a907b 0xa12430c5750a21 0xe725e9c38b06f6 0x2c321cec27d0502))) (q (q (w 0x1d3a5eacbd30586 0x2f241fa4bd78dee 0x13944d44bc9878e 0x1e763f1879c9353) (w 0x19925e7c437179d 0x2f663aa87510d46 0x103c22d8aa90fcd 0x2ea45d28b789553)) (q (w 0xe0c17983f6974b 0x2f6e37986089753 0x197c39b4bdd8e6a 0xfc41978b8b0dee) (w 0x1bac3aa4b8b870e 0xc440b347538ea6 0x16c1634755861a 0x97610d825c80b7)))))) (q (q (q (q (q (w 0x1ad2163c21d0631 0x198435643198cc2 0x110620084408d5b 0x1aba358c6610d61) (w 0x10142f646af8cc2 0x13ee20184fa8bdb 0x982210c3ff0841 0x86c12f42618436)) (q (w 0x1ace33086b284bf 0x1a0233fc65f0cfd 0x86411e46818cbe 0x8ee10c823a847b) (w 0x28e211fc219047d 0x19845a846b58432 0x19b632c866c9473 0x922123c217048d))) (q (q (w 0xfe42074217842e 0x103e1fd84288493 0x1032214c3fb0855 0x196c34c440d87f2) (w 0x85610a82288857 0x2d5a114c07714cd 0x54458446998e06 0x2cde1c88b3694cf)) (q (w 0x29aa53ec2ef14f9 0x197c5524a6b87fe 0x2a961418b008cbf 0x28a2580c65b16a5) (w 0xcdc53d4a298432 0x2d600780b494f7 0x23b1c7630001 0x1da401240018ec2)))) (q (q (q (w 0x3563be80d4804b 0x9ea3b0c7a904f5 0x1ebc13d47698f56 0xaf63da82bc84f7) (w 0x116a3bec7f308b5 0x1fec22d47a98ff2 0x116e3fe845a8f57 0x1e5a374c85d0dd1)) (q (w 0x219c374479790d6 0x1dee42b877a8dd3 0x1e2215ec8570579 0x20b43cd4789905a) (w 0x1e563f187948f37 0x1d8206ac7e301a9 0x218c3be476190c6 0x1ebe432881c8efb))) (q (q (w 0x1e8a3b4c8650ed1 0x217c3f347a390be 0x1f8e42f87ec8f6b 0x23f3c84d0fd1) (w 0x213413d4001909a 0x1ea642687a884f7 0x1d8a3f4c8210fdd 0x20843d547639042)) (q (w 0x1e3e3ea878e8f57 0x1dda3d3c7d50f4d 0x1f543dd47778faa 0x118e23180148f77) (w 0x52201c4030029 0x243400a43ff87fe 0x100620080148fab 0x52202c4050029))))) (q (q (q (q (w 0x11a400a445f88be 0x1fb646a801488d3 0x523f7c9050029 0x245c00a47f3922a) (w 0x1fee48780148ff3 0x523fec9070029 0x242c00a481d91de 0x20b644680149043)) (q (w 0x52426c9090029 0x21ec00a485791d2 0x56450801490bb 0x11aa009c01308d5) (w 0x24235485f916a 0x3e007846a8013 0x17b2235c8c110bd 0x22fc3ea45ed843e))) (q (q (w 0x101610f84048fab 0x1fba3f6c8ad0fd9 0x23243f947ef916e 0x1fe646587f88fe7) (w 0x1ff23fdc8c30ff5 0x22c440e47fd9172 0x208645e8820903b 0x2132416c8851059)) (q (w 0x22bc42b484d9176 0x217643c885c90af 0x2f5200ac8970029 0x1c4c53d43e587ca) (w 0x2d600180b490bf 0x100a431c075179d 0x144428b84f30832 0xc143e248658aea)))) (q (q (q (w 0x105c22b47c5860e 0x244a433c4db0c8a 0x2514004800f0026 0x5640aa83fe90d7) (w 0x5640aa891290f3 0xeac0a8833a90f7 0x94c3888628911b 0x22863e8833a912f)) (q (w 0x16dc00748b590ea 0xa8439c48bb8b62 0x1bd4460c67f117f 0x144428b88c38906) (w 0x8fa46ac5751312 0x19041148271052a 0xe6c19748e984aa 0xe6e37b872d15d6))) (q (q (w 0x1cb611983110661 0x1152477ca491445 0x1e4a482c4db0ca6 0x17ec32c828f08ea) (w 0xb341e849078bf2 0x24263928a9b0ea2 0x242e2d485a30f55 0x24361d983ab11f5)) (q (w 0xcc2487c3031119 0x245e18689158462 0x29ee52c82510805 0x177a460c8c10e69) (w 0x120c4604b518996 0x263c3928b538a1e 0xf3435a4b578aea 0x25dc13982710696)))))))) (q (q (q (q (q (q (q (w 0x94c386869b0c76 0x72c5b581ce97ab 0x2632057c1cf015e 0xe7e1d58303073e) (w 0x2dae34d82530c49 0x2f4c1f283cb07e9 0xb9c1788b7c87cb 0xfd2178c3f707e2)) (q (w 0x2f4c1738b7d878e 0xf941f842f185e2 0xb0416580c687cb 0x2f7e01a832c818f) (w 0xa14552caa5061e 0xfdc1f88b370582 0x1f942064be19716 0x13a42738a9e97c7))) (q (q (w 0x2f9657c8508953f 0x1b8c19a82210bf5 0x2f9e284850101ce 0x2f9a5f4c29f0cfd) (w 0x2fa25f3c9bd12be 0x1ce41968be9890a 0x2fae37586f10e6e 0x1efc4de8a610645)) (q (w 0x1ce414c8a2e97db 0x1c943a84a2f8e7a 0x2f861c38be097df 0xcbc01a829f0479) (w 0x1cf439c86f7065a 0xc3c552832e97e3 0x2fce09c875c954b 0x116a52bc59114ad)))) (q (q (q (w 0x1afa5fac4b70976 0x1bd42984bf78cd2 0x2fee2c985d097f3 0x19b63d5884b0cd9) (w 0x164452b89ad0ba1 0xc2c19d484b8a9e 0x16442e84bfd8272 0x2fba600c54f17ff)) (q (w 0x153c5fd4c038e16 0x3b409b816e97f7 0x301e242867e980b 0x26f44c9895b0a05) (w 0x30262e888251046 0x12b4605c5b910d5 0x30363858b0d1806 0x25bc28186e70675))) (q (q (w 0x5bc3c18781137a 0x1ca439c4c0f827e 0xdd413d87d29823 0x6000877e86eb) (w 0x1d1a3bfc55117fd 0x113a5ffc3bf0b3e 0x49c2884c138862 0x305e2428738982b)) (q (w 0x306639289dd181a 0x21aa60dc42d12d5 0x277439c84850ada 0x15fc4ed4c1d8e4a) (w 0x3640948a18983f 0x16e42a585110a56 0x306c60f886b0ada 0x1c2c39284ef118e))))) (q (q (q (q (w 0x308e07487629843 0x30962f486870c25 0x309e2118433127e 0x1fe2614c6e10671) (w 0x30ae4a48009001e 0x30b604a807d019d 0x175a617c4c9019d 0xee43a24c318976)) (q (w 0x2fce0a18bf28773 0x72a619c13f0675 0x260a61ac8750f3a 0x20bc41187d11326) (w 0x2d2e0b08b4a9307 0x30de15582af0e85 0x30e61fe83f90a01 0xaac1548c29186d))) (q (q (w 0x130c3be87fe9853 0x1c3c219852a8987 0x30de277852e8fff 0x86c33082c9154d) (w 0x1eee3dd845a8cc3 0x185a000c0010211 0xaa45dc4109809a 0x102454f4c3b855e)) (q (w 0x30e661c85030a12 0x127624b849d0c25 0x42261ec3871469 0x1a6c36c41098096) (w 0x31062f485f6987f 0x2b82621c18f0399 0x3a42b14c45870e 0x1ea43ae881f01da)))) (q (q (q (w 0x1bdc39c40e98fee 0x1d02623c3870666 0x1d1232ec65d0cb6 0x17da624c3a70e46) (w 0x63c0e54c4b88ee 0x313e2198622989b 0x1d02628c69b0c72 0x314e2cd85d50926)) (q (w 0xffa60ac4ef1829 0xab46214c558072 0x8f633b823c9887 0x1d1262bc4ef13a5) (w 0x86462a4c598742 0x108c2c6852c98ab 0x31761d783e098b7 0x2a6a62fc7230e85))) (q (q (w 0x19dc4ee4c618d42 0x1002632c39118c7 0x95c3124c678026 0x3c3fe4c698d3e) (w 0x24b649680130012 0x14ba635c3c707dd 0x14c2636c7131696 0x31be389843502c2)) (q (w 0x21ac2698411089d 0x14ac29885b900a6 0x10d4277870b1836 0x3126624879298e3) (w 0x31ce3c287db07b9 0x31d62c2857110d5 0xcea63bc7290e75 0x2a2e4b789931516)))))) (q (q (q (q (q (w 0x2f3263cc95917b1 0x2f3617982e912b2 0x1d0263dc9930e89 0x10cc22a4c7d8d0a) (w 0x21aa640c63918ff 0x1cda641c4c709a6 0x12442e84c858e52 0x2a9c33b8736990f)) (q (w 0x17c0b14c89850a 0x3152645c52f0a56 0x1bcc3114c8d801e 0x1f444214c8f8e9a) (w 0x1eaa649c3391923 0xcfa64ac59b0b22 0x16443fb433f92e2 0x3e460445918b36))) (q (q (w 0x4c6154c978aae 0x21d43a349499292 0x1f3c3c4816a9857 0x326e07c8c0e9933) (w 0x32762aa84bd0bad 0xbce17982e90509 0x327e10e82190659 0x326a650cc6512b1)) (q (w 0xd442ea4c9b8aae 0x1be43144ca382ea 0xe1419a4ca58a6a 0x10b421a8c66994f) (w 0x4c00787fa98cf 0x25bc19d4ca99282 0x1002656c7d71957 0x13bc4cd4caf822a)))) (q (q (q (w 0x32ce219852c9963 0x114a65ac07108a9 0x175a65bca370842 0xeb45454cb9905e) (w 0x2bce3c28af29517 0x32ee09a89830ba9 0x17b265ec4a308a9 0xb422645ed8cc6)) (q (w 0x1084226466388aa 0xeb454589e4997f 0x330608a851293cb 0x17444dfc9bf0a05) (w 0x2f7e5ef832e9987 0x2a6c662c2cd0d61 0x305c4ee4cc79806 0x105426a844e982f))) (q (q (w 0x5842964cc980fa 0x13dc2014ccb886a 0x17444d68740999b 0x2b563508ad4935b) (w 0x333e33a857f131d 0x33460938ae5065d 0x334e2cf83b313cd 0x317266ac4a50d65)) (q (w 0x30ec1f04c5d85aa 0x4fc1d5833a9877 0x127624e85d499af 0x175a207c04f081d) (w 0xeac0e74c87990e 0x90c19c4cd9827e 0x91419e43398752 0x1eb43b18bf319b7))))) (q (q (q (q (w 0x123c3094cdd8f62 0xf8a24ec49d0926 0x16742ea4cdf85b2 0x338e125834a99c3) (w 0x188a672c5b90a55 0x3142673c69b0c72 0x18ec5b54c518e16 0x2c2609f8b0896d7)) (q (w 0x33a620580fd0a11 0x2bea071c0e309f5 0x46419744fb83de 0x33ae26285e495f7) (w 0x1102676c6e910d9 0x4740c34cef894e 0x1c345864cf18102 0x33d62ec873899e7))) (q (q (w 0x145a67bc66f0e69 0x1c341f24cf98aea 0xbcc5be43e58792 0x2de65bc837b17a6) (w 0x2e9a67dc8730e8d 0x21543624ba78e22 0x33fe0ae818099fb 0x2f36384869b1799)) (q (w 0x1b6a5c4c0551711 0x25b428e4d018ce2 0x1472682c8231a07 0x34142e84d078dbe) (w 0x342633385f69a0b 0x2772685c15d0a5d 0x1a8c5e983ef0d96 0x155c4d446cb961a)))) (q (q (q (w 0x343e4b689569a1b 0x29642984d119006 0x12fc3634d1382ba 0x345e03a84029a2b) (w 0x239a68cc6490e35 0x167c5184d1b8e02 0x25641f84d1d8766 0x13240644d1f9752)) (q (w 0x60402981869a43 0x349636f8d049a47 0x922693cb930c0d 0x26a23f2c7590fca) (w 0x4144d44d2982a2 0x270e0f789c29a57 0x2eb258ac1e51629 0x13bc2984bad859a))) (q (q (w 0x208c36f8d029a5b 0x1b2a681c5d513b2 0x282c46c46cb9942 0x1aa45eb8b829a5f) (w 0x160c4d04bd784ae 0x2af42e84d31871a 0x34ce3468740957b 0x184a69ac29907dd)) (q (w 0x185a69bc5211372 0x27f435f49b99372 0x34e6277850e93fb 0x1d4a69dc4170a1d) (w 0x343c3c04d3d8586 0x34fe2d589a89a1f 0x1b6a6a0c5750e79 0x6840e54d4389b6))))))) (q (q (q (q (q (q (w 0xbc610582f09a8b 0x351e2f486310bf1 0x17926a4c4eb1a09 0x15042814d4b89b6) (w 0x51c28f45418a72 0x353e18183229a9b 0x354628780370a21 0x155c5f2cbe502dd)) (q (w 0x31526a9c0f903d2 0x355619a832f0622 0x5ba6abc0f702dd 0xeac1f04d5983ea) (w 0x357607c875a9ab7 0x357e07c85570a11 0x35862cb83ad0ed9 0x2b6a27dc59709f5))) (q (q (w 0x7646824d6383c6 0x359e0a88d658b32 0x145a6b4c4db0bbd 0x17826b5c1250832) (w 0x10bc3114d6d89ba 0x35c638486a71adf 0x1d326b9c2330669 0x6626bac7090d36)) (q (w 0x13142f040a18142 0x1c3c62741998b66 0x35e62db87529aef 0xc8a6bdc41b089d) (w 0x1c3c2984d7d820a 0x360614f823a9aff 0x1ce26c1c38d0e79 0x22c0c14d85871a)))) (q (q (q (w 0x274e38789d29b0f 0x32fa6c4c4170a25 0x136c33a8cbf8cc6 0xe2c39b4d8b9a86) (w 0x3326c6c67b0e4a 0x228440c4d8f83fe 0x1e041818caa9143 0x133626685e49957)) (q (w 0x14c241bc771106d 0x14ba6c8c52f094e 0x260c2e84d938e0a 0x36560fa83ab027e) (w 0x357a6cbc3031865 0x144a6ccc7d9137a 0xf726cdc5110902 0x77c2e84cad995a))) (q (q (w 0x365e1df8d969b3b 0x15cc28b4d9f8fa2 0x14ac02f852e9b43 0x3696241867e9b47) (w 0xf8221dc43b0a59 0x36a61d58da783ca 0x36ae38284ef1b45 0x72c6d6c79b0f9d)) (q (w 0x36be09f8cd70756 0x14c26d8c66f0c09 0x214c35f4db380ba 0x1c7c37448538bee) (w 0x1d3466287509b6b 0x234e4d288d29b6f 0x2b6a6dcc4ef183d 0x46c5194dbb83e6))))) (q (q (q (q (w 0x115a6dfc4ef1b7b 0x1bd439c4dc1898e 0x1bac37a8da29b87 0x72c6d6833a9b8b) (w 0x372626885e09b8f 0x372e2688413089d 0xeac6e6c1dd07b9 0x374620b85169b9f)) (q (w 0x43418884f701c9 0x29540074dd382ae 0x13cc2884a558a66 0x32163378c849bab) (w 0x10ea6ebc2c10dad 0x372c52a443b82b6 0x295603a815b086a 0x181a6e5c4f31b11))) (q (q (w 0x16bc52d4dd98bd6 0x128c252875294b7 0x377637a87349bb7 0x377e23c847d0a1e) (w 0x378638784330c55 0xc0c6f1c3ad0675 0x24426f3c1471bcb 0xa8434048d391a6)) (q (w 0x37a631f871a8d03 0x1b0a6f5c29515e9 0x1f446154ded90aa 0x37be27b89d29857) (w 0x1c5a6f8c9af0e8d 0x2740674df38c9e 0x1c941c98b869beb 0x37e626386d89bef)))) (q (q (q (w 0x37ee36d84a50da5 0x131c32284170899 0x10bc22a4dfd885a 0x38060f783dc9bff) (w 0x1d4701c4a3089d 0x1742702c15b0a5a 0x4845104e078b32 0x34e620b8d389c13)) (q (w 0x180a705c4f50a5d 0x1c945a64e0d8df2 0x181c6c08602969b 0x115a707c6f91b03) (w 0x94c1384e1189b6 0x38560878dca9c27 0x56470bc0750309 0x386e317871a9c33))) (q (q (w 0x263a70ec5750a1d 0x94c1a74e1f8aea 0x388e09083309c43 0xb601680370305) (w 0x1c4c02a80571a25 0x389e23085c29c4b 0x346269acd3513b9 0x4341984e298e0e)) (q (w 0x22c0c24e2b8466 0x31862db8c609c5b 0x64627c819101c9 0x113a27cc2331555) (w 0x120c2104aab80fa 0x2b52717c44d0cc6 0xcf256ac45d0996 0x4c3f74e31930a)))))) (q (q (q (q (q (w 0x2486490800f0012 0x14b4297843f1999 0xb0c3594ccd8e1e 0x8cc187832c9c67) (w 0x27c617089f09c6b 0x2aec34f82e50da5 0x1c441a54e378e7a 0xdc28684209c73)) (q (w 0x2b2c0ec8ad09c77 0x1c243114e3d8aae 0x315e3878c569c7f 0x18aa3b5c7110ed5) (w 0x1e4a720c69b0e12 0x31da721c3b7077a 0x1d9263bc2851576 0x296a722c0f3020e))) (q (q (w 0x3a52dc56909ea 0x33ca723c4c509a2 0x261419d4cf39492 0x39264b6896f028e) (w 0x1cd4150835b0509 0x246544e4b8e72 0x74c6ab49419282 0xc4013826a9953)) (q (w 0xd4014826a804f 0x1f163e283229c9b 0x339638584f519c9 0x276a727c15d0a59) (w 0x12c43584e518ae6 0x123c2144e53859e 0x395e2cb8a789cab 0x39663e7881712ad)))) (q (q (q (w 0x26a272dc98d02a2 0x31cc0b74e5d8a9a 0x397e1e38ce298e7 0x2452730c15d0a61) (w 0x58450649158252 0x398e2da8e4e941b 0x9c248bc11d122d 0x592732c2310052)) (q (w 0xd2c1b0825101be 0x39a60eb83dc9ccf 0x147212bc25716a9 0x38940c249d793ae) (w 0x39ae37e833096ab 0x39b62bc867f0e6d 0x362255fcabf0a39 0x1c245864e6f89de))) (q (q (w 0x313a739c69b1ce3 0x20f430a4c4f8bd6 0x2f465e886149ceb 0xeb473bca9d0e85) (w 0xdde1bb8e349cf3 0x2ea4550895916bd 0x1cc0be4aa19a3e 0x105c28a4b5f82b2)) (q (w 0x347e0ef8e069753 0x17526fcc6a11bf1 0xbdc1394e0783be 0x1224151867e9cf7) (w 0x39fe045817c9cfb 0x15546184e81826a 0x22ae4d288aa9863 0x179a741c6a317a5))))) (q (q (q (q (w 0xecc1ee4e858946 0x3a2623885629d0f 0x314c24786df1559 0x95e3888256891f) (w 0x2c32455c8ab1189 0x275a462c70d0792 0x19fa5b7c52116de 0x55c6f74e8b8532)) (q (w 0x1b6c25283189bdf 0x19dc39e4e8d8da6 0x19d426b86da9d1f 0x3a4e27788609d23) (w 0x2ce274ac38d1479 0x120471d4e97967a 0x364e2778d929c77 0x377a5b5c70916d5))) (q (q (w 0x1c4c5064ddf88f6 0x30963188c24941b 0x344a1cdc7250735 0x77466c4d138e26) (w 0x305e3928c1699b3 0x2b5262ec1e118b9 0xc474446788ce 0x19b632c866c91d3)) (q (w 0x334a56ac70b198d 0x1c445eb4cc783ca 0x334e0ee8dae97af 0x340a64bc1e9192d) (w 0x18ec71b4d038b2e 0x4bc00281329b5f 0x170423285c4825f 0x189c376862a8267)))) (q (q (q (w 0x17161888e2a8b83 0x2f5a313c07711d1 0xdc65b462b879e 0x22444048e988a6) (w 0x1dc4894bd791c6 0x35c5a34e2b91c6 0x38de1158c44968f 0x3a662a7855508b5)) (q (w 0x3d645580f51845 0x28b2611c0131919 0x160c093839316ee 0x1cf473e81bc991b) (w 0x3a7611383249d37 0x1b6a3f2c8ab0fc9 0x28b217ac67705ea 0x1bfa74fc7270ae2))) (q (q (w 0x120c39e4ea18bda 0x25bc4b68e309d47 0x3a9626e85e69c63 0x17ea328c65113fd) (w 0x5ba41bc325106e 0x2adc30a4d0f9a1e 0x3a9e15782ab156f 0x1cf2754c2c319a9)) (q (w 0x1472755c6770722 0x80c2f34ead8276 0x19fa757c4db0aee 0xc0984eb188fa) (w 0x19a42fb4eb38016 0x32be0948cae8bef 0x3ad60ab810d0301 0x266a75bc209030d))))))))) (q (q (q (q (q (q (q (q (w 0x253275cc9150dfa 0x17453f867f0e6e 0xffc0458a150306 0xc441158d9b0a26) (w 0xcd437886f70dfa 0x4846b9832f193e 0x3aee4d2894c9ae7 0x35ce75c8d73070e)) (q (w 0x3ae60ec81e310ed 0x1b12742ce850bc5 0x34ca15ac2a9056a 0xa3c3364d338dbe) (w 0x2ce2147c6bf0d8a 0x7c466f466d935e 0x174030852c935f 0x14c02b852c99bf))) (q (q (w 0x11d433587929d7b 0x11d645585fb0bf2 0x2d1638784331689 0x1d02555c4191555) (w 0x275a75fc7210b42 0x1472760c1410b56 0x10a2761c1410b46 0xc144b344298fe2)) (q (w 0x259e37c85148fe3 0x1742762c1dd02e5 0x2cea763c5d508e2 0x22ac5cf4b3b9156) (w 0x2c064558b00973f 0x1d62483c8ab120d 0x22ac54f47599156 0x1d964558764953f)))) (q (q (q (w 0x1d8a3aec8ab0eb9 0x22ac3d847639156 0x2be45580ae8f63 0x1eb23d9c8ab0f65) (w 0x22ac3b047ad9156 0x1da645587688ec3 0x30e213dc8ab04f5 0x22ac6244c399156)) (q (w 0x1e4e45587929893 0x3a21bac8ab06e9 0x22ac00040e99156 0x2fce4558bf28003) (w 0x390a66ec8ab19b9 0x22ac3e24e439156 0x22ae4558e448f8b 0x1b6a722c5430b7d))) (q (q (w 0xecc6e64ec9896a 0x42c08b89129b9b 0x2bdc0f28ad29d97 0x116a766c3b30b3e) (w 0x1e9410b4ecf9d8e 0x1ea440f47a58ec6 0x1d92769ce891da3 0x3bc0e581cd008e)) (q (w 0x7320cec101033a 0x22ac0c781cb008e 0x206c0ce8e8901e6 0x124c22d877d0f1e) (w 0x196c2e885d51d8e 0x1f7c41587d70f2e 0x67631a8c4e808f 0x1e4a32dc7630f61))))) (q (q (q (q (w 0x3b1c16cc4c305b2 0x234c023481b8baa 0x1d143918ecd07ba 0xecc3a381e514ae) (w 0x18fc4ff40478b3e 0x27fe4bb834e9157 0x1892627c0ff15a5 0x3a262f582530c6e)) (q (w 0x3b3643a87e107b9 0x11e0f283b3008e 0x1bac37b824b069d 0xa1276ac73b18ee) (w 0x1bdc394834f0496 0xa5436a4ed78dd6 0x18c45e84ed9853e 0x1dd25e8c5e90d0e))) (q (q (w 0x310a3bac06b0eb2 0x1d8c3ae87b10f1a 0x1eb43d182469887 0x1e8e2cb8c08848f) (w 0x3b6e2c7854f1985 0x116a76ec1471a1d 0x39dc55c4edf8eca 0x39de1218695077a)) (q (w 0x13dc389815f0a5d 0x3b8e33786da9dc3 0x161a751c4811d45 0x3b9639b873d0e4e) (w 0x9b2741ce831619 0x1cd2773c2730056 0x3dc4514ee98dee 0x190431248a381fe)))) (q (q (q (w 0x2b8a775c6fb0de2 0x3bb62e08ae38436 0x56c66f8ebd136d 0x1bbc0ae834c9ddf) (w 0x5046874ef18dfa 0xe5a77ac1dd1de7 0x2b0a77bc27d0502 0x2b0e1a488ef0496)) (q (w 0x29277cca490ead 0x27ac4a840a58546 0x35f24f5c3ab0676 0x1c447104efb86da) (w 0x106408f85169c43 0x145c014844e9dfb 0x51c19d4eff8832 0x1c447444f018606))) (q (q (w 0x3c0e3e8898c9d13 0x61a782c15d069d 0x5c2783c18501ae 0x1c1468c4f098f16) (w 0x3c36324871c9e17 0x3ada419c83310b1 0x1e246544859823e 0x3c3e08f81869d6f)) (q (w 0x10a2788c1470a41 0x108c57f44298eca 0x1c443168aff86a6 0x3c5627686e89e27) (w 0x2d6a78bc11702f9 0x43c0c14b5b80ba 0x5740c24f1982ae 0xdc06c84009e37)))))) (q (q (q (q (q (w 0x7d40a389e49e3b 0x42c20049e58b2e 0x5fe0fc817f022e 0x354278fc4ef1c39) (w 0x3c8e2ba8f2189de 0x3c961d981dd07c1 0x91a793ca590a5d 0xa4c2fc4f298cd6)) (q (w 0xdac3d94f2b8522 0x272c1ed4f2d86ca 0x3cbe0fa83e09397 0xcb246fc65511bd) (w 0x1846d94f318de2 0x3cce4b78b229b67 0xcba541ca831e01 0x22d43a34f358242))) (q (q (w 0x51c1d68d61130a 0x237c38e4f378b2e 0x19ac334879291bf 0x3cee4c288b49e73) (w 0x1b4a036c06d0309 0x165c7884f3d8ca6 0x3cfe03282729e23 0x3d0609d81450ec9)) (q (w 0xe9e1d883a70f61 0x360a7a1cb6312f5 0x49458e4d838afa 0x1124221860a963b) (w 0x112636e86148887 0x3c5a7a2c6871672 0x26144464f1780fe 0x3d1e4b6859902a2)))) (q (q (q (w 0xae615882b90c29 0x1e4a7a4c11f0305 0x1d727a5cc5d0972 0x237c4a24f4d820e) (w 0x1024625850091bf 0x1ae0f8806a928b 0x1ea63d4881f0ac1 0x30f462280350259)) (q (w 0x3d3e1c38bf09897 0x2aa27a8c3ad0e85 0x147c0b88497003e 0x141423989570a82) (w 0x1f4a2a0c4e50a06 0xca213dc37304f6 0x1aa1b9c36b044a 0x136c226406b808a))) (q (q (w 0x191436d47d38c72 0x4645224f538cde 0x3d5e1c383f69eab 0x2f0e7a28bc31461) (w 0x18a25dbc8df176d 0x31641a64f5984b6 0xa127adc6eb0e3e 0xd3c1e183c70436)) (q (w 0x39027aec8df069a 0x8247ab4e418c72 0xee639183b89ebf 0x1d1424c872108b5) (w 0x1f9c12444998e8e 0x15862398561103e 0x182a3f3c70d06a5 0x1eb240fc66f0c8a))))) (q (q (q (q (w 0x1f927b0c3a5075e 0x3d8e281850508e6 0x3d9638683c917dd 0x3d9e38683c90ea1) (w 0xf727b4c6f30c05 0x25620d1c1a70346 0x237c14241a791be 0x2d646f80b4850b)) (q (w 0x28a24acc8df14d5 0x237c3414a2991be 0x29ae46f8aba8d07 0x2a8a55dc8df15c9) (w 0x237c1bc4aa391be 0x2b9646f8b6086f3 0x1ad25b0c8df1749 0x237c52446b591be))) (q (q (w 0x2e9646f8bd29493 0x2eba553c8df154d 0x237c4774baf91be 0x2f4e46f8bd491df) (w 0x2f82004c8df0011 0x237c5174bd591be 0x3e46f800e945f 0x22ea009c8df0025)) (q (w 0x237c64448bb91be 0x31e646f8c7897c3 0x1b2a644c8df19a1 0x237c17946cb91be) (w 0x2a8646f8aa085e7 0x2f32650c8df1941 0x237c5bc4bcd91be 0xf9646f83e496f3)))) (q (q (q (w 0x2952633c8df18cd 0x237c1784a5591be 0x334646f8e4a85e3 0x27c2679c8df19e5) (w 0x237c6d749f191be 0x391e46f8e469b5f 0x308a63bc8df18ed 0x237c76a4c2391be)) (q (w 0x3b5646f8ef89c97 0x2b8a776c8df1dd9 0x237c7414ae391be 0x2b0e46f8ac29d07) (w 0x1ec246fc8df1dad 0x2eb476a4ed78752 0xe1c64f8bd49df3 0x4c00788209ed7))) (q (q (w 0x190422648218012 0x3560c480d49edb 0x38427b7c0e7164d 0x177a7b8c08b0ca6) (w 0x194c26d8e111c76 0xfdc17581a69ee7 0x8641984f7587e2 0xc3c4f84f77843a)) (q (w 0x327c19a832f1452 0x328450b4a29870e 0x2400987ec9943 0x69c4f883f49ef3) (w 0x3dee7ba838b06f6 0x32861c38c9f1941 0x29d4358861d04d5 0x1d3413e82eb0456))))))) (q (q (q (q (q (q (w 0x11946508beb0cfe 0x1214104817b0b0e 0x327c4ee81191eea 0x1c941c387f51452) (w 0x27c40d383ee8c3b 0x18741bb8c9f1b1a 0x1ca4736461d870e 0x2cdc4f88a2f06ee)) (q (w 0xe1c7ab89f505c2 0xfc41e189f0966f 0x27c45be4e6d87ee 0x2df6736837b174a) (w 0x28d27abc5e90bf1 0xc3c4844baf975e 0x2ebc1978f7d8de2 0xa141898e669eff))) (q (q (w 0xea733c70d1586 0x19346934f81812a 0x18dc6ec4d278466 0xd941b587b09bb3) (w 0x3e160fe8b269f07 0x2a9a7c3c08b1209 0x19bc3054f898d46 0x17a42fd4f8b8c8e)) (q (w 0x8cc7be83309f1b 0x3e4612682709f1f 0x3be6392870d1df1 0x1cec04d809d0cfd) (w 0x29ac39e4f93837a 0x3e5e53589a09f2b 0x2a9a6a1c6531a85 0x28d47bb8aeb1df2)))) (q (q (q (w 0x29246714ef9861a 0xe3e51a838f1576 0x33427ccc25114bd 0x1c947cdc751079e) (w 0x5645134f9d8e1a 0xb941778284944f 0x14e42d487a89f3f 0x5046544fa188e6)) (q (w 0x3e961198ae09f47 0xcd44f7822b1eb9 0x22c7b98d869f4f 0x1bdc1198f929f53) (w 0x3e4e1c9832f066a 0xfbc17082eb1ccd 0x12a43a64e678792 0x16fa7d5c441094e))) (q (q (w 0x3eb65f78b0d095a 0x263a561ca491585 0x1a8c7ca4faf8cee 0x1a8c36b46c98d92) (w 0x11ec1bf8aa71f3e 0x1c9433a87350e6e 0x3ec61158ae09f2b 0x24009800f0029)) (q (w 0x9d414d873c9f67 0x3ed632982ef0cee 0x115c02f86410881 0x3ede2db85db089e) (w 0x87410d8a5f1161 0x444091882c94bf 0x171442e48839106 0x1cc042807f10fe))))) (q (q (q (q (w 0x3ee62038f7090ff 0x3eee26d86530db1 0x3ac27dec8170a35 0x22c229844f0c9a) (w 0x3efe0118f629d63 0x114c227865309c1 0x35618380d49f83 0x1f9a7e1cba507dd)) (q (w 0x1ac454d47e78df6 0x113c32084c50bb6 0xbbc3694fc588a6 0x3de27e3c63b0d36) (w 0x4d47164f79801e 0x3f2e1e182849f93 0x3f367368bc91749 0x225a7e7c30d1c41))) (q (q (w 0x3f463208e210df6 0x8ac05186f713ed 0xcd40de832f1f26 0x311446440a392aa) (w 0x2ddc50d48c98432 0xb9479f49f7870e 0x9d25bbc16d0496 0x8cc1bb864d13e2)) (q (w 0xf1e1e38fca9e7f 0x9aa7c9cc9f166d 0x85a7e5c24d00e6 0x3f43b242178f4e) (w 0x1a3c3a147a781da 0x2a9c160826a9fa7 0x95431b82709fab 0x3f663b284989faf)))) (q (q (q (w 0x2c0440d8f2b07bd 0x206e2f487470d2a 0x257c4de85e91289 0x3f6e39087a89e57) (w 0x3da20deca6b0379 0x3f7667b86470cde 0x3f7e773823f04d9 0x3e127f0c1fd1cfd)) (q (w 0x15f47ce4fe38232 0x2b9417083789fcb 0x39b60fd8ae59cda 0x224a7f3ca390c49) (w 0xe3a7f4c8a701f2 0xe3e186894f0e1a 0x1b127f5c40708a1 0xa5c5244fed95ce))) (q (q (w 0x3fbe386834b04d6 0x25327f8c5991271 0x3fd60738ff3948a 0x361c7fbc91710f5) (w 0x39c7fa8fe91ff3 0x28044754ff59402 0x28e27facff51ff7 0x38847758349059a)) (q (w 0x34127fec2531fa2 0x30f44a64fff83ca 0x2bac7ae8bbaa003 0x397c4a35003861a) (w 0x14fc23987a89cbf 0x72c2828747093e 0x1e744de8873039e 0x204440b83b303ba)))))) (q (q (q (q (q (w 0x4d44d489571032 0x253229fc91109ca 0x14fc1a786eb14d2 0x66c18685c90b56) (w 0x2dfc282453f84a2 0x204468189bd096a 0x4d4029805f12ae 0x2dfe0fa859709ca)) (q (w 0x24f4110895f1ead 0x3e9457086671022 0x5041c98e4b12ae 0x1e8c59f894d0a9a) (w 0x3f3c1a4893f0742 0x24e42cb81f516fe 0x224c48982510a7e 0x3fcc08c81110246))) (q (q (w 0x1cfc46383d71fea 0x13ec2ab89be8a7f 0x1b7448349bf89ca 0x2cbc1dc8747093e) (w 0x257c43983df039e 0x88415387e10f3a 0x2064408881706c6 0xcbc1988aa70aa6)) (q (w 0x5044a689a912ae 0x224c0f385ab0766 0xc3427c893d1ff2 0x241e45388c71222) (w 0x2faa5bfc32b1fa9 0x17a440484071ee2 0x3e94570893d0442 0x9441a7894d16fe)))) (q (q (q (w 0x244c49f8073144e 0x3fdc08e810d1f9e 0x24e4463830d09ca 0x24c4ea4e4b937e) (w 0x3b7a7abc55b0812 0x7c0c4849f007e 0x72c0e785050e8e 0x1e744de887302da)) (q (w 0x206440888170f16 0x26a44ab855b0aa6 0x79c2d583b30282 0x229c4838e4b1126) (w 0x24447fa84e50a7e 0x241e115832c8a7f 0xd2c1e78a491576 0x444091891304a2))) (q (q (w 0x1c34463830d071e 0x2b0a1c7c53f129e 0xc347fb8e4b95d6 0x3e644894fd5918e) (w 0x3f5408e810d10f6 0x15140714f99861a 0x17b44a686ff1df2 0x1c34186851909fa)) (q (w 0x2a9c4a640e389f2 0x94c71c83cf1df3 0x392c463830d01c6 0xe6c51a88c7061a) (w 0x2d0409640e387ae 0x392e28c84fd01ae 0x8ac19688c71df1 0x38c7258ac31762))))) (q (q (q (q (w 0x253c386838f1f32 0x38e18688c70a7e 0x1c84347868d08e9 0x2804071438f8dba) (w 0x16ac5c08b2e81c7 0x4745a0453f8e3e 0xc0ac812c9c97 0xf047944ef981ae)) (q (w 0x24fc5188f451a8e 0x88411583c71c72 0xee453f894b065a 0x205c4af883f10e6) (w 0x16ac4ab8811102a 0x9440298b83129e 0x40040888913007a 0x231c1868337026a))) (q (q (w 0xe147d2893d12aa 0x3e661868fa69e53 0xd24798822b078d 0x4444898251069e) (w 0xe144aa8f291f32 0x280418688c71202 0x392c4894f2981c6 0x146427e80d71df2)) (q (w 0x291a725c9012002 0x3e661c18947078e 0x9441b080d91225 0x1bac5238349050a) (w 0x2b841158f5d078e 0x40047258f9917be 0x280418688c71202 0x392e1868e5e81b3)))) (q (q (q (w 0x3fec0718f2901b1 0x255c4d58ada81b3 0x26ae00b876281c7 0xb0471580d70691) (w 0x1934732826d04e2 0x2b6e125823309f2 0x2a9a54ac63f1529 0x253449e8fa515b6)) (q (w 0x2f5c1394adb918e 0x25e272fc2d305ba 0x2be6272850515f2 0x9d2732c2f71101) (w 0x3532794c65305ca 0x16647ff49b99372 0xb9412682729f33 0xb9435286d69f4f))) (q (q (w 0x2b627eacaa70e66 0x224c4538fe903ce 0x165c6b089569fe7 0x155c51688a69feb) (w 0x19841394ff78a9a 0xb9404586531f76 0x253a7fcc8c7154e 0x3fe44d087390a7e)) (q (w 0x20447dc8be68a7f 0x38ec7b84be792ae 0x16342d5894f1efe 0x21ac2658fd517ce) (w 0x14fc2a685690af2 0x14fe1eb85ef118e 0xd8c1c98fe918e5 0x15347f94be79126)))))))) (q (q (q (q (q (q (q (w 0x253c39289a114d2 0x224c0ee8be7132a 0xeac0a884e50a7e 0xb6c24f8b3a8a7f) (w 0xf7c0e781cb0e8e 0x205c3f0879d10e6 0x75c2d589571032 0x2cee2ef8938893f)) (q (w 0xf7c10382dd1101 0x255c40c87e116ce 0x230423e8b3b0b1a 0x127c4a787250e6a) (w 0x17bc469854d0ab6 0x24e447c83ab02a2 0x2a9c15383631296 0xe4c45381d7118e))) (q (q (w 0x19a43b388109f73 0x16ac24f89570812 0x2c9c0458fb68ecf 0x16344d480e71b0e) (w 0x2304241847d1676 0x5442f785190e6a 0x3f5649c872511f2 0x220440c82dd178d)) (q (w 0x179421182070a3e 0x1d4c16584c50966 0x15e443586ab0b6e 0x1d9c4a78fd50ad2) (w 0xa9c45381d71f72 0x13941b18aa70726 0xeac0a888c711a6 0x23e449c853f1296)))) (q (q (q (w 0x1ea41b7849e8ecf 0x1a3434789450f26 0xee43a386dd0a7a 0x26f44af8873165e) (w 0x16ac4ab8811102e 0x13942a689a1129e 0x8841c74945929a 0xcd459783b90e8e)) (q (w 0x205c073895f10e6 0x16ac4ab89a91022 0x16dc13f8908871f 0x15a42bc886b0cfe) (w 0x253c4d089dd17d6 0x17bc4698945071e 0xeac0a883d7129a 0xe3e4a5893911f2))) (q (q (w 0x3fa444981e718e5 0xd8c1c98767114e 0x253449c853f071e 0xe3e47c83ab02a2) (w 0xee415d881b0855 0x1adc4d0894f17fe 0x229c1c981e50756 0x28a215c7ab109e)) (q (w 0x14fe1c9811903f2 0x373c5fe8359031d 0x12fc440853f1126 0x3a643c7842b1296) (w 0x73c0e58b15092a 0x257c4118873114e 0x153c3f087d10f3a 0x205c2a685570aaa))))) (q (q (q (q (w 0x341440c881112da 0xe3c2cc81e512ae 0x234c27281510756 0x3eea1c7c94d11f2) (w 0x255c40b887314e6 0xbe44a783bf0b56 0x1d12215c1511942 0x253c1df85ab1702)) (q (w 0x54450d87f50e3e 0x38ec1e58fc48a7f 0x147c5148bef0846 0x16ac032896d129e) (w 0x140c4d483891006 0x2fac29f854d0bb2 0x3fa40a888930856 0x2cdc0e882030412))) (q (q (w 0x17bc46384e51272 0x2b02215c901070e 0x341440b8ff710e6 0x165c1d081d112ae) (w 0xbe44a783ef13ea 0x14fe1c384e51942 0xe1c08c81fb0145 0x85e10b8e988147)) (q (w 0x28c4346868f0682 0xd023b3c74715ee 0x2bdc3b381cf0092 0x28c44983bf03be) (w 0x205c3e8879d10e6 0x253c2cb89571032 0x15342ab87f5114e 0x2202024c53f1296)))) (q (q (q (w 0x27c40398059019a 0xc3c3aa84b5097e 0x208c1978e7f0b9a 0x34144b680e703a2) (w 0x139428c89571352 0x18744a740a3918e 0x13f4051858d0b2e 0x14fe29f894b070e)) (q (w 0x13942e6c1df1a09 0x14fc2cc861d9126 0x253421589010092 0x234c1c781510093) (w 0x9aa1c7c0d911f2 0x8cc440887f05c6 0x784594442b927a 0xeac1a082410856))) (q (q (w 0x10ae40c87e10fa2 0x26f43c488170a81 0x3cfa29fc7c90f9e 0x4444aa88c71c56) (w 0x1d9e1198385066a 0x24041d6853f0675 0x1bdc4a788931436 0x268407381190602)) (q (w 0x15f41c98335065a 0x33dc24f894a9037 0xd8c55386f7054e 0xeb446383350662) (w 0x206c453855b0a9a 0x2d8a24fc93d0466 0x3e2c4a5484f8d0e 0x21cc2828a31080e)))))) (q (q (q (q (q (w 0x255c4088817137a 0x1cc7eb893f0b56 0x127c073811d1226 0x17144a6823309ca) (w 0x181224fc3ad127a 0x255a43fc66f0c8e 0x21fc4a585ab0856 0x2e4c1b18aa70602)) (q (w 0x8cc46383350662 0x39c69f442b927a 0x10ae4a6849f0856 0x21ac2bc86791dd1) (w 0xcc47c785b70b62 0x2dfc69e449f8466 0x19e412688bb04d6 0x8cc4d08735154e))) (q (q (w 0x193422a48bb8e4a 0x21ac2628431128b 0x1cc45d85690af2 0x253c24f811d1226) (w 0x23e446983d70856 0x24f42e2894d118e 0xddc4f88f5e8857 0x24f4463842b1202)) (q (w 0xc04196442b929a 0xeac24fcbe70676 0x224c45381e70a7e 0xb1414248bb9fd2) (w 0x1cdc096867b1c9a 0xcb41f786f70622 0xe1c1bb89f1066a 0x206c21588bb1202)))) (q (q (q (w 0x231c47c88d309fa 0xdde4a6893d0466 0xa12215c39316e5 0x155c6b2481b8cf6) (w 0x8cc272842b114e 0x229c2ab8ff28857 0xe845e2828e9177 0x125c2c685cb10aa)) (q (w 0x3b742aa8787093e 0x2b646ac853f0eb6 0x3cc44a580e71db6 0x22ec1c98df7066a) (w 0x7d47fa894f0e4a 0x224c4a6893d09ca 0x155c3b388a6851f 0xa3c48085990c3a))) (q (q (w 0x234c1bb89390856 0x253449e823311f2 0xdde57a8284851f 0x23e41c78151051d) (w 0x2c344a740d981b2 0xb04161893f1782 0xb74138826b0c82 0x3ca4440805d1296)) (q (w 0x2a9c10386f10eaa 0x361c593833106c6 0x22c4638519066a 0xa3e7f188a703ae) (w 0x171a1c7c209166d 0x177c21084a708c2 0x10ae7b88f8709b6 0x3dc421585790841))))) (q (q (q (q (w 0x3dc47ca84208857 0x38d45c88376892f 0x9c413a82bf154e 0x8cc045864d06ef) (w 0xa147158f90893f 0x2bd4188803707fe 0xcd45c8832d0c0e 0x193411988c71c6a)) (q (w 0x1d6e0ff83ec8c3b 0x2aec142830f15f5 0x3664d280d88ecf 0x11f445dc5c70bbd) (w 0x230439a845d08c2 0x8cc528837693eb 0x29ce16e8bc086ef 0x3532560c24104e1))) (q (q (w 0x205c0b7817100d6 0x2062035c1470f12 0x79c57c4b299e12 0xa243604b3781f2) (w 0xc246768c5e96c7 0xeb44ca4b738e46 0x1174210895c932b 0x17041618e3319aa)) (q (w 0x1dc12a8229086e 0xc3c11582848453 0x2aec4aec32f066a 0x1ac3e78bfc9577) (w 0x109458d4b7f8eca 0x26a22cac595096e 0x51c7fa4b818b32 0x18142098680978b)))) (q (q (q (w 0x1a2c12186148d03 0x2b061108ac08d17 0x23aa2e6c5990b99 0x3eea06cc0d9134a) (w 0x3e7c142886b0d4a 0x1cf439487270cea 0x136c53b88c70e72 0x13c5674bc78ca6)) (q (w 0x79c6ae806b16fe 0x13fc22d87a90eee 0x51c27284090816 0x13fe25f888080d7) (w 0x2b923bbc2d707c1 0x136c4ac4acf8406 0x25667b88f870412 0x21fc03f80730809))) (q (q (w 0x8cc2e2864706ee 0x2b965df802c8b8b 0x1cd4460847d1675 0xb945cd4b3b8e4a) (w 0x16dc4354b7f8d46 0x2a9c5c34cd58b62 0x1b625bfc72516fe 0x1d9c64186a305ca)) (q (w 0x194c63288c71d3e 0x9cc16287528ecf 0xdfc5538f9f0d46 0x2ac3b247539efe) (w 0x125420484c308b6 0x73c28085cf031a 0x1e744de88230396 0x2064408896d0756))))))) (q (q (q (q (q (q (w 0x40c3a9858d12ae 0x234c27280e701e2 0x1c947fb88c707ae 0x7bc4a586530116) (w 0x24f43928ff71702 0x150c2c340ab914e 0x320c715845699db 0x194c74f89551422)) (q (w 0x34fe1198f309a7b 0x5ba6a6c1411125 0x108c28d4d5d83ba 0x115c25084409acb) (w 0x1a142e04df788a6 0x1314268886a9c67 0x39364c283229c6b 0x15023d0c7a10429))) (q (q (w 0x1f0c4b687891016 0x1e0c0b845418f7a 0x3c26011801d17da 0x8d420d8e131bed) (w 0x22c326887b02b2 0x4147f088a69e53 0x1bb43034f7f81ce 0x2cae2cc8b2a9f17)) (q (w 0x26fa5a7cb4f0801 0x108c56e4f8f820a 0x166477a4add91d2 0x9827dcc0ff1f23) (w 0xeac72d42bf857e 0x9aa7eac5991cb7 0x18dc7094fd7846a 0xcf456089fa9fc3)))) (q (q (q (w 0x24f429f85410c6e 0x14fe18180ff1222 0x244a560c68d0f25 0x12fc2eb4fe3862a) (w 0x37e42204ff583e6 0x34ae69588a69ff3 0x3fee44989591271 0x23e27ffc1db1101)) (q (w 0x1b6a7b3c58d1ece 0x6fc781500189a6 0x140c4d48ad9101a 0x6fe0a080ff09ca) (w 0x384a781c5b110d5 0x1efc77d50058442 0x7741d58974a00f 0x3dd2805c1472013))) (q (q (w 0xfd2806c1fb06f2 0x7ec80683cb05c2 0x109c2128edea01b 0x3c5c7f18e209dbf) (w 0x38ce2118e32a01f 0x23e2808cb21129d 0x401423a50139642 0x1c84346868f0c82)) (q (w 0xee43a3893f0dba 0x257c4398a31165e 0x16ac4888811102e 0xdb453944758766) (w 0x81c49f88a71102 0x3ff40e88a7383fa 0x11d44ab81351c5a 0x1cfc04580d90b56))))) (q (q (q (q (w 0x401c3e444759296 0x26564ca88f8a00b 0x1d1c24a82bb1891 0x205c3ce8873039e) (w 0x3e644ab84711032 0x212c2cb84e51a06 0x1b1215dc3b303ca 0x3ca44ca4c49897e)) (q (w 0x101c4d849958a32 0x320c7f549b18846 0x3fae2a685710a02 0x6f2803ce3d114d) (w 0x7e461682e3012a 0x2c5425a84bf1102 0x255c2a6896d1046 0x166446384e51f32))) (q (q (w 0x166471e88a7022e 0x6f609a84e510f6 0x1664446ce591119 0x6f447c8303185b) (w 0x396675d80d9026a 0x369a7ccc9391c5a 0x369e58a882f0fc2 0xe845138fe31445)) (q (w 0x220425f82dd1b4e 0x229c4a78f9903f2 0x139472c85991c7a 0xf82513c0d91272) (w 0x30b26d3c1f705ba 0x3f5447c4c2d82a2 0x15345578b149cb3 0xa5c440873b097e)))) (q (q (q (w 0x182c13a840705da 0x1394561867b045e 0x852557c725118e 0x856191832506d6) (w 0x141428180230ac1 0x1efc4de8efb064a 0xc0c272833b0f92 0xbb417182848ac3)) (q (w 0x228645089569f33 0x12fc0fb89b51b4d 0x17d62fa86c0a02b 0x279a80bc5ab129d) (w 0x3e7480b501985aa 0x406e2be858d118e 0x40762be81fd0bc5 0x364082901f914e))) (q (q (w 0x24e42c688931d76 0xd1c1a28bd8a043 0xe42d58271129e 0x136c7b8887b14ee) (w 0x231c04586531f52 0x229a1a3c58d0bde 0x16ac4a781d71fca 0x3ea62c688c71d76)) (q (w 0x1c94281854d19a1 0x231c3868bef079e 0x20243728326a047 0x9ac1a28e2c9013) (w 0x8b443d8184a04b 0x22041038085204a 0x1f841ef82d305ba 0x229c1b69023101a)))))) (q (q (q (q (q (w 0x2fbc1d08a491fca 0x3ea42d5894f0e1a 0x36427283471296 0x163444988c71d76) (w 0x27aa1a3d0211272 0xc0c80e88a706da 0x3aec06c834711f2 0xd1e49c858d1126)) (q (w 0x27ae2b4857910d5 0x17942b484a510d5 0x3ea649c8b670bc6 0x24041048f7b202d) (w 0x23e280ec893118e 0x229c80d902382a2 0x29044045025820a 0x1d9420582270a0a))) (q (q (w 0x16a40a7814b08b6 0x22041b68f570b46 0x7440fe8207114e 0x224a813c91109ca) (w 0xd1c81290271f92 0x3aec06c8939203a 0x3dba1a3c5991126 0x36408288a703fa)) (q (w 0xc0c4464f6f9272 0x3dbc449488d91f2 0x101c7b884749edf 0x379428288f908eb) (w 0x206440887d1137a 0x364272894f12ae 0x1c347d48a9aa04b 0x24e47b790251d76)))) (q (q (q (w 0x255a7d4c893068e 0x3d5c05787991026 0xa1c7d482071102 0xe84524836d03ae) (w 0x13947f28bef114e 0x1c34463891101b2 0xd1c7b790251d76 0x24e23ccc9391126)) (q (w 0x34442824fa996ce 0x3acc2204d1189ca 0x115c2278d870c82 0x7f468884071f6e) (w 0x21ac7d4808b09a2 0x13f43cc85b70b62 0x3aec06c831b0a32 0xd1c49c8f6f204a))) (q (q (w 0xd1c06c888d1126 0xe3417c8e9a8f33 0x4144538a810afa 0x27d2446c20901ce) (w 0x3ea4742886b0e4e 0x22344d4854d1ff6 0x1e6448082091ef6 0x231c75d80d90a32)) (q (w 0x24e41a385ef1126 0x1e6409a8f7e8f33 0x223606c88931272 0x202428d82271fb1) (w 0x200c3b8896d1326 0x3642728505101a 0x3d5c23a894f1222 0x52c453888106da))))) (q (q (q (q (w 0x7f410383b3029e 0x3642728e2d03a2 0x224c811894f026a 0x22343cc8939068e) (w 0x16c433e886a88eb 0x15f47ce898f0b6e 0x1e624fac8c71586 0x116a688c8931f92)) (q (w 0x6a4435818d091a 0x24442a685690af2 0x3e7666883489edf 0x3b7c0c685530351) (w 0x3e74129893f0a36 0x202411387651ede 0x200c3b8879512da 0x3642728505101a))) (q (q (w 0x202646389111d76 0x3f147598a6f1f55 0x101c0458d871ee2 0x81c4408f571012) (w 0x229c1b681d71a22 0x9f40a7814b13ea 0x146427e870d1586 0x231c06c831b09ca)) (q (w 0x4d449c83471126 0x1c941eb888d0f32 0x1e648118ebb08ea 0x8247e6902288eb) (w 0x1e6409a84751202 0x224c4638ebb1272 0x11c1b582ba88eb 0x3643ccc9110577)))) (q (q (q (w 0x1e663cc894e9013 0x267a404c809129d 0x33cc49f86851dbe 0x231c4888fb517a6) (w 0x292429b8fac911b 0x3cac7f58fb5111a 0x204440a89bd107e 0x3aec272851912ae)) (q (w 0x41c079870d118e 0x194c06c8105114e 0x2f4c7d58bd3127e 0x1fc446c1bd1296) (w 0x146473f8b5f10f6 0x1c3475d87250b92 0x29be06c80e71012 0x1c942e485191119))) (q (q (w 0x364404870d1d76 0x5e60ac8a6f02f2 0x5e60bc80e71b0d 0x3eac67986c908a1) (w 0x252c3298bd31f6a 0x231c28c8159037a 0x1b26045870d0e4a 0x244c13e82511f39)) (q (w 0x39fc78b8ac30216 0x26f428284070d92 0x255c4d488110a9a 0x223639288c709ca) (w 0x252c537c2dd1a29 0x2b0c4c78fb50cce 0x1414203808b0d92 0x20542a689bd10aa)))))))))) (q (q (q (q (q (q (w 0x13944ab89a91022 0x22340fc8881118e 0x5e475d880901b2 0x155c0f78ad082f3) (w 0x13940bc88a71596 0x5e606c8e5901b2 0xbe44408d631295 0x2b2c4538a8105ee)) (q (w 0x20444b689bd1046 0x2404364c4e512ae 0x224c75d80d902f2 0x7320bcc475068e) (w 0x31740c787d70f2e 0x1d743d8878d015a 0xdac1b2884b0ec6 0x220402383b3029e))) (q (q (w 0x229c48881d103f2 0x41c079894f1f1e 0x2b609a80e71cfe 0x1cc0c2480981b2) (w 0x3c5c73f810b1226 0x3644a78f8f114e 0xd3413e83d2911b 0x1bac37b872911be)) (q (w 0x302447c854d0e72 0x11c1d9815106c6 0x253c404888d03a2 0x4d44638ebb01b2) (w 0xe8c76b43d387ae 0x20263538a9a8747 0x3cf2446c0e71d01 0x28f42b8886b0d42)))) (q (q (q (w 0xe547d7867705de 0x2b4480a894a95a3 0xa1c7b08105114e 0x53c47c875d1586) (w 0x22340fc888102a2 0x3cc0828107114e 0x231c4888ebb01b2 0x229a0a7c3d3026a)) (q (w 0x12d464189c30ae2 0x22c3298fb514ee 0x229c78b8a26850f 0x2b0c143894b1c7a) (w 0x3aec06c84e511f2 0x54439f85c9118e 0x2ee2143c3d3026a 0x1a141208503100a))) (q (q (w 0x3ed453e82730a9a 0x3f1c49f808b0ca6 0x23e4561867705de 0x3aec0a888c709ca) (w 0x20160a783d3026a 0x1b1c2a68667131d 0x20a44de88550a06 0xb7425f85d5104a)) (q (w 0x38f445381f91102 0x201414381d11296 0x36427283d3029e 0x2ee449f414f9d76) (w 0x1b6412082530d0a 0x252c17c8a7f0ca6 0x173c04584b5097e 0x200c4de8839104a))))) (q (q (q (q (w 0x81456585571102 0x39b47e688a703a2 0x54446384e511f2 0x5e409a814f1202) (w 0x3aec06c834708ea 0x3fbc4ee414f9126 0x29241a183450cf6 0x16ac4a7870d17de)) (q (w 0x23e443d807f046a 0x15820bcc58d118e 0x5e4143c5a30756 0x24c76f4179927a) (w 0x24fc0d5851f011e 0x1a9c3ca80d512da 0x140c435880d1006 0x33442a685690af2))) (q (q (w 0x2b0c54d8bef04fa 0x168c4a787250e1a 0x229c440836d0b56 0x38b40e881fd040e) (w 0x244406c84e511f2 0x163475d8893118e 0xf4e2be8f96868f 0x40840bc8287068d)) (q (w 0x3aec0a7889301b2 0x406c45341799272 0x201c2814287820a 0x75c0e1854d0352) (w 0x9f44538cd106da 0x1c345618fe517de 0x4d42c688c70e4a 0x139447c8287202e)))) (q (q (q (w 0x3aec06c817902a2 0x1bcc43f41799272 0x39c0c341c399ee 0xecc51842879126) (w 0x292466a8bee868f 0x19ec1a3894f0e1a 0x70c5ee894b0cf2 0x26a4282854d080e)) (q (w 0x20444de88c709ca 0x11d64ab881710e6 0x41414381fd114d 0x8d47f0893f08ea) (w 0x23e449c887b00fe 0x1a1474442879126 0x252c1a3893f0e8e 0x14142a684071fba))) (q (q (w 0x26f44398f7f1352 0xecc4ab8811102e 0x397223ac8f909ca 0x19ec4538735020a) (w 0x253c3928ac313ea 0x24e4463828708ea 0x237a143c89311f2 0x19bc39a81c3045e)) (q (w 0x11d616e8bb48387 0x24fc453888106da 0x3ff40e881fd040e 0x158639f894b1c5a) (w 0x132c36884a91f0d 0x70c2b4857910d6 0xecc2b086470cde 0x22c4a241c3918e)))))) (q (q (q (w 0x16dc54d84a50952 0x1cd42b4857910d6 0x1c943868ac30cf6 0xa1c09a81c3129e) (w 0x24e444988c711f2 0x24f406c81791cb6 0x28ba0bccebb029e 0x70e540838d05c2)) (q (w 0x1d22143c1a51a89 0x376449f86871dbe 0xa1c19382210046 0x154c2038fdd1296) (w 0x3544d4850508e6 0x13940e188a7020a 0xc0c0a7893d1222 0x1e744a783bf01b2))) (q (w 0x20444de88190ee2 0x205c4398815107e 0x2df447c815112ae 0x231c44982091ef6) (w 0x24e40bc901d1202 0x5619d76 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,124521868339641412000743429),(19,792726454290980997),(22,108312164221061),(35,572010483352567861),(36,337590185196965286311339923052885619171350),(45,13825794191),(53,79327843660870784026965776593012029460214645495619609),(54,720660063086321799),(80,544759511306622050728527675525),(81,22655427656463070573346698174884974658707604021270),(82,1067465272343003277),(85,12806838611272645356257860649059955945702472321141715717513238),(86,23204104015089005297902441733412627233823988572181),(87,389300641935232441916208542080816939974673),(90,4422080338314117699579800034803847),(99,7047444454062500708488),(106,130869245478018421174206483),(108,6235476935654773530676),(113,279803768798001342641057480721),(116,17614157431096058850378155918396276740),(122,14942159953224739758086),(132,13208337187768711176199),(151,954862087519273109),(153,139653010940118),(167,614069340512605507951444795416),(188,5030456037479264298620237627531288),(191,492749102924242514252317917318),(200,8080475631340185878675),(204,1013430876867518624),(206,1108016365720871127),(209,11806335077677747380245),(211,1148524020670759074),(214,102265387180181),(220,26297162157928485549711380),(222,2821381858131627908018284894494697661103874101),(223,3394592769463074332697),(225,76472675527305375190851737),(246,106389051217826614903808017),(266,762659319474267695125717221380),(267,17614339990118186069326309215617474566),(276,5152326320672602230562373967601796),(285,810742502202318980),(286,76473450488747290592059524),(287,1026919682631049348),(291,32038674285319895036256262),(292,1459221259950268420),(299,8781695141208258961583),(302,105014636109975),(303,1035923583082487942),(304,1035927981531652230),(317,32038895677780574146494492),(322,102266259734690),(323,86441664509200697686990870),(327,42041865961407397902344894249735741505),(346,13577312602188096593959),(347,1396146124410445839),(348,13208337187768711503919),(349,2576128492271751886425419048984598),(350,128452426897000134244352014),(351,1035927981732978822),(355,837769598330101906),(364,152464114477142015958780054190553332850734),(376,9335065917328345809041),(377,1085473625552068770),(378,9335137996364538290321),(383,42374010718411283269738077724578283656),(395,9335160511064274591891),(396,1144045712428351662),(400,1866130252360779871084523250941964),(412,11437445232199360462895),(415,1265545583842869270),(419,14093884491596093440065),(420,104465886920854),(424,2892057),(441,11363649248705133256724),(442,32038784983802034472189980),(443,9335097462316812542088),(444,869298643609600157),(452,227806659927586938473215590408),(455,76472859994752709825937561),(460,1135012671898681500),(461,9408969986663605567636),(462,1135011022027219100),(463,3210026235790281318420),(465,14905446628856175190060),(467,14905541226988472623148),(476,210015244501051),(483,869299743725289634),(489,9408979012004332454045),(498,9408978994412750389408),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(518,1459212463857246212),(519,1468220762757849127),(528,1026937276964839556),(532,30830486412040401280090116),(533,42208120912556818846583179231943139460),(541,999917328669024391),(544,1035945575865442438),(545,1062975419496824969),(548,13208422760010325221414),(557,15053020595190753755202),(559,923326993851793540),(561,932334193106534532),(563,77078319244940828349309135),(564,986377388634980484),(565,119860593524899),(570,2576145825245948775514051426123793),(583,7748752081750438496603893685411872),(587,347130055983349213844988976109922588762244),(588,8276168942867201469388755357417534),(590,886471457437845056170932953120),(591,9335083925128846000281),(609,277330608654923736974124138512),(614,1013431975841890449),(636,1031424932129874068),(637,106390158035979087915786269),(639,1116971880009179217),(662,122060220711062),(665,123709488226454),(671,2765606853607532297826628350323533797063335958),(672,6267527041043050268294787979460628),(688,5030582326403926889348726633701400),(712,119688342092277903713206338),(714,34155954870289456265691158),(736,1071984270166769830),(738,9335137994713458876569),(742,3579082729299630039062),(758,15436906723),(762,911158025127196121707256872997),(763,107598567378292548068548676),(782,9335169519911320330409),(787,1040456870329131143),(789,1148544911525994671),(808,136905372393641),(813,262463237744553761983627837444),(814,210015244607582),(815,76171182140357687318487176),(816,1139542110049312935),(817,127557309087877),(818,1148555905367113890),(822,314473646385412920766806753312),(831,1080994217999302828),(832,623994323909329235073576706212),(833,76171219038349435975631020),(837,108203030288100962167349295),(844,2040039),(854,1144046262788341966),(855,1144046262788341934),(856,1080995317645164718),(857,1144046262788145326),(858,105015844151461),(861,106389641590200916993515552),(868,344406965306782580900037663090618541711382),(869,77078356160951919358419106),(884,1878068121400131634),(918,1031423831812767891),(937,347130055983359116457871024678201518620808),(938,963869838073323654),(940,1751936540138848260),(941,7121298999746992775313),(942,1787965337157812228),(943,11364045576467592421401),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,631425893744305093081132408985),(948,1769972931565568044),(949,9224412492627606724791),(950,12655038443398636167190),(951,3514653),(952,3547445),(953,18135916674785816262918164),(954,2435051291319650533380),(955,11806425149670294937632),(956,9998612718994336612418),(957,3481873),(958,14352044320389790793794),(959,12987079838376621506589),(962,3449113),(964,3514649),(965,3547417),(967,3350811),(969,262470492037476332793191841836),(970,3547421),(971,3383583),(972,5152346089627123116296825762914326),(973,3514655),(974,3547423),(976,1819509227992162308),(977,314466089824205014045408100372),(978,30830043577577798159613956),(979,15089819494548301324294),(980,262472305979671133941301526556),(981,14942340130748496445506),(982,1783483730447679532),(983,3219805),(984,1819512527466643500),(985,1842030525603495980),(986,3252549),(989,11252991316006586122306),(991,3416373),(992,2793793),(994,51177427936563469212387987540404125700),(995,117111746961556),(997,3449143),(1000,3547447),(1001,1085494518890414276),(1002,80273342496875),(1008,3547457),(1009,3252551),(1010,30225949706249592599789572),(1011,9408861899173171347606),(1012,3318087),(1014,92368775725188),(1015,954843394345042004),(1016,11363577188362718978073),(1017,138548264091780),(1018,1148557007965921461),(1019,14610298737421724516418),(1020,1143994578694602878),(1021,1080944183911415920),(1022,963850593599782998),(1023,127008492937426),(1028,9408979023553030242511),(1029,3514709),(1031,15237582613719651172374),(1033,3449175),(1035,3514711),(1037,9335119980315284979874),(1038,819735405523927094),(1039,1139543212245418148),(1040,1035947774888738918),(1043,1107989974220185750),(1045,3514721),(1046,684627416702812184),(1049,1661881595122647120),(1050,990909029164490899),(1051,257522057164172478927826354196),(1052,3383655),(1053,118209782243481),(1054,3449191),(1055,3481959),(1061,4685909893919564873760),(1062,1008886589873487968),(1063,108203546882508916916019270),(1065,279807698323500494243930701892),(1066,3481969),(1067,810728206269186100),(1068,8301994206003068993669),(1070,657604719426961424),(1071,69521167673649411661299865),(1072,1139534415078768788),(1073,1085494518890045575),(1074,9335065928322052685958),(1075,1085493419378909320),(1076,968374537145335958),(1077,136354073264332),(1084,7268841412844082880644),(1085,1116993323170717828),(1089,6678405983748827086872),(1099,8560329705973257527465),(1101,810733700538114069),(1103,864776896871931929),(1104,28412966877252667945926678),(1105,954848886466486293),(1109,136904701305001),(1114,1724912745834758166),(1117,76775091571273901044007118),(1119,1139548160584810669),(1120,9335178533160573698252),(1121,76473413595259146662994117),(1122,1148557009173881015),(1124,106115154485411),(1129,67),(1130,9335133490567028842644),(1140,8560316187477793742984),(1143,9408663734191759048854),(1154,1085491218543353992),(1155,846776247694762153),(1156,77078356160941473930887350),(1157,14942340133497879494722),(1158,139650191073343),(1159,1396163717603188789),(1161,136349240836228),(1162,959366238378991749),(1163,824258248953766021),(1168,981901280825409620),(1174,981902380337037398),(1184,1080983771162443888),(1187,869298644079460514),(1188,1144034165945630846),(1192,1441187618913443869),(1193,12618036870511105556559),(1194,846776247090651269),(1195,1540282755446382614),(1196,1085491218207809689),(1197,1720444882952806462),(1198,6936791018916199809172),(1199,3416421),(1200,1265563178176659478),(1201,28412966809682178847457288),(1202,1540284404713701401),(1203,1022438075987951764),(1204,11363577188362450542617),(1205,1148536116574019782),(1206,3383639),(1207,3383607),(1208,2547993),(1209,18740379584583234373206036),(1210,25691961310803128658108438),(1211,1071984270166614182),(1212,10330568524683647590420),(1213,14093884496544566927422),(1214,140203706269907),(1215,1265563178176757782),(1216,1396183508611162134),(1217,13023973324872827199510),(1218,1540282755446104086),(1219,138003474981012),(1220,1139540462862508180),(1221,1396149973036736534),(1222,1396163717401862197),(1223,140204713017564),(1224,1148541614467727510),(1225,3383679),(1226,5030604609326368231822828432433217),(1227,84627943612266493228793864),(1228,117112082432133),(1229,117112082702469),(1230,138003004956805),(1231,13208364209916567396422),(1232,140204712886460),(1233,990909030104211609),(1234,2039977),(1235,1474612),(1236,3468402264857574031380),(1237,1824030971037630470),(1238,38387896273767753061204000),(1239,11806208974138261053457),(1240,60151327966379042438529044),(1241,15348127970173423058976),(1242,1445708813008764960),(1243,7932847631706153353351),(1244,2109625644049759195788039638269977),(1245,2548021),(1246,3416405),(1247,38386973832974677137661972),(1248,1062975421309026473),(1250,1589840494832894014),(1251,9076843046387410722982),(1252,1445708812874547232),(1253,1391648023146627120),(1254,11400380605617169367072),(1255,14130642861308592652320),(1256,968378385771675798),(1257,127008023134358),(1258,1866192158128120523177374324523020),(1259,115465033918161135642271766),(1260,572024229395562561),(1261,120960574963917),(1262,140204713017532),(1263,122060220317831),(1264,14093884496543291547703),(1265,3137857),(1266,38386973832963681350451225),(1267,38387453479834795660148768),(1268,38387896273750158727315488),(1269,1139547060267884750),(1270,2040049),(1271,135802303979668),(1272,869296994543542434),(1273,120960574922900),(1274,631425893744233036586606108822),(1275,1139531664957284500),(1276,132506252443808),(1277,11363577185613537116185),(1278,14130714927699797540944),(1279,74357719601440899416244374),(1280,16711606441),(1281,1116976830227316788),(1282,1139543212245614780),(1283,139104060145843),(1284,38385793097219529056239648),(1285,2040023),(1286,968374537145360519),(1287,2039991),(1288,103366241001619),(1289,117110606307475),(1290,16712122537),(1291,1085473625820594345),(1292,968383332164452484),(1293,1139548159443738805),(1294,7748722306208515335563014614532116),(1295,16712007895),(1296,120960709206164),(1297,1148522370866495638),(1298,1148524020133937302),(1300,9408978994412616229012),(1301,1107989974219931795),(1302,1139548159443640477),(1303,9335043396581027332258),(1304,14093884491596093440062),(1305,1139527817807241364),(1306,103366375415956),(1307,127557107761288),(1308,1144046262788087982),(1309,1139543211641512124),(1310,1139543210634739869),(1311,1265544484197122068),(1312,2793781),(1313,117111746961555),(1314,1139511323186667668),(1315,855784546259771542),(1316,1148522920622260386),(1317,29319587432472643843104788),(1318,17114800360),(1319,8892375584755768656008),(1320,127554691555464),(1321,139102986403949),(1322,1031448024155627655),(1323,1720444883154198590),(1324,116010759012502),(1325,1139534415481462938),(1326,1139534415682732237),(1327,140198672515126),(1328,1531270607113969684),(1329,2089209),(1330,1148557008301629628),(1331,1396163717603188774),(1332,1139548159779184797),(1333,1139514621251829917),(1334,42374010718423070628583765729854226568),(1335,111225344855152483302383633),(1336,9224371956933029240979),(1337,337598327854390595847387915070825352831008),(1338,8560158544446727987336),(1339,9335137996364538290345),(1340,115465033918152339079282710),(1341,63777589254200074196631684),(1343,1085473624411127944),(1344,1139516820409262233),(1345,215421214167891416914290016281),(1346,1445688469291941908),(1347,720660063086346385),(1348,87971199107217),(1349,15237582613718174720022),(1350,38385793119740276106379296),(1351,720662262310830213),(1352,1044961022799683748),(1353,1387154318989631508),(1354,16711999657),(1355,1724930340168548374),(1356,1441221706257014832),(1357,1148557009711120606),(1358,3137847),(1359,262468981064678267941168398340),(1360,9408924951217087725728),(1361,76171182117838041390874820),(1362,1026924081684324520),(1363,1139514621721690274),(1364,262473514794756239832709087236),(1365,959381083127947397),(1366,12618144956902162448454),(1367,190836766530171204610230566740136446992109466395779137),(1368,9335097462319832735940),(1369,11806767423241975103520),(1370,11806488200064608370720),(1371,886458763938104537795170590758),(1372,1396149973036736550),(1373,6678505073937625620628),(1374,38387896215219308503482400),(1375,28412966863738020437475350),(1376,21103786620225480697436294949256937516),(1377,9408663730893022838934),(1378,1139511323186667653),(1379,11437553318590417379366),(1380,9335160511064878760114),(1381,12544222866021097578525),(1382,1387199398496583700),(1383,8301904128514037399709),(1385,19647332235247982129446932),(1386,77078356133924276226678990),(1387,1544788004811014176),(1388,27808430166941764950343700),(1389,1116993325049913444),(1390,315819923800750547410414344188497496809492),(1391,106115489980583),(1392,103366375415972),(1393,1040433780048076967),(1394,963878634367688837),(1395,3023201),(1396,864796144030826669),(1397,99517749108884),(1398,11363577184513824161817),(1399,4685909890619016650777),(1400,66497856775238581375606917),(1401,1265547233580154912),(1402,9335097462319832473764),(1403,1720444882952634419),(1404,26297272829385728552280084),(1405,846776247694631065),(1406,26297162157928486757777430),(1407,6937193211099269804917620864696407),(1408,314470321470415540720478142508),(1409,19647258394216945212899336),(1410,1445673074249875476),(1411,19647332181193240051105812),(1412,1396151622304055321),(1413,38386973855493775927328800),(1414,1148557009711120574),(1415,12618144956902162473030),(1416,8560320698775009263749),(1417,10330415389651463372805),(1418,1585320400987488321),(1419,1873533183275270176),(1420,18135842874288826065534996),(1421,29319919505397767626555414),(1422,1031445275242373253),(1423,9224480046622218576019),(1424,69824827531319),(1425,1396151622304178214),(1426,96718235024267886302036000),(1427,92919471218836),(1428,1544748417559986184),(1429,1585320401323089985),(1430,19647258394216945212899348),(1431,1720444884831887425),(1432,1085498367650930864),(1433,1139547610291863733),(1434,7822122132367738052740),(1435,26297272829391227653955609),(1436,14093884496544566927454),(1437,631425893744300615323585577056),(1438,3137895),(1439,139650863194285),(1440,117657945956485),(1441,9076811512392852299974),(1442,127008694296791),(1443,1108003719121903763),(1444,118210789040275),(1445,1117010917370028164),(1446,9408979012007084171447),(1447,74356280534697629862477956),(1448,1085491220154384591),(1449,626473226597632967273738838226),(1450,7932924198398115102855),(1451,77078356133923176916361426),(1452,1085491219684516000),(1453,91819959591047),(1454,13171484235866900856880),(1456,8892199938873548357792),(1457,111225344864161882049978405),(1458,123709823754400),(1459,139103322087584),(1460,87971467567237),(1461,9408924972110828724393),(1462,9076870067985174544455),(1463,63477573991950504935607605853692813334),(1464,87971199107205),(1465,38387453497858540018556983),(1466,869299193432563872),(1467,46527868487646028645990786964541063188),(1468,9335137974922383736992),(1469,76473782476075430529114247),(1470,9334921796641772290208),(1471,631425893485996657043731456162),(1472,3579082729299831341076),(1473,1148524020133937318),(1474,103366240837765),(1475,1139548160853319868),(1476,9076843046387410083975),(1477,9334921795541790883988),(1478,959382182505652377),(1479,8560320698771720708229),(1480,124807187701924),(1481,124806717800596),(1482,1076466426565746848),(1483,968391031027835033),(1484,9408965512751396298927),(1485,1085498367449768112),(1486,1067447680156934276),(1487,386578382959305069783817540949021120692241),(1488,1013430327111630998),(1489,1148541614467629206),(1490,1139516821281816738),(1491,1040432131183132807),(1492,1031445275242807444),(1493,1144019871287713966),(1494,1108016912255041711),(1495,9408978988915058032788),(1496,1107986125795221654),(1497,1445725306757038142),(1499,76473819180408546650243222),(1500,13208364209916567396390),(1501,76775866208404963610247316),(1502,1044962121102721159),(1503,117659959222405),(1504,314470925933311831188466696224),(1505,7748766888976957276835357435682910),(1506,38386973832974677137874969),(1507,76473708761177075257671849),(1508,869295345141809302),(1509,4686022481711024578582),(1510,9408924972108614082722),(1511,1085494518889906311),(1512,38387564200851427920691238),(1513,9408924972107942928520),(1514,76472970675217152016138400),(1515,16644120592),(1516,77078097884006443725979810),(1517,1130533264211607716),(1519,103366241173637),(1520,76473782548131927001776290),(1521,1747442840008957956),(1522,27808430103891370167156756),(1523,42041865872275714446252383196028338198),(1524,1080994217999442085),(1525,9335165022361691324597),(1526,15384967400829514850324),(1527,1148557009710989502),(1528,9335079442970970595496),(1529,14647012062339038109700),(1530,123314603042287727034376258),(1531,111225344864159682825683021),(1532,1130538760830238870),(1533,1585320401255964704),(1534,1396149973036507155),(1535,1720444884026662967),(1536,12987079838376621940768),(1537,1148557008100319422),(1538,1261054627055607827),(1539,1080994217999442092),(1540,314466089898014508338383159316),(1541,9408956492909435797708),(1542,9408979024651467980990),(1543,27808430076882417256439828),(1544,139102986404027),(1545,936862535100989575),(1546,990910129817165981),(1547,140204712763580),(1548,9408979024651467866300),(1549,140202162667727),(1550,9408979024651333779644),(1551,139102516822221),(1552,9408979024651468054709),(1553,981897982156251301),(1554,13208440776058035019846),(1555,886440029462144621684131168357),(1556,14094708658021262041135),(1557,1400689310483333182),(1558,3579060210200840953906),(1559,7637744768020833730696),(1560,12987016787981436035104),(1561,1396149973036711961),(1562,14130629332913497522198),(1563,1108007568553975958),(1564,6896281739058667973788143892611076),(1565,7261894951168312449307894763348000),(1566,1139516820879220884),(1567,9408924972660920287408),(1568,13134568226422474448964),(1569,214020291254243630300654520572190951057104303491694596),(1570,1139516820879220900),(1571,9335043399330074755220),(1572,111225344864159682556985361),(1573,626461740068109465145184551058),(1574,47525620721578902731620967879788380178),(1575,210469454010749894714980565017),(1576,1148550411634622679),(1577,115465402853049207104331808),(1578,108312969494662),(1579,127008023158934),(1580,1720480069539807326),(1581,118207567093831),(1582,175926222905361),(1583,1720444884026376251),(1584,9408979023553701355727),(1585,1148557009375166637),(1586,1148557009375109293),(1587,8043748802220791185540),(1588,74357830281905344559374511),(1589,869298094457880751),(1590,9150584977888808198276),(1591,118211594346631),(1592,9408956502805040504967),(1593,19647332235236435579551764),(1594,1139547059999326365),(1595,76473265944715673285705885),(1596,77078097884006443927306402),(1597,1860056473280430142),(1598,1720506457818873950),(1599,1044962121573073032),(1600,1085494518219407496),(1601,136355616866513),(1602,1139543212245352635),(1603,1585320401323024416),(1604,7859128224801036189853),(1605,74357129229057802105979026),(1606,139102516584605),(1607,77078097870501145153880262),(1608,2941239),(1609,1616826354777866278),(1610,122408425186410819356295234),(1611,38386973864499874327928857),(1612,11474018942780788867080),(1613,29319587351400703724855321),(1614,12986944723789791100945),(1615,12617949347),(1616,9408979020801700700329),(1617,29319919473846178935898120),(1618,609136625549340423124380074134),(1619,869294244891959444),(1620,1261037034668236822),(1621,1265545583842992150),(1622,19647332235249081641074710),(1623,7859209291242790887558),(1624,118211795656837),(1625,127008492937366),(1626,1044949476047986823),(1627,8560316187477793636484),(1628,1945608371512672288),(1629,373896278838049340145084588064),(1630,1044957722989609096),(1631,8560316187478465282246),(1632,959382182505652371),(1633,29319919527918515347783700),(1634,1080995317645164735),(1635,572017632325673008),(1636,112713230590085),(1637,122060220588167),(1638,8523395679379461947524),(1639,1148557009375371469),(1640,9335178522162974015650),(1641,3468280650073100206105),(1642,1148554259522642124),(1643,1396151622304153625),(1644,10551960984264655446030),(1645,11437445226701466550279),(1646,3456759802610970293228846808983953707041439748),(1647,122060220457095),(1648,1585320400517718048),(1649,9076653868811560542377),(1650,140202431144134),(1651,9408947495606859612358),(1652,12544240884268098854917),(1653,123709957988512),(1654,8265145769249046364316),(1655,1035950524204638342),(1656,99516540985477),(1657,9408979019151762096290),(1658,9335178524913900683425),(1659,1139548160853319900),(1660,1139534415078654100),(1661,1927610466885681214),(1662,15680241429891131244592),(1663,968374535937269908),(1664,8892375604549595537584),(1665,38386973832971928358617110),(1666,29319919527919614859411478),(1667,1540298698834763798),(1668,13135149190774271000644),(1669,9076798001593969991833),(1670,29319919505400513654079508),(1671,28412966877236173258014740),(1673,968382783818088601),(1675,7785255666367503343748),(1676,16712122597),(1677,136905774923902),(1678,14093884491596093464641),(1679,1585320401323089945),(1680,7637744759774295195784),(1681,87971199090823),(1682,37178048044889095121666070),(1683,1031432078955454612),(1684,3468402264857574301716),(1685,614065411060915851745353441302),(1686,1108003720128938134),(1687,16711483478),(1688,1148557007496159389),(1689,14093884491595489370191),(1690,9408978994413220364461),(1691,272378244514564324466885181462),(1692,125908847091925),(1693,125908847075538),(1694,626472622171431978528998236317),(1695,1112515014659842217),(1696,1139540463198052540),(1697,1085497267669303465),(1699,13134590746619634556964),(1700,29319919527921814218211350),(1701,132506252460192),(1702,136349643104279),(1703,1387141674270367764),(1704,120960574963845),(1705,3579051193653321211926),(1706,887312492832915590),(1707,10330415389651731947542),(1708,10330613566177009647636),(1709,1441187618577842208),(1710,1261043631469543444),(1711,12544222866020157857817),(1712,103670074941846170930438166),(1713,1585329197751713809),(1714,1540340480276619346),(1715,3579082729299630284829),(1716,132506252460252),(1717,120960574529669),(1718,1013431976714305681),(1719,9076870068535266394319),(1720,1148545463832297679),(1721,959372835650085017),(1722,1148555360108077278),(1723,1071984270166999255),(1724,1148548761964372158),(1725,1031438677165801605),(1726,11363577188362316300317),(1727,1040449725517054102),(1728,70126147164355531113824388),(1729,1139540463197888669),(1730,1139548159443738781),(1731,92919001432212),(1732,125908377288852),(1733,626470506219350395132292153520),(1734,1148557008569901229),(1735,62871263855893024783581320),(1736,1108003719927685270),(1737,1121518367436087446),(1738,38386973864503722820165657),(1739,1396185707164639257),(1740,11843246591219194896409),(1741,117112082899092),(1742,1585320401457348633),(1743,1950128461331210265),(1744,1013427027905642644),(1745,1108007568553951367),(1746,1080994217999245484),(1747,11806425167262682431505),(1748,1441205211435032624),(1749,1121518367436087431),(1750,2547999),(1751,626470506366937855769185632413),(1752,9335137996365948010660),(1753,1108003719927357575),(1754,1878139039900123186),(1755,77078245480486929828659406),(1756,139102651064525),(1757,12987016787982039588881),(1758,1139527817807241369),(1759,1139528917520195737),(1760,1085495067438252168),(1761,139102986592444),(1762,138003609215111),(1763,28412044404934395033763862),(1764,1013431976714674336),(1765,125908376780947),(1766,1441221704109490201),(1767,1441187618913443865),(1768,125908847075476),(1769,968373436022988947),(1770,120960574455955),(1771,8892402629995650343087),(1773,140201759989950),(1774,139104060408019),(1775,139102516814029),(1776,1071984270166909094),(1777,11437553318590417354774),(1778,11437553318590417379350),(1779,93696436884977388666396697),(1780,136905708331177),(1781,9335097462319832506541),(1782,15680241429891399680048),(1783,127008022667411),(1784,38387453493361538668937248),(1785,16712122609),(1786,62871706577752443885592712),(1787,8560325195776425787526),(1788,1148550411701575856),(1789,1085497268139319472),(1790,1085493418707820751),(1791,1044962121103302792),(1792,11806353092076257116189),(1793,1004416529646256264),(1794,7933032305682778628231),(1795,1585320401457250329),(1796,990910129817165977),(1797,1108007568822427798),(1798,1062977070777917636),(1799,70126147096801536703266948),(1800,1085495068646211720),(1801,8560329682331811217544),(1802,125908376821907),(1803,87971199107207),(1804,100616052613255),(1805,16712122473),(1806,1139534415078768836),(1807,1148557009039925461),(1808,1040432131183288470),(1809,959366238378950809),(1810,968374535467376775),(1811,1144037465621381325),(1812,16711983287),(1813,136349240860804),(1814,92919471218838),(1815,8744801651410431770822),(1816,15237433991081509568534),(1817,1044962118283944007),(1818,136354543124689),(1819,9334921796642577686697),(1820,1040435979809603750),(1821,125359158239381),(1822,3579091735399373381661),(1823,9408911461862038323398),(1824,1148550411634393254),(1825,2576128490155799620174094440783916),(1826,1008928926910300366),(1827,123709689569415),(1828,15237433991081979469849),(1829,74356059200793093166407842),(1830,846844077627690166491336065044),(1831,999917328065290393),(1832,123709354033357),(1833,131957436235919),(1834,1468229559052197894),(1835,115465033918153988346724374),(1836,74960115867846837424103477),(1837,3468379745758583644213),(1838,8153884266779054882836),(1839,74961960866556814138286129),(1840,9076766473646994022553),(1841,9408852905718818726041),(1842,1116998822339616784),(1843,5172633483635471287616457976070296),(1844,1441187619047702557),(1845,116010624778388),(1846,7121267464103301193881),(1847,125908511531156),(1848,1148557009174192318),(1849,1148557009375518910),(1850,15532653963203970875430),(1851,4686022490505305563183),(1852,11474446838077608960055),(1853,8560158537849188262024),(1854,131957302001805),(1855,761196308224721044),(1857,631425893670518123384773517474),(1858,123709823770784),(1859,1441221704109490208),(1861,1080994217999302833),(1862,76775681939149551442460846),(1863,1139543211641372845),(1864,9335137996365679403184),(1865,1139534415213011092),(1866,1139543210634780829),(1867,13245334269153927553118),(1868,123314344747336099095494722),(1869,626470203840285489743847989396),(1870,11363649242107861958661),(1871,139102919237789),(1872,9224480048822248685746),(1873,139101979844796),(1874,123709823385745),(1875,886458763716739078921877053478),(1876,1144046262788169905),(1877,1139543211641315501),(1878,12617996332616565071891),(1879,1085491219550183581),(1880,72544293825389178712826009),(1881,954862087519248519),(1882,968373436425642131),(1883,1932073379146440726),(1884,85771571437601),(1885,2064553),(1886,122060220211335),(1887,1720444884026613847),(1888,14094852773213029195801),(1889,1540281106178916377),(1890,1261043631469543432),(1891,1585320401457225760),(1892,1085497268139065425),(1893,1116979029519540358),(1894,1724914395572043808),(1895,8276094660117651752209828521984032),(1896,12876304794493026664514),(1897,2150165702038314504837535380291612),(1898,631424986976139917556459077794),(1900,8892402627796626940069),(1901,29319808824936074953621524),(1902,28412966877248818111520788),(1903,2150190460839210870385628521054212),(1904,122060220588179),(1905,9335137996365947863216),(1906,76473265962750964663812252),(1907,1044931881915957381),(1908,139104060407987),(1909,1071983716921057446),(1910,71939646596761015184359593),(1911,999917325045055623),(1912,968389931113570457),(1913,3468379745756368805908),(1914,3468379745758583398420),(1915,864795044384989340),(1916,7822243731756700311687),(1917,11363577191111095369757),(1918,120960574496901),(1919,990909029970133125),(1920,11437373172956055117849),(1921,9408956494009484296396),(1922,9076766458802244731033),(1923,87971199082632),(1924,210467942521330384915268796421),(1925,16711983319),(1926,2040037),(1927,959354691828908165),(1928,103367843486942513972305945),(1929,56829324605287432133439569433671221335),(1930,15385134050510213890067),(1932,968391028141875336),(1933,968374535937269896),(1934,7342691439533838475398),(1935,1139534415213011140),(1936,120960709206149),(1937,1139534415213011077),(1938,1441221704109391897),(1939,9076798001592157913238),(1940,74961850388763704720302231),(1942,15089914069593136472110),(1943,11806353092076257017881),(1944,135802303979684),(1945,1860022383923339302),(1946,959370086871089305),(1947,38387453493357689371549721),(1948,2292182188181463838263381710028846),(1949,115767265224433358701256726),(1951,8449478080004202184840),(1952,15089828501747556081668),(1953,7748766872050630666602952947974206),(1954,945894393560867997995703713830),(1955,15238406774100727439415),(1956,959350843336884357),(1957,435579043897361968613270922097335309008913),(1958,119989023840511190087385094),(1959,9335079442971306139816),(1960,14093884496544365289527),(1961,1139543212245516464),(1962,1139511323186667673),(1964,74357498236005667501957255),(1965,115461676862978686790393950),(1966,9076667379610442629270),(1967,9335065917328211706009),(1969,6896266878942124250284575321800708),(1970,1148557008100139191),(1971,9408965513851108581430),(1972,1130533264413204676),(1973,9335079428127093751968),(1974,1040445876421034153),(1976,1085491218409136281),(1977,72846193360510992623247496),(1978,9408708775685389566112),(1979,12148039828),(1980,119860593524904),(1981,9408978994411810865312),(1982,77078356052838589528449203),(1984,59243416400319521383055493),(1985,14905446628856040955950),(1986,1013402835428253844),(1987,1085491218543354009),(1988,77078356138432821441503394),(1989,1112516666678870180),(1990,13134550211474074664996),(1992,3579060210200840708116),(1993,76472859994756558921998496),(1994,77078356138414129206861986),(1996,837766848812695697),(1997,631425893818114609917518602402),(1999,1085469776657326242),(2000,262472306053471625982354407452),(2001,1261055727976554521),(2002,1031427681043259561),(2003,8892375574860163776647),(2004,1139547058925207648),(2005,77078245480481431196590214),(2006,77078356160942575187574974),(2008,846777347407716521),(2009,981897982155915292),(2012,3579060210200840937497),(2013,1085498367180931241),(2014,1932095923027591238),(2015,56494218272293881969218881507607855110),(2016,554659404806723919120503537800),(2017,9334921800490532847778),(2019,9408924974859943256233),(2021,6494042136800291659911),(2023,1040432131384615062),(2024,1040440377856041110),(2025,14093884496544566591535),(2026,3579060210200840953909),(2027,8449401512213265580165),(2029,2576170584953502760916402861260828),(2031,70126110063690805182537894),(2033,1116993324915409028),(2035,5152341178370962201361576002699430),(2036,1116978479696093205),(2038,13023910283276955811888),(2040,136354475008087),(2041,614065413200738163195948572694),(2042,12987016787981905371153),(2043,76473782579654369976492117),(2044,631422266376500917382956843142),(2045,9150670534184348155928),(2046,9372026980360896454806),(2047,136349105791001),(2048,1085497268139303088),(2049,9372053975570247237780),(2050,11474257655553352679453),(2051,74959156637158852818255925),(2052,3136239256746529595414),(2053,3210116310531607797785),(2054,9408708765239559299225),(2055,5030609565318356078354382596522118),(2056,1144050650633117751),(2057,1116992771669549141),(2058,4169401061503622692881),(2060,314470018906806646047871598609),(2062,626472621581014519846753796120),(2063,9335169517714578546716),(2065,136351656370199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720997,get4 s2720997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15842a6857d1a55 0x8245be88f902a2 0x24e40bc8901203a 0x224c4638ebb01b2) (w 0x1eca2b0c59902f3 0x27641428bf5054e 0x1c7c394894b0cf6 0x244439c8a050e7a)) (q (w 0x2b43d146c7918e 0xd94363854d1a0a 0xecc425836306d6 0x139439f81e5008e) (w 0x53c49e8ebb01b2 0x1d26449856102f2 0x21ec161807f1fad 0x29ac5618cf30496))) (q (q (w 0x3eb23d1c8c7072a 0x1ce433d85711492 0x1c3439287a313ba 0x1d244a79007118e) (w 0x364272851911f2 0x53c49e88931d76 0x3f542b081790b92 0x3b8a2b0c17901b2)) (q (w 0x193425f894b05f2 0x166441285cf096a 0x2b2c2ab8881137a 0x2df445381d1040a) (w 0x1d2646384e51cda 0x165c3d1c1510d91 0x2016463900d129e 0x201e2ab85991a51)))) (q (q (q (w 0x23e440288a7020a 0x5e42b089010e92 0x364449814f127a 0x16ac77a414f9d76) (w 0x14147d08ef482f3 0x5bc56c8783137a 0x13940cd814103ba 0x3640a780ff1222)) (q (w 0x26142c68f9a8ac3 0x1c343df896d1df6 0x1e0c3c0854d0e4a 0x5e46548ff3129e) (w 0x13942b088a70282 0x3fc0b488c71d76 0x3fc7c880d9029e 0x158647c80d9029e))) (q (q (w 0x2fb478487b50491 0x156c3c183290fee 0x13947f9816f0a82 0xdb407f81691222) (w 0xca2124c8a703ce 0x1efc4de8bed1f7e 0x104c7b487348a83 0x402c2b048058cf2)) (q (w 0x253a2b0c0d9029e 0x20562c685ab1eca 0x141403380690fc9 0x1e2c06a89bd02da) (w 0x255c2ad88191022 0x50407f84e51352 0x50440a8d0e81ab 0x231c75d8b7d03a2))))) (q (q (q (q (w 0x240406c814f01fe 0xdc44b447e58ac2 0x35b47ff8af890ff 0x24440cd82031f42) (w 0x22362a6858d1272 0xeec3df887f0f61 0x25d43c1890b076a 0x229c0e98ca90ab6)) (q (w 0x3fc48881bf111a 0xa4413d41bf828e 0xac40d2835504f7 0x1dc419e896913f6) (w 0x26a445088190fa2 0x51c0df8edd12ae 0x3fc3f288f90606 0x158448080d9029e))) (q (q (w 0x21fe1e383ee8fcb 0x399a446c2f90cee 0x223439e48df8e4a 0x26a4071854d1296) (w 0x7441c681ff1102 0x38e2cc88c716fa 0x5040718d0d114d 0x2b62071c0ff0b32)) (q (w 0xfca485c55703d2 0x7440f983a11cca 0xe342cc8edd1142 0xc0c0a3890b114e) (w 0x24043f280e311f2 0x13940a780ff0ac2 0x25ea0a7cebb01b2 0x5046ae41f38dc2)))) (q (q (q (w 0x1f96535873887e7 0x242e35f8ae70ba9 0x165c0a88a9717fd 0x1ce43b8875e928b) (w 0x26a428e854d1032 0x28ba3afc0ff09ca 0x4d45e149c38582 0x25b441c89930a3a)) (q (w 0x281650788ce93b3 0x69a513cb21134a 0x2a5e3a88a7d9b1a 0x1c62568c38d1341) (w 0x289e51389a51a36 0x1c943a784ad17dd 0x2be62a68a2e95cf 0x343a590cb2912ad))) (q (q (w 0x2ca60a085ab03a6 0x22862d583bf1141 0x27741f88299034d 0x2d7e1c681fb1502) (w 0x17025dac2c90d61 0x10842284bdd8d3a 0x344633b81a69a1b 0x26f44fd85f30a09)) (q (w 0x255c40c88110ee2 0x17ce07f84e5028e 0x121468ac54310d5 0x1aa45d289dd1342) (w 0x69c5f78e7115ce 0x228268dc8c71b1a 0xb3436c48a182a2 0xbcc5f083ef1a53)))))) (q (q (q (q (q (w 0x12d425f894b0c72 0x208c19785cf0dee 0x255c4d4896d01ce 0x16641c388c702a2) (w 0x346e3848d1a97c3 0x2e2a695cdeb078d 0x3b926a2c1fb0232 0x22826aec6030826)) (q (w 0x34ac1fb4d8d8606 0x2e5412b4d2b87e2 0x34ac1c58ba5078e 0x2be44d44b958bd6) (w 0x2e2c1f880e70582 0x363447583871ebe 0x16ac5ca88f902a2 0x346c4a788c70c6a))) (q (q (w 0x2be644989390412 0x401a5c5c68f0f25 0x53c4714b9583f6 0x238a6ecca271a57) (w 0x165c51388930f46 0x238c5be88f88f47 0x165c5ca88c70f46 0x1e8e2728a271126)) (q (w 0x2efc098857d0385 0x2c9c7168b7d1e0e 0x24e410488e30116 0x224c28c84fd0f46) (w 0x70e513831b118e 0x1a6c7398d110da5 0x12fc4d947a3979a 0x155c4408599137a)))) (q (q (q (w 0x229c0e882051596 0x224c272900d1ef6 0x231c3d1894b11c6 0x24e24d9ca270c5e) (w 0x26cc7bd8b958412 0x37640e1894f11c6 0x289c49f88c71126 0x26ce6b388f88387)) (q (w 0x2b725b0c8c716c2 0x23e461e80e702f6 0xe1c27e8aa517c2 0x231c6a288a70aae) (w 0x5ee102888103a2 0x2b762f5866f1ab9 0x155c272817b16c1 0x35142e48add114e))) (q (q (w 0x5ee27e8387118e 0xfbc56ec3c71365 0x5ec04582f914ea 0x229c1c384e50aae) (w 0x2f520bdc8c71a8a 0x24e47fd820915f2 0x5ee44988c702f6 0x28c09a8fcf1365)) (q (w 0x13942cb855711c6 0x231c6a288a7070e 0x24e41c788e28147 0x18bc0bd894b0146) (w 0x29d2051c893118e 0x1214471867f0116 0x1fd43658d1b13ba 0x18bc051894f0e12))))) (q (q (q (q (w 0x28e4498387118e 0x5ee20d82390c0d 0x4341c7c2291225 0x28c6ec4af9823a) (w 0x289c0e188eb127e 0x70e25a8a768147 0x2d861e383151c71 0xbcc2098dfb1845)) (q (w 0x2f8630286030e4e 0x9ca611cd8d119d 0x2f82688ca5113e2 0x19bc5c38c850de6) (w 0x35163548e7097c3 0xcba528c08b14a1 0x29444424d5d821a 0x289c4a180a2910b))) (q (q (w 0x29464a18d2a8147 0x3b22695c2c30d61 0x209447c85cf111a 0x2b2c36489bd02a2) (w 0x744463859909ca 0x2a04453855707ee 0x29d456e4d6785f2 0x155c46384e511d6)) (q (w 0x2a041f788a71ace 0x224c0458ffb05f2 0x2b766c688ea94eb 0x153449c81051701) (w 0x40344d08209114e 0x54456e894f1eea 0x2b7647588c71126 0x23e45be87491729)))) (q (q (q (w 0x24f424f88eb15ba 0x238c53a894b0c62 0x224c0518a510c5e 0x3d12051ca27118e) (w 0x29423a4c8391326 0x1b2449c4a51944e 0xfd447c820902a2 0x34442d582c50496)) (q (w 0x224c47189f10116 0x23e2364c62f118e 0x8241258939100e 0x238c0458f7b1a22) (w 0x294431786c9129e 0x231c5d2889306f6 0x23ac1c688a7020a 0x28e51380a3070e))) (q (q (w 0x1b260d58093173d 0x18a212bc2c304ad 0x18e43d148079fce 0x250c2cb81be8f47) (w 0x2c84032853e94a3 0x3fc0a38a510be6 0x344229fc943029e 0x3840328e390786)) (q (w 0x189c7fe816d02ca 0x20642f7888d0f16 0x39744ab80d50e7a 0x5042d588a71102) (w 0x24e40e882030416 0x23e40718b7d04a6 0x5a428c873f0a7e 0xc6c51388c71222))))))) (q (q (q (q (q (q (w 0x35632080a301fe 0x17cc071c599037d 0x346c46f893d11f2 0x238c0a780d5129e) (w 0x250c05181690a32 0x356513893f118e 0x1220dfc42f0b81 0x250c0518049828e)) (q (w 0x38e22f9ca271222 0xc341298e37078e 0x18742f9893c94a3 0x289c4638a5111f2) (w 0x24fc06a88eb11c6 0x69c6a240d5944e 0x38aa2f9cba50716 0x344477388f916c2))) (q (q (w 0x190457189f10a7e 0x23ac2f9894f11c6 0x3541c5837b070e 0x289c49f88c70146) (w 0x51c7fe88f881ab 0x19145f0453f826a 0x29d60e88ef294a3 0x20443078db50e71)) (q (w 0x26a44ab8abf0a9a 0x3fc27281470606 0x23e453a8b7c8c1f 0x250c0a788c70c1e) (w 0x16ac05180ff144e 0x29d671b83c68c1f 0xfbc53a804911f1 0x24f4318894b05f2)))) (q (q (q (w 0x28c30788eb0c3a 0x238c0a788c71222 0x1d7a024ca271286 0x250c071860f828e) (w 0x24f4318894a81c7 0x38c475861d1942 0x253c39288df11f2 0x1464471814f0092)) (q (w 0x231c4a180a302d2 0x3d4a024c0d5144e 0x226c59440d589b6 0xe1c1c688a70146) (w 0x4d4687461d944e 0x23e45be8a4703a2 0x3d9a307c8c70c1e 0x1c940d3860f01c6))) (q (q (w 0x2e941c5861d129e 0x28c1c6889b118e 0x238c513838711d6 0x3d8a024ca270092) (w 0x3f7a051c8d3060e 0x321417940e38496 0x18762178bdc8c1f 0x3e8a3afc6771f8d)) (q (w 0x104c5584abf8f16 0x22cc24f888a9563 0x12448048d191a2 0x19dc1424049944e) (w 0x1ca4634873d15bb 0x27fa571c7390de6 0x1a746b749ff8e22 0xe543518cf28d3b))))) (q (q (q (q (w 0x1a943684b2194d6 0x278e4f18af69653 0x2bde1d68a8d07ba 0x29243508d150ea1) (w 0x1ce433b867519e6 0x1c3439288c713ba 0x1c9c2b8873a96c3 0x2e561208e329703)) (q (w 0x239a5cfcfd5119d 0x1c5452687071846 0x193e471864f119a 0x3de25eec57d1341) (w 0x3f540244be18e4e 0x1aa46794c69919e 0x343e3588b0c990b 0x2e7a5aecb5d1a8d))) (q (q (w 0x221a5cfc049141e 0x177c0fe858d1dea 0x1cd4460847d16ce 0x34562be80490e4a) (w 0x34544738d8d1409 0x283c1cf88ce940b 0x281444c804906da 0x2302502cb9f11b6)) (q (w 0x15f45b38e8517c2 0x283c63488db03fa 0x3fc08288871132 0x2b02327c64f140a) (w 0x5e40244a058d1e 0x206e394881a9583 0x1cd25cfc6670d85 0x29325f0c6790b0a)))) (q (q (q (w 0x31a632788e70c92 0x193c68c87071845 0x2a74518464f98d2 0x308e0fa8edc953b) (w 0x2302327c64f1199 0x206c39e48cd88fa 0x343a40dca6b0e72 0xd6c1cb4c6995ce)) (q (w 0x23364668734872f 0x3e0a687c3031df5 0x39243c04d1585ae 0x135404e848a9a37) (w 0x27633c84130b0a 0x134422b861b089d 0x2b9c58685b110d6 0x178a245c70917de))) (q (q (w 0x15f4752461b9e06 0x75c0f088a71102 0x2bc26a2c93903a2 0x278c5694af1822e) (w 0x193e32788e293c7 0x33443a88ae71e05 0x268439a8ef70cf2 0xc8a6b3c725118e)) (q (w 0x272e18183ad1396 0x2452052c4890149 0x1c3c0ce4489861a 0x187631c861c833b) (w 0x2a7a34ec6390d39 0x13ac76143fd87fa 0x2a7e3868ed4922b 0x3c9a652c70f1949)))))) (q (q (q (q (q (w 0xfec2144d6f8e26 0x2aee7bb8aba8853 0x25726b1c59f1ac5 0x794681495d993e) (w 0x2aa61fc8aa8993f 0x3ac2681c30d1ef9 0x196479c4db59f0e 0x37661fd8ede8cb3)) (q (w 0x362a6f5c13f2011 0x90c75340d581aa 0x39762758eda9b17 0x3dca732c6f71eb5) (w 0xedc5b94e678116 0x2d763188b5c96e7 0x2ba1fdc3fb0931 0xe4c50840af83aa))) (q (q (w 0xa844f6867e8933 0x120c38e85fd0e72 0x15d439a86ef0a1e 0x3e4a736c7190dd6) (w 0x5042e64e71870e 0xfee32e83fa8b9b 0x2fc231ec63d1499 0x2b725f8c3930afa)) (q (w 0x2b7639c873d0e52 0x8a40b24e8194d6 0x8a67fe8ac50932 0x19743a386b901b1) (w 0x205c41188730baa 0x4d41d0895712da 0xc341298ffd0696 0x114232ec5970636)))) (q (q (q (w 0x16ac1a346b98862 0x1cdc74583f692af 0x3a2e24087349d13 0x1da440b83b119f5) (w 0x21143428597161e 0x18cc312894f0846 0x18341298b6b112e 0x211635b862f1286)) (q (w 0x224c0248f911271 0x5e44a74b0f944e 0x289c44981798092 0x289c560889299f7) (w 0x2f642c68ef49583 0x2b044a7870d1492 0x18bc26d8a77118e 0x12480588f90ac2))) (q (q (w 0x224c3278b0f1286 0x2fba560ca2711d6 0xa8477a8a490b1a 0x2b642a689a10e6a) (w 0x402c47c8d450282 0x139467d87250e12 0x2c3c2e48049118e 0xa8651388eb1126)) (q (w 0x206a0bcca2702f1 0x15345f78249079e 0x2b642c685a30b52 0x35140a08ef50e1a) (w 0x24f40bc900b11f2 0x1394150893f0c62 0x250c0248561118e 0x224c3278b0f0b92))))) (q (q (q (q (w 0x289c560894b11d6 0x926379873a82f3 0x3f44422861f13fd 0xa86317871104a6) (w 0x1414556840b1bb1 0x21b443789bd1026 0xa8449f8b010e8e 0x244415d81350296)) (q (w 0x39741d989430ac2 0x1554023836506d6 0x16ac27281e51986 0x4d43cc414b929e) (w 0x252c318893f1ffa 0x158447589390296 0x289c47c89430092 0x26c47b8414b8c9e))) (q (q (w 0x229a150c4e51f0e 0x1f843ce83df050e 0x2c9c40c81d103fa 0x21ec01a89a90a3a) (w 0x3ff47098e5f026a 0x252c318893f04a6 0x23e40a5808b0542 0x1584317817909ca)) (q (w 0xecc2d589430c9e 0x52e0248a27129e 0xd941b5854d0d8d 0x11c4258c0906c6) (w 0x16ac4a1893903ca 0x36340a5893d0766 0x289c4758049129e 0x5e42d582a08c3f)))) (q (q (q (w 0x187c513894f0c9e 0x35147fe8a728d8f 0x363447c89951c5a 0x253c024894b0b92) (w 0x52c49e861f0d8e 0x193c475894f1b1a 0x2d820a5ca2702f2 0x173a30fc8c71642)) (q (w 0x4d44128ac30386 0x155c56589a9137a 0x231c272861f114e 0x250c2b0862f11d6) (w 0x12449c81e50b32 0x52c3278a2711f2 0x403c0fc82fe8387 0x94c04581bd114e))) (q (q (w 0x18c449f8e3d0c4e 0x139447c81c31296 0x18bc0bc88eb07ae 0x250c024864f0ac2) (w 0x289c49c85990296 0x396c0e142ff8bde 0x12447589390b32 0x6f455741c3944e)) (q (w 0x250c2b0862f0116 0x70c4a585cf8092 0x396c47c82ff127a 0x23ac0bc89390b32) (w 0x52c51380490c9e 0x110402f8ac28387 0x136c7c38bd314ee 0x231c3868c610116)))))))) (q (q (q (q (q (q (q (w 0x122a17fc8f90c5e 0xa54524823f0072 0x24fc1298e1304e6 0x18bc46385ef0c62) (w 0x384c7d584548917 0x3acc1178d670bba 0x361c56189f51c5a 0x22c245893d1e52)) (q (w 0x1c34392862f118e 0xbfe17f894b11f2 0x396c1b6858d203d 0x52c0e182ff073e) (w 0x23ac32781790ac2 0x289c4a184fd0a32 0x229a0a5c04907ae 0x253c0a58f55137e))) (q (q (w 0x3a020bcc049144e 0x284471589131f4e 0x229c2a6839312aa 0x231c27289bf1986) (w 0x1584317814b0b2e 0x289c4a1804911c6 0x24fc388865c8387 0x70c56d894b0c62)) (q (w 0x224c0fa88e30ac2 0x1244a1893902f2 0x289c47c894f0296 0x70e51388e282f3) (w 0x2f1c3c58b77154d 0x26a428e854d1032 0x52c51388c709ca 0x23e40e18d4d0ca6)))) (q (q (q (w 0xbfe513889302f2 0xbfa1cfc1dd1125 0x253c024839f0b56 0xa8447142ff944e) (w 0x289c4a782ff0b56 0x1a1c214417982f2 0xdbc50242ff8d1a 0x21cc1ef874706ce)) (q (w 0x205c2ad85530fc2 0x139428e89a91032 0x8a445381e70b56 0x94c72f8e390742) (w 0x18bc318893f0a7e 0x13f428c81c30ac2 0x253c02489111286 0x252c0a588f9061a))) (q (q (w 0x17bc513889302f2 0xa4e14986c08453 0x52c1efcadb11c5 0x8a6513822911f2) (w 0x21ec0c18af9127d 0x245c045862f0c62 0x13f42f788e30ac2 0x5e44a580491286)) (q (w 0x289c0a588f90452 0x289c0a588f907be 0x25747d3891282f3 0x8a61c989551422) (w 0xf7e26884c50011 0xe4c4aa8a11071d 0x5e45139010871f 0x10a6648861682f3))))) (q (q (q (q (w 0x231c5b08f8919e5 0x3fdc4d4448b98ca 0x122c47c81510e4a 0x14fe513814b02f2) (w 0x24e22a9c48b2045 0x3bd429f88930542 0x289c024894b11c6 0x22c73387528543)) (q (w 0x1ac59b453f96fe 0x24f429f88931fe6 0x24e45348b7f114e 0x168c2d483ab0b32) (w 0x13942a982a10b1a 0x1c941eb88c71222 0x5e44a5848b11f2 0x238c2b0862f0296))) (q (q (w 0x1ae51389430092 0x2022150c1e702dd 0x2a9c7d8448b8e12 0x94c1a583cf1492) (w 0x1c3456d8631127e 0x408c29fc8c7061a 0x5e44a180490ac2 0x30b22d1ca270296)) (q (w 0x229c1c98afb0602 0x308c44989a90aae 0x1242b0853f11f2 0x289c0a581791286) (w 0x166403581c30b46 0x68472f83d88b53 0x299c0e582411352 0x1f443ce83ab1a8a)))) (q (q (q (w 0x139428e88190fc2 0x158429f88f90c5e 0x70c2d189430092 0x1c9453488a700d6) (w 0x52c0bc85a91272 0x2f9c4d045dd944e 0x168c2728ff30a9a 0x23e41d5872514d2)) (q (w 0x70c4a185610a7e 0x24e46a2814b00d6 0x12451385a902f2 0x24fc245886a8b47) (w 0x2cec31885690af2 0x1adc463849f127a 0x17742c685a31272 0x250c0e185610b52))) (q (q (w 0x5e40a58049144e 0x2b947b8406b80d6 0x38ec227414b892e 0x21e40c24179830e) (w 0x2bd4304844b0836 0x1ad433d87370de6 0xfdc1f883c3078e 0x122e742861a8897)) (q (w 0x122c4f585b719d5 0xf72245c9391f52 0x2b94215449793c6 0x127c0a5442b9ee2) (w 0x26e43728afc8297 0x27246d34561828e 0xf420fbc1f7097e 0x168e77b8c6906b6)))))) (q (q (q (q (q (w 0x2f2a2d4c68f13cd 0x30ac19c45dd8282 0xffa304c3ad0d2a 0x1cb41bb841b00ee) (w 0x187c72c461b9a4e 0x41445389390092 0x2b230fca2700d6 0x165c07f88931286)) (q (w 0xaec056c939129e 0x124488861f129e 0x23ac49c89430386 0x24fa15dca2700d6) (w 0x39fc31881f914da 0x39c2e781bd127a 0x53c317804907ae 0x41445389391286))) (q (q (w 0x1ac07f88930116 0x3964513894b0386 0x289c47589390092 0x6f40568798837b) (w 0x12403588eb0576 0x289c49c89430386 0x34f44aa8420815b 0x3e5427e8fe90726)) (q (w 0x1d9c05541bd918e 0x154c5d788f9037a 0x186c35b89390092 0x231c4a1814f0c5e) (w 0x39c0e180ad144e 0x291447c40ab80d6 0x39c4498fe9178a 0x9ca0deca2700d6)))) (q (q (q (w 0xdfc5538f9f0496 0x10241fd42bb946a 0x264c0a985010eca 0x208c5858d05137a) (w 0x13ec0f78557104a 0x8a4453810301e2 0x22c15d88f9075a 0x2ac4a78597037a)) (q (w 0x39c272861b127a 0x124463891100d6 0x250c0e1814f0c5e 0x2ae0568a271272) (w 0x1eca0a9c67d0011 0xcba0dec2db05ae 0xe3c12786a91dd6 0x231c30d8abb0726))) (q (q (w 0x23e41d687468453 0x1344c98fcf05fe 0x2c2c6828823026a 0x13944a7859709f6) (w 0x26ca026c55703de 0x3c42ab804d0a7e 0x24fc11488a70206 0x252c30d893d0c62)) (q (w 0x139427e80ad0156 0x124463806b01ce 0x250c0e1814f0c5e 0x224a026ca271272) (w 0x41407f88a71f0a 0x70c03580e711d6 0x2282055c04d144e 0xcbc47c894f0602))))) (q (q (q (q (w 0x39c1c98a4517ba 0x2ac0268a2700d6 0xaec0a5842a815b 0x14642e288c70116) (w 0x53c31780e709fa 0x2ac02689430386 0x1ac51380ad1fd2 0xcbc3f08ab281e3)) (q (w 0xeac28f87551032 0xb7447c842300be 0x8c4440887b196e 0xa3c0e88207026a) (w 0x2c9c6c3808b093e 0x2b47f480f11296 0x53c317804d0156 0x139427e85190092))) (q (q (w 0x250c0e1806b01ce 0x18a2024ca27118e 0x1bec1a6404d9aca 0x10dc200406b8dda) (w 0x39cc3af8a488157 0x2b410f8b6a815b 0xd4c1d08746815b 0x18a42e086fb0d0a)) (q (w 0x2ab428e8423026a 0x165c388896d1326 0x40e09a8e2081e3 0x52e5538c110509) (w 0x3c00980090809 0x70e3798738829f 0x25fa114c1351bc9 0x235a147c3f30282)))) (q (q (q (w 0x16a43d842bb8092 0xbfe1b2836b074e 0x1f121a9c96102dd 0xe3e1b98329044e) (w 0x1eac72a853b0a35 0x345417f43fb8fd2 0x14ec0a2851c85ff 0x125a1fdc7ab07f6)) (q (w 0x13c4435442b874e 0x13967f685d4893f 0x13ee08984f31465 0x5ba28fc3c915cd) (w 0x14fe2ea835186a2 0x154e0ef85990282 0x1b622d4c5f31341 0xd428b45c58d3e))) (q (q (w 0x186e20f8b110b9f 0x2b8c5d283eb0b89 0x1c4426d89f90c72 0x137444045c58aea) (w 0x15d42f381db0c3f 0x238a313c1d11272 0x22fc4c7464f8d32 0x86c1a7465d8e4a)) (q (w 0x123c2ea469f843a 0xf7468a83e0891f 0x2482363c3a70d53 0x2a42372c5690af2) (w 0x1442396c5eb0c6a 0x13c458f8d510256 0x270c1fb47538e4e 0xfec7c1475587e2))))))) (q (q (q (q (q (q (w 0x3b1c2ea83230d1e 0x26144eb8d330ba2 0x25b44c980f1105e 0x1e0c3c0878b0f7e) (w 0x3ff42cb813502de 0x7d452689231252 0x246c47e863f0ca2 0x1834481891f124a)) (q (w 0x347a1fdc2530092 0x5040b7878b105e 0x19462a68583113e 0x2dba081c6f70205) (w 0x5bc3c0896d1326 0x22ac480894f03ea 0x1ce42cc87250206 0x40e12987110386))) (q (q (w 0x9b4773829f047d 0x1d9e72b894e8ebf 0x193c1fd86510205 0x15b42bf886a8207) (w 0xc8c373828e87f7 0x19461608284851f 0x22ac4808599051d 0x40e327810306c6)) (q (w 0x22ac3ccc3f31201 0x193c08187c30f12 0x40c6f489388207 0x23aa081c64f0e22) (w 0x40e32781031156 0x25b44c9868513ad 0x175421188230b82 0x23e2404c5971636)))) (q (q (q (w 0x193c081881b952a 0x1c9c60f886a8207 0x1efc14748458dea 0x253a147c16f0f06) (w 0x2b8c05683631b9a 0x253a056c8c70e22 0x1ce44d0871f165e 0x228602489250aea)) (q (w 0x1c943a8858d051d 0x3734639894f0742 0x264c3ef88a106c6 0xfcc0ee87810f12) (w 0x23ac48087110282 0xecc24b428f9156 0x115c2788e349143 0x22fe20c80831aa2))) (q (q (w 0x193c081828f1035 0xbe444686da8207 0x22045eb8e7a851f 0x12d4147894b097e) (w 0x146446f894f1012 0xa3e45588c704a6 0xdec10780891a21 0x94c5be828f071a)) (q (w 0x19044558939118e 0x22ac49c814103be 0x225c5d68a38851f 0x1ce40e186f70c4a) (w 0x3f8a312c2530e22 0x291c1a58ee700a6 0x2e941f383eb1a22 0x1c442e2862506f6))))) (q (q (q (q (w 0x2df42ba85a904a6 0xa3c32088ab118e 0x206c02488ab124a 0xe9a081c64f0206) (w 0x153468f428f85b6 0x17ac11a8b108b8b 0x17044bb8afe8c4b 0x256c3a083a10d0a)) (q (w 0x1c442cb80f10dbe 0x3ba2078c99312da 0x1d0637b86fd16a6 0x1ec21c7cf83071d) (w 0xf8a404c36706de 0x1ec2147c3dd051e 0x5ba1b4c36906e2 0x7c2fd481b83be))) (q (q (w 0x19d46ee8c1e8bf7 0xa3c13b8f82911b 0x16ac68346c78d8e 0x1bec71c4897965e) (w 0x108c34283a10c5a 0x147429089d712b6 0x237e388896d1326 0x256c3428b6d0a35)) (q (w 0x22ac449451b8e8e 0x40e32781031112 0x1e92327c4dd08ad 0x2e544eb47a589da) (w 0x4aa444cf111c62 0x145c37a84f31b0a 0x22ae20b85751a76 0x2402481c1131225)))) (q (q (q (w 0xef43d24917952a 0x25b47248e310a3a 0xf8a3d2c14711a6 0xa261b583290512) (w 0xfcc3c0896f121d 0x264c444490f8206 0x22262cb814712da 0x1d12487c90f122d)) (q (w 0x392248bc7d110ea 0x5bc3c085ab077e 0x172454a89250c4e 0x206a313c049028e) (w 0x206e3138939028e 0x13c49e8e9d0f49 0x22247188f110c6e 0x1e0c3c087bf12da))) (q (q (w 0x183449c85971036 0x189e3138303028e 0xe840b789711e01 0xfec49c8ae703d2) (w 0x34c42d488a70aea 0x2494313894f0e12 0x51c4878a95118e 0x2a0a081c1030092)) (q (w 0x23aa313c3ab03ba 0x1a644718103152a 0xdac16d89ca8207 0x206e08188928f4b) (w 0x1c0c38a863f110d 0x1f92081c1031036 0x3a0444e463f8b06 0x1c0e10d8253049e)))))) (q (q (q (q (q (w 0x28cc28b88c31311 0x31f478947158b06 0x316437986f70e3e 0x1f9638f896d1326) (w 0x206e07385ef11a9 0x22262ba86f51a75 0x39c40d8dd11279 0x218240dc5750206)) (q (w 0x13c42e348c38dea 0x15d46b4861d1466 0x1a142118eec8c3b 0x25b44c98ec10a42) (w 0x3734480490f8282 0xe541c0890f0fae 0x15d4461873906c6 0x39c40d88a70c76))) (q (q (w 0x13240dc10301ee 0x14544b3864109c6 0x160c39a88c10906 0x16ac40d8938809b) (w 0x3c00983fe9037 0x107e20f841d08d6 0x249240dc81b11c5 0x13240dc81b0092)) (q (w 0x94c3f280f10c6e 0x1364b685970e22 0x1eac27587210bb9 0x3b1c2ea86c7096e) (w 0x1340fa87d71046 0x244445389011296 0x1362cb88f91286 0x1d7a078c25301e1)))) (q (q (q (w 0x3a04381866f05ca 0x22c444e85831b5e 0x160c05645dd8c76 0x3c43eb88a71202) (w 0x39c026863b0bba 0x238c40d810301ee 0x3a6a026c049124a 0x2b610187391112)) (q (w 0x28ca078c2030ea9 0xe342c187390dea 0x39c0248925114e 0x23ac026810301ee) (w 0x1f3c40b8896809b 0x51c6f287d110ea 0x177602688eb1202 0x2b62c1838d0159))) (q (q (w 0x1db43e888750ecd 0x165c0a3873f1e02 0x24940568939077e 0xe3407840ad8092) (w 0x39c05688a681e3 0x40c07b804d0bba 0x1c9c34e886a809b 0x3a540e187390dd6)) (q (w 0x2494453838d0b06 0x40c02480f7009a 0x13634c88eb0bba 0x2b62ba8dd111a9) (w 0x374438a41c3914a 0x321431f45dd8b06 0x18fe39285830cba 0x70a34ec30319ad))))) (q (q (q (q (w 0x40c07380f70bba 0x3eca0e1c049124a 0x35d463086750b62 0x229439287091c3e) (w 0x96430e47039152 0x160c46588651d02 0x3c235886484b3 0x35d463086750b62)) (q (w 0x96439287091c3e 0x39c28c87031272 0x1340e1810301ee 0x9665908a3c8387) (w 0x70e02481c31249 0x229a30ec04d129d 0x231c31f470381ee 0x1c5630e81030e06))) (q (q (w 0x5cc3ba804512c9 0x39243e78781102e 0x16641d58cd7202a 0x1c5447c81470606) (w 0x24444a5890103ea 0x3ec30e87031a62 0x24940e1810301d6 0x1f5c6e740458092)) (q (w 0x240447c8e4906c6 0x18fc1d0858d0e72 0x39cc6ba85831a62 0x231c4a788a70e4a) (w 0x11408180f7009a 0x239a022c049124a 0x40e022804d152a 0x70e22e84610b7d)))) (q (q (q (w 0x116022863d0205 0x18f4476410391d6 0x1360228103009a 0x1684081c4eb0a39) (w 0x1a6402688928b43 0x187609a8896809b 0x10f431684b100c5 0x11e4252800e887b)) (q (w 0x18fe2ba89f88c7b 0x238c045864104e9 0xb145d247039126 0x147a38ac3f507ee) (w 0x38346c4451f8e1a 0x1d5633784170c8a 0x143a3b3c1011d39 0x29fa3f2c56d09e2))) (q (q (w 0x25b4726481b8116 0x5bc3c187810f7e 0x50444bc0f71113 0x1bbc37e834a913b) (w 0x3c0475b87ce914b 0x25bc7a348a982a2 0x9f413f83d49163 0xe2c0d38e829187)) (q (w 0xc2c0688cd29197 0xc2e13e8ae881a3 0x3c201812b0a29 0x107c23580130012) (w 0x36c16348ed8cf2 0x22a228ac6ff0a2a 0x239c44c8887077e 0x243e3798b869153))))))))) (q (q (q (q (q (q (q (q (w 0x356248fc5831b09 0xc0c1b680f7147e 0xcf4371842892ab 0x10a62b086e715fa) (w 0x143a2b0c2090c7d 0x74c44e46e38dea 0x233a44ec3630b56 0xbcc45483ef078e)) (q (w 0x350439c86770e52 0x221c0788899113a 0x15842ba873f115a 0x22662d88d748ac3) (w 0x35e244ecba515b9 0x194c07148a98796 0xcb2071c27d05f2 0x87610c821d070e))) (q (q (w 0x34fa214c1470851 0x82474248ad870e 0x1aae35588a892bb 0x131431184ad0bbd) (w 0x13142ef48a9885e 0x25c606b812a92c3 0x127e69d8961093d 0x115c45f84f31c55)) (q (w 0x233424188e3183e 0x22fe31785751182 0xe1c483867f1a81 0x241e2ba88c10dee) (w 0x1bac37988a91089 0x22fc39a48a98aea 0x24f4318893f1152 0x22a6317894b0aea)))) (q (q (q (w 0x107c4768ddd1c39 0x11ac20148bf8aea 0x1bd45f0800f11db 0x22fc70e84fb163a) (w 0xfca27dc575083e 0x52a45fc3ab1a36 0xba45d249779d56 0x26262ac85d692ff)) (q (w 0x5443b68f3b14f1 0x7a44bc4995877e 0x26a6043845692f3 0x26c659c86df13b1) (w 0xe8a371c6e30e71 0xe8e1f183dd05b6 0x158a4c4c4bb1311 0x10944cf45639da2))) (q (q (w 0x25b4247499f8d12 0xda4191448f9326 0x17442a88bf486d3 0x1a1c75f49b38baa) (w 0x26fe1e087469373 0xe8c40483a90eed 0x21e40c147778f56 0x193422b49c38a2e)) (q (w 0x37fa4e4c4170116 0x1be455849cb8992 0x278e74e876293b3 0x1d924fac1471aad) (w 0x11424ffc0fb01d6 0xdda513c64d082e 0x264c4d843778c9a 0x28d616b82469363))))) (q (q (q (q (w 0x17ee58982270bf5 0x285e1c38a75142d 0x311251cc64d1521 0x2ac2294a3f8466) (w 0x18940458e15082e 0x11f423c86028157 0x1cb410c80aa8c4b 0x3c4ec8c1e8157)) (q (w 0x1f9422984a10882 0x110620b808b1392 0x2232396c0090805 0x3d4404488d8aea) (w 0x115c02b844c81eb 0x2e941f38ce293b3 0x1b8c522c6fd0dde 0x29b65be80371aa2))) (q (q (w 0x241c1c384110dc5 0x22be10e88ae94e7 0x29ca4cac5ab1329 0xdb47344a738aea) (w 0x131c269800894ef 0x514213852094f3 0x2a562768eac9507 0x1b02556c2011ad9)) (q (w 0x120c39d46c185b6 0xa0c1408976955f 0xb7c3b087b69567 0x2b061b680469577) (w 0x14aa4e9c15d13a5 0x160c5104ac38b6a 0x10cc320862895b7 0x32943a585c095bb)))) (q (q (q (w 0x237650088dc95c7 0x250a500c0811e91 0x1f846e648dd91ba 0x2ba633183fe95cb) (w 0x5ba57aca930a05 0x237447b4af981fe 0x1ecc5fa85d291bb 0x23de2ce85d28f67)) (q (w 0x2a8a57dc2c516e9 0x6bc0c94afd8dda 0x37e39c80df06ba 0x1c9c26d8d3b1199) (w 0x2bfe49284f10ad2 0x2c2e39384611181 0x60a141c2830325 0x111c39c835d035a))) (q (q (w 0x1c9c52d80df0a5a 0x6b62b485e30bbe 0x111e26d8f0d1199 0x23ac6cb89bb12d1) (w 0xd8c0d7820d1436 0x253c389873911f2 0x2d1406f8ad50a5e 0x224c49884f514b6)) (q (w 0x119426d84dd088e 0x15a42ef85e30e4e 0x6b449840df8092 0x1242ef8727088e) (w 0x379206fc56901be 0x6b647c8303200a 0x15a44668f0d15fd 0x177c06f84db0e4e)))))) (q (q (q (q (q (w 0xc1c2a040df8ad2 0x4414141af8dce 0x111e2d780de8507 0x19dc2a0c38b0e79) (w 0x2bfe522873894b7 0x9cc13585ff047d 0x1ab467b80e28bff 0x17fc03b80b905a2)) (q (w 0x2e941258a471682 0x1cd41c583e707d6 0x119438687110e72 0x111c39385691436) (w 0x592587c2090416 0x2d0418a85ff00ee 0x2e941258a470696 0x1cd41c583e707d6))) (q (q (w 0x1d4a0b2ca1b0e72 0x23622ffcd3b0bda 0x15a4223820902ca 0x13c42ff41658e4e) (w 0x594024804d124a 0x82439385691436 0x15844604165941e 0x23ac492894f1a76)) (q (w 0x2c3c46c8a1b0092 0x283c0b286ef0e1a 0x111c393856908c2 0x23620b2ca0f118e) (w 0x238a2b0c8b916fa 0x235a2ffc8c716fa 0x283c2ff475396fa 0x15820b2c1650bff)))) (q (q (q (w 0x111c0b282030092 0x158445b87528ac3 0x1c9c0b28203123e 0x15865be8bd482cb) (w 0x1d4e45b8e6d118d 0x15d450b80e31139 0x350430086e281c7 0x18062ba8c45070e)) (q (w 0x22ac26284a71dfd 0x13ec22e8575093e 0x127e73681650c02 0xd3c43782411ce9) (w 0x253c3758e650d0e 0x35c60f8b571182 0x2354536812b09e6 0x38c45487411296))) (q (q (w 0x39b449e85e90aea 0x80c026893f11c6 0x1d4c2ff8815093e 0x27c41f740e39cda) (w 0xe1c53a87290bff 0x127c0718a1b1e9e 0x2492071c7530aea 0x1ff2071c0e3141e)) (q (w 0x1bac38980d716f6 0xbf456f834b0692 0x8dc1e383ef0c1e 0x311401a830d070e) (w 0x8de46482f1187a 0x176448c8ee11895 0x15845f88f4f0aea 0x8de07188c9046e))))) (q (q (q (q (w 0x9f412f8c5711ad 0x1c4c0af8f5d069e 0x38c46c83150016 0xbf6216852a84bf) (w 0x13bc791812b10c1 0x15d407888d9093f 0x8dc071825f11ae 0x3a8c742846a81e3)) (q (w 0x127c2ba838d0406 0x4445c88b71e3e 0x38c11b80f104bf 0x16cc4b040f182ca) (w 0x2df45228d3a846f 0xf1c2ff45618aea 0x350439c867b0e52 0x59451f825f0ac2))) (q (q (w 0x15862ba80f101c6 0x18060718e6d1261 0xe1c50b8ea3120d 0x3a8c00947419192) (w 0x3b841a685b307ce 0x2df424f831502be 0x3c7c3a0825f159e 0x5942b086010e26)) (q (w 0x118a078c0f101c6 0x282c492425f8106 0x312c0af8f5c8ac3 0x2462300c30d1c6e) (w 0x38e07180f10ac2 0x65a078c7130c01 0x57c1a680e50786 0xf0e389831509ee)))) (q (q (q (w 0x176420081530e79 0x594299852f0a62 0x220a9cb7d0e26 0x29ec57f85790a66) (w 0x3d741f381530dea 0x2df43898a0d069a 0x54e0b28acf0786 0x15861f38a471749)) (q (w 0x1bf42b08cf50a5d 0x2df438981530dee 0xc4c1a185fe82a7 0xfbc1b089f08687) (w 0x1bfc30c85ec8ac3 0x138c1c445ff8a56 0x9b413580650bfe 0xfa41a2867b053e))) (q (q (w 0x1ce42a68561078e 0x744389873719ea 0x594567819516fa 0xa921a1c343026a) (w 0x14ac200822d004e 0x9e37a85d90e5e 0xa7c135825f10d5 0xd14013873d0cfa)) (q (w 0x1ca44f883ef078e 0x282c38981650686 0x584567889b16fa 0x54c0b28acf0786) (w 0x12ac25482d0804f 0x176429584010012 0x11f4004425f8af2 0xd0e29585df0942))))))) (q (q (q (q (q (q (w 0xb4433a8add0d59 0xd0c2d980b90012 0x118c22f886a8173 0x3ba412f8a0b0172) (w 0x92c1a586fb04be 0xf9c1f58ba5148a 0xf0c0a98161004e 0x2df417880f1025e)) (q (w 0x38c27e8165159e 0x282c4638b4d0e26 0x2e65058892804f 0x283c4984027804e) (w 0x9c071c0e30092 0x3c602488d8804f 0x1b220a9c5b305f9 0x97e1b18ba5054e))) (q (q (w 0x332c77086630805 0x1c4c262842d02a6 0x9c47142f18b66 0x33aa013c0e31416) (w 0x2d9c7bc80e38b66 0xffc63387d285fb 0x4c00489411042 0x20ec45c4343801e)) (q (w 0xf0e2ba88d68713 0x2e945e4815d1261 0x9c1048a0f0896 0xf0c02483890092) (w 0x4c0984389804e 0x574071818116e2 0x3c446b43c38412 0x5945b3857d0786)))) (q (q (q (w 0x8241c48f6b0aea 0x1c09840f1804e 0x2c9c5be8e711e0e 0x15d42be80f10116) (w 0x3982078c0270412 0x12449683898e26 0x10042018e1d1242 0x11ac009800907fe)) (q (w 0x38645b380f11d0a 0x9e013820902ca 0x3c649680491241 0x1c3c29586f90c59) (w 0xf0e37c852a82cb 0x1332225c70b1535 0xb8413544cd8b66 0x2d9c57d8f790116))) (q (q (w 0x158610480e3088e 0xbf6104844705f9 0xbac0988db51b05 0xfdc17e8b271ce2) (w 0xffc70e8c67174a 0x3c009846b0806 0x38c2238b670012 0x2a0409842fd8412)) (q (w 0x8245938e7105c2 0xe1c35a83f08263 0x1584098823b1ebe 0x387417e827d0502) (w 0x4c235840307fe 0x38c2238009001e 0x2b0a098c20916ce 0x58c29842818e16))))) (q (q (q (q (w 0x9c231886b0e0a 0xbf62238c670262 0x97c6cb87cb0f21 0x3fa4453888111d6) (w 0x249444988f91286 0x1534013838711a6 0x1cdc4a7857d0aea 0x115421085fd04bf)) (q (w 0x371475e8705089e 0x54c2ba81d10416 0x123411b80e30b66 0x319c17e8e47001e) (w 0x14ca17ec4470262 0x1586006846b02c6 0x10842fe864904bd 0x82c75e844f08aa))) (q (q (w 0x8dc07185b303a2 0x100c723800f091a 0x319c17e86f509de 0x111c09880270ac2) (w 0x282c13588e284bf 0xe2c1c383eb047e 0x1742278ea30826 0x10d45b384d100a6)) (q (w 0x158650588e285fb 0x1f241b187bf12d1 0x23ac2278d971d46 0x195403b889311f2) (w 0x134409880270ac2 0x1bac5fc4561886a 0x249432a88d68bff 0x17fc50d8db90ac2)))) (q (q (q (w 0x1cd22b0c579086a 0x158471746018bfe 0x15e43008db90cf2 0x1dc473843509a2) (w 0xbf43008483089e 0xbf62688579086a 0x2bb44b48291015d 0x1f243e787bf0f36)) (q (w 0x311c42b83031b2e 0x5410c813f077e 0x1f543fc87ef10ba 0xbf422f882d103a) (w 0x82c101858d025a 0x36e45b384d10bbe 0x234c12f846d0af2 0x24096c131004e))) (q (q (w 0xc0b1425f8026 0x14c42a285c28523 0x1a343a342fd8a5a 0x7c28445458b36) (w 0x20bc3c580fd02ea 0x182a2b0c825137a 0x38fa30cc4170c9a 0xffa397c6a70872)) (q (w 0x5ba3a0c16102be 0x10a200dc1730036 0x299a214c245084e 0xfc0218cd91b5a) (w 0x1d4e25780ba8087 0x1e4638585b517dd 0x5bc0ba80411871 0x1bf46cd47cb99d2)))))) (q (q (q (q (q (w 0x10400f83fc8fa7 0x5bc0ba85090a06 0xb5416b84c287fb 0xc540af80e485ab) (w 0x1bf4295450389ee 0x100c29547d58de2 0x12447847ef8802 0x12ec5fb47fd91e6)) (q (w 0x208663d87d6902b 0x10cc10d821f0c51 0x2ba210fc8b90e1e 0x1c3c6f7844d1b66) (w 0x190c6c0482d8866 0x215e2da844a9077 0x2e1a42ec6410fd9 0x15ec6e448618e4a))) (q (q (w 0x22a60798f4c9137 0x2d92442c6551109 0x22143f648ab8ae6 0x340038011118e) (w 0x22de2da85e4910b 0x184a1dbc3b718bd 0x87a207c615081e 0x1c489421f90ba)) (q (w 0x22ca30ac00d0022 0x26943f6485d915e 0x185400680070022 0x18562bb8516800f) (w 0x22ce16e81f107c5 0x11aa45cc5771829 0x244a464c5730ace 0x1c6443548d78e0a)))) (q (q (q (w 0x1c234846308be 0x3f43b148d791ae 0x1f8c20740ed81da 0x22d618188b48fc7) (w 0x1dd2475c1df15f1 0x224270413b8276 0x244a483c44d08a6 0xffc35b89070caa)) (q (w 0x1c22f84630802 0x38743f947ed8fda 0x1c20183ff0fda 0x1fb407887f28fdb) (w 0x117c231846911ae 0x16cc6d140f1800e 0x235e2d78da28fdb 0x2aba483c995129d))) (q (q (w 0x144a490c6f30902 0xae461d492d823e 0x2407842b98bd2 0x391c00989419282) (w 0x26944a74a3f89a2 0xa5414f8e8c948b 0x2914473429584fa 0xe601c85ce948b)) (q (w 0x173e6c484171c1d 0x291e7ae83130509 0x22533ce030a59 0x2d0a536c5810ade) (w 0x330221cc70f0872 0x16bc7054a7589e6 0x24b620c892c94f7 0x1852540c56f0a21))))) (q (q (q (q (w 0x45428846158236 0x36c2004aaf89e6 0x26944724ac3806a 0x162256ece6d159f) (w 0x26b2574c45d08ca 0x128c2704afb9a4a 0x319c216800895ff 0x107620e8da0961f)) (q (w 0x286230857b0141 0x174a2bdc47b08ad 0x208c68f4b119306 0x26d41ee4b279c92) (w 0x1f8c3d649b58b1a 0x2cde54587d68fc7 0x2ada59dc0030255 0x310255bc7d1107a))) (q (q (w 0x34ac1f74b418c62 0x2adc4374b438e9e 0x340255bc74310ea 0x2e943074b4d89a6) (w 0x151c37f460f85d2 0x36e06b80db0a5e 0x175a2a3c0e10dfd 0x13bc295435186a2)) (q (w 0x28e611a8a3896a7 0x25aa5b0c7131a15 0x25f625284a112fa 0x3d0a5b2c70516a5) (w 0x2dae34388391326 0x336a0f6c4bf03d9 0x29f457341098212 0x1c2c54b4a7d8e16)))) (q (q (q (w 0x2db62cf8e06952f 0x18a25b7cb0f0a59 0x10cc2f586350592 0x1ab635686b30e1e) (w 0x91a359c9811ea1 0x3154229404f809e 0x2dd62da8ad49303 0x149422784831d15)) (q (w 0x2060408d1696ef 0x389a5bdc419089d 0x16ec2254b7d88ba 0xefc6f8444b8d42) (w 0x2dfe3858c788d43 0xd3a5cac43f1afd 0x2eb6389831502be 0x2ebe03b8431144d))) (q (q (w 0x100241ac4171069 0x2d946d58d9301ae 0x2f162cf8d9c96cb 0x152a59dc00b1675) (w 0xfb25e3c50f1e3a 0x1cac6db4bc986f2 0x33441668a9a9797 0x28823a8c7250ea2)) (q (w 0x2d962778d5116ca 0x1dc40828a931595 0x2a4e41289bd105e 0x32406681f9014d) (w 0x10643a08c569597 0x1408b80a08e83 0x2cf461240a183fa 0x10cc4c04bd3868e)))))))) (q (q (q (q (q (q (q (w 0x165c24749819bde 0xd6c14b8650891f 0x2f5627b81628ca3 0x1c2c2da852b1746) (w 0x103600f840c97bb 0x2f8609b813d0eb9 0x2f9e10085771d49 0x157e2b284590abd)) (q (w 0x3d622b2c0f10ff5 0x2b2221fc711087e 0x16ac4f347fb89ea 0x2e9e0ac8ba69593) (w 0xc3457588ef1775 0x444091856495d7 0x107e20f86029777 0x2fc649280491261))) (q (q (w 0x144c287856f1675 0x47c2314bf789e2 0x15cc7bc4bf9821e 0xc4c35a4c118ace) (w 0x159431c84528d6b 0x115a60ac40107fe 0x1332611c41109a6 0x19f42a0420b8416)) (q (w 0x117423085bc899b 0xcbc18880f088c3 0x69a11cc3350472 0x15d43724541800e) (w 0x37e2d880de8b7b 0x2bc233ec2191585 0x87450b46e583f2 0x2ae32680aa843b)))) (q (q (q (w 0x235a45bc209116d 0x19145a648d789ea 0x25f62dd897c942f 0x2d5238ac21b0e29) (w 0x2ac2204ac382b2 0xd0e23583428157 0x2baa10dc21b1059 0x11c476944419eee)) (q (w 0x9e613c82d4905b 0x2dda16ac599164d 0x168c1cc4aeb8dea 0x7560ea86c88733) (w 0x30fa13cc27905b1 0x1cac44c42d989b6 0x64618a81908b47 0x1b263868a4917b1))) (q (q (w 0x263244ccbcd187d 0xe2440e498d92de 0x1a821c4c4010806 0x16d43a846a18b3e) (w 0x5cc0a187a6903b 0x106c3034af182ea 0xd5419d4b278c6a 0x18d44e3435586ae)) (q (w 0x178a1abc70f0bd6 0x3b347a849c78b6a 0x37525a6c1e7075a 0x190c50f4b558226) (w 0x20864108e868c87 0x1aca564c3b31591 0x210c41f87d110e2 0xc0c56946b3875a))))) (q (q (q (q (w 0x7c416e8ab49087 0x11342408cbe96ef 0x2f362bb8d6a8903 0x34ea44dc89b161d) (w 0x23925ecc4f10ace 0x20bc2474905920a 0x2532247c7810f16 0x159c4d14c2b959e)) (q (w 0x4345a74c2d89e2 0x35da5a7c30d023a 0x56c70b46cd8d9a 0x21a618688689873) (w 0x26460ab84f71321 0x34d261dc43108a9 0x8145444c3f8716 0x1df63be8be29883))) (q (q (w 0x1ec25f1c4371969 0x20c22b40ed81da 0x10d4043817e988b 0xac54840878a5a) (w 0x2b8a0bfc6f91c1e 0x19943b54ae38866 0x6c6ec4665850a 0x77c4b28141152a)) (q (w 0xa8c5ce476b8b32 0xf0e1e18d768547 0x2c3a5cec4651795 0xc446ae4bcb88d6) (w 0x33423f80a6988f 0xb9e13e82e7018e 0xe1c3078aa505e5 0x2a844d342f385f2)))) (q (q (q (w 0x183e4a389a688ff 0x226626d86391131 0xc0c1b689cd0645 0xe1c4d34947820a) (w 0x23664d288d8939b 0x1fb646b87ed001d 0xf0a010c0210ef9 0x11021e1c70f0866)) (q (w 0x2614656477d8dde 0x235e0fa8d610b2e 0x2ce24c2c5bb1815 0x56c5ca484f909e) (w 0xe6e1cd89a69543 0x30aa552c30d1c45 0x26944704b958092 0x2ccc5f548e193da))) (q (q (w 0x248a38cc719070e 0xbcc1fb4923972a 0x16e45ce4b33870e 0x16465f985909817) (w 0x3022625c2c504c1 0x1b7c55e4c098b3e 0xaf262cc5971a0a 0xadc34a82431b16)) (q (w 0x29c450c42b7877a 0x9ea15ec72b0b72 0xcf419d83550562 0x1c2c2dc8e0a84f7) (w 0x11ec23e86008563 0x29c6470894a877b 0x15924f9c57313e5 0x31966788eb51872)))))) (q (q (q (q (q (w 0x1f2a633c4310899 0x55c6c347cb990e 0x2fa419a4c79821a 0xe1e1c389dd0fea) (w 0x217a5f4c08b1e7d 0x159418a8def09ee 0x57461c8e2d16e2 0xc1e1838f1490bf)) (q (w 0x31ee0b0815f0ac9 0x31f631c84330cc5 0x12ce21685b30965 0x2c3a5c2cb85134d) (w 0x1c4c0af8b4914f6 0x23242d78d689693 0x3216277815308d6 0x118a10ec21d134d))) (q (q (w 0xba41f74c878052 0x1fc61b287f085d3 0x3cba652c0491255 0x2b5c2904b05960a) (w 0x1b1e64a86c68a43 0x3c66b58b5501e1 0x198a56bc3c9187d 0x7744504c3f896a)) (q (w 0x32d609f816a9143 0x32fe18881150665 0x329a081c58f0205 0x1152653c9a7024e) (w 0x18f622985c10c7a 0x544660c3ab1959 0x28161b58a0499a3 0x1592148c0050521)))) (q (q (q (w 0x329448d4cdb82b6 0xefc0ec8abc994b 0x13c45404abd8b3e 0x2e265c48bbc9503) (w 0x292a197c32f134d 0x260c35d4a4b83de 0xf7e1ef86628d77 0x13442628e470e59)) (q (w 0x23b600488ec8e5b 0x18f6029805d0c79 0x2506009800f1281 0x3b125dec68d1be1) (w 0x32946154ce3827e 0x1b7c73c833a994b 0x2a6a675c3ad0dce 0x23b2678c6a70b76))) (q (q (w 0x15446a448ed801e 0xeac607458f8b1e 0x27164e285d099e7 0x1f2a67dc5431281) (w 0x365a3e5c1e90aae 0x2552680c7bd12de 0x16144a04955827e 0xd9456945858ae2)) (q (w 0x15b42bf89409a0f 0x2db2688c5a91a17 0x4fc2cf83bf1306 0x345e6cf88749a2b) (w 0x23024a8c7d912a1 0x2a746f34c1f983e 0x15dc5aa4a9d875a 0xc0c1d68ad29a37))))) (q (q (q (q (w 0x115c279872c9a3f 0x349620b8bd91a76 0x30ee4a08e471875 0xb6c335822516b9) (w 0x144c377871a844b 0x37da5aec4170c92 0x160c6b54d278832 0x2e763858b9c9a57)) (q (w 0x1c9c2b68bc70a21 0xe161c289a69a67 0x54a69acfab1dfd 0x34ba69ec70509de) (w 0x283c46788e7132a 0x1f4455c48cf94c6 0x102c113883691cf 0x20de2b68b0a844f))) (q (q (w 0x1a1c68bcd1717fd 0x1a8634386a09a5f 0x2bea4d6c6df1359 0x2bee2cb814703d2) (w 0x16ec4b584a91535 0xc54512496b8e16 0x2f7e5ef89a6944b 0x3b6121824501d9)) (q (w 0x378269fc8cf11c5 0x25fc1f84d458c72 0x10b470243f187ea 0x25fe5a283de87eb) (w 0x17e63358b630bf1 0xb625b1c0ff07f9 0x22e44d342d98c72 0x49e09389a69173)))) (q (q (q (w 0x1d3a6a4c4d714b9 0x269a6abc6a31bae 0x172409941198232 0xc4618889a68267) (w 0x315a45bc97d116d 0x19344714d5d82b6 0x8ae11589a69ac3 0x269a163c31b058d)) (q (w 0xcc44d3432d865a 0x209e41389a68663 0x269a1c1c383134d 0xccc4d341218242) (w 0xcd619a89a68667 0x269a095c31b0255 0x4444d341238246 0x43608689a68223))) (q (q (w 0x269a08ac115134d 0x4a44d3411d823a 0x8c611889a68253 0x269a186c30d134d) (w 0xdf44d3430f861e 0xdfe1bf89a686fb 0x269a119c233134d 0xc6c11d499d933a)) (q (w 0x8fe18d823e8477 0x269a195c32b134d 0xe444d343938726 0x268e4d189a68723) (w 0x269a516ca2d134d 0x2b144d34ae195c2 0x2e365c689a6958b 0x269a5cbcb97134d))))))) (q (q (q (q (q (q (w 0x2ec44d34aa7954e 0x2e465c889a69763 0xe725c9cb93134d 0x2fac4d3439d8636) (w 0x308661089a697d7 0x269a61ecc3d134d 0x1fd44d3499b9336 0x198633089a68feb)) (q (w 0x269a644cc89134d 0x1b2c4d34a6994d2 0x35566aa89a68d97 0x269a50dca1b134d) (w 0xc6c7074d659ba6 0x32c665889a69acf 0x269a27cc4f9134d 0x27bc4d34d6d9c12))) (q (q (w 0x35e674f89a693df 0x269a6b9cd73134d 0x32bc4d34c8d991a 0x35fe18d8eb2995f) (w 0x269a097c31b025d 0x3cc44d344898912 0x361618d8ef69b03 0x269a5dbcbb7134d)) (q (w 0x400c4d34d8b9eaa 0x340e68189a69b1b 0x269a6c9ce4b134d 0x220c4d34d9d9e7e) (w 0x367e7d289a69107 0x269a4fbc9f7134d 0x32844d34a299452 0x284650889a69943)))) (q (q (q (w 0x269a468c8d1134d 0x5ec4d344998932 0xe6618d839882f7 0x269a6d0cf35134d) (w 0xc6c02248ad915a 0x145618d8514808b 0xe5a0a5c14b134d 0xc6c3af43978636)) (q (w 0xdde1bb89a68ebf 0x269a27dc31b09f5 0x25dc4d34ab39566 0x29ce53989a692ef) (w 0x13241dc31b1075 0xc6c4b8404d8636 0x127e18d849e92e3 0x269a557caaf134d))) (q (q (w 0x284c4d34a7594ea 0x110622089a69427 0x269a5fbc31b17ed 0xc6c59d4bbb9776) (w 0x8e611c89a69677 0x269a616cc2d134d 0xc6c0bf486990d2 0x368e73589a682ff)) (q (w 0x269a5a7cb4f134d 0x31944d34aa5954a 0x2cce59989a698cb 0x269a3bec77d134d) (w 0xbcc4d34cbf997e 0x311e62389a685e7 0x269a18dc31b0b9d 0x2fa44d345cf98f2))))) (q (q (q (q (w 0xe1e1c389a697d3 0x3a7238cc719134d 0x2bb24d3c40b14c2 0x7c00e85050dce) (w 0x249434c891c8a0b 0x29861818d7c923b 0x2c9a63cc9591a7d 0x1eac3d04b278bd6)) (q (w 0x17a4343840e8f43 0x36ae08b8f809afb 0x28226d6c1390ec5 0x28c2504c24305ae) (w 0x179c2c684b513fa 0x221a4fec6870bc6 0x20726d7c893134a 0x215c38586a713d6))) (q (q (w 0x27741cc8aa69b67 0x113c21085fd14fa 0x2f740018ebd1876 0x131422e84470b6a) (w 0x1c2c1e98b750952 0x1e4442b82cd000e 0x106c7cc86568733 0x1f404b844f0192)) (q (w 0xbc41e68a49041a 0xf4c1cc8c7b1eca 0x131407184a90a66 0xb346d98b751ca6) (w 0x2fc43c885b510ae 0x298c4a680ad000e 0x2b66b08aa280fb 0x131451f43cd8df2)))) (q (q (q (w 0xc3c1be833287a7 0xf4c5a28b9c86fb 0x28fe2da85e51a96 0x1d5a551cb930c0d) (w 0x1a9c320816504ba 0x1be437a852d1ae2 0x596219870f0a56 0x9764988db91299)) (q (w 0x4545cecc991b2d 0x4fc03280291c56 0x2c3c4a784a3089e 0x143412e898510d6) (w 0x150c49888c701ce 0x11ec435425d83d2 0x35ac4814bdd8a86 0x32662778c1a9207))) (q (q (w 0x18764c9896d0c39 0x113459d80290801 0x34946e884f30e5a 0x1cb65ec8d3b082e) (w 0x3942622c4191889 0x276c5a44d2589de 0x276a5a4c4ef0022 0x32141ff49db89de)) (q (w 0x3c842b287f31e3e 0x2d242778c6f0e26 0x1adc4a047f393b6 0x2d9449f43438686) (w 0x22f65a285af117a 0x13bc69e8439127d 0x10e445e83428873 0x4a1a1c4ef1ca2)))))) (w 0x14cc2968011178e 0x1bac6a889710256 0x21ccd2509de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1261025489527685125),(16,262470492258846274375257702421),(18,124521868339641412000743429),(19,139103321989303),(22,108312164221061),(28,120960574595205),(33,28412966787176825094217735),(34,9335092916379678318617),(35,572010483352567861),(36,16979255381),(38,1139537709519003701),(39,32039153918684608174850087),(45,13825794191),(53,124807321936022),(54,720660063086321799),(62,1148549861475549332),(64,950348592085876873),(67,67103315818233075869073553),(78,1139536613564719249),(80,1013422626637553797),(81,6896266878942124191754822730432516),(82,130302598054029),(85,76473118411317473239703705),(86,76171477301772017762664644),(87,47522051017484428944849675546773340177),(90,4422080338314117699579800034803847),(92,14429650968),(99,7047444454062500708488),(104,3468280650071422443539),(106,76473450466227646140825776),(108,6235476935654773530676),(109,74357276821027540949966995),(111,140204712927451),(113,123709488226464),(116,17614157431096058850378155918396276740),(118,17614360242809067532637432951517421589),(120,990909026547056753),(122,2150098845719558013830939430526982),(129,1540284404982276118),(132,886458763716739102561779728391),(134,84122639949876),(136,86321663205428),(138,117107988783156),(140,86321931657268),(142,84122639835188),(144,117108257234996),(145,86321663090740),(147,117108525670452),(148,117107988668468),(149,5756068780064155664437),(150,76776124611458376238514308),(151,954848893111279669),(152,1139534415212847257),(153,139652943757409),(157,215421515034120604487434420228),(165,9335043388884110295092),(167,124809201172684),(169,1108009217821393103),(178,1148544913472413903),(188,68916926115772027462951048),(189,1044961022799028276),(191,574473397090852727758504665141),(200,8080498149338322731155),(204,1013430876867518624),(206,130857387729111),(209,11806335077677747380245),(211,1148524020670759074),(214,614073270296196918405652258838),(215,8458012418422712550114701357514758),(220,26297162157928485549711380),(222,15089945617330784911409),(223,1071984270166843558),(225,123160269340877),(234,47189744013587044282383003896950980625),(246,106389641527148872808505361),(249,14093884491596093177907),(251,4169401060404111065105),(261,1013428127551463569),(266,762659319474267695125717221380),(267,17614339990118186069326309215617474566),(269,70126220901799928511389849),(270,9335137974922383794228),(271,8523129929066416734294),(274,34156213151735781605679149),(275,257522057164249040121491521541),(276,11437661439067005837365),(277,95119098552372),(280,92919806599220),(281,125905424130100),(283,123709823836367),(284,8449455543861774262324),(285,774711505958502453),(286,76473450488747290592059524),(287,1026915284114505781),(291,32038674285319895036256262),(292,1139540463332327612),(299,8560329707621518287023),(300,77078356138414129341022365),(302,41210591393907884544121750026686013465),(303,628950012817080541043446350017),(304,1035927981531652230),(316,18611342099260499994968268333807779889),(317,6287809439765410196378455652925462),(320,1148541614467727558),(321,10940022939),(322,102266259734690),(323,86441664509200697686990870),(324,96725429056282854917668884),(327,1000352270494138392211066683424),(328,100065759912069),(329,111225344864159680141066285),(330,9372031484513433788581),(336,10330469431197724491796),(337,130302598029444),(344,140202431144086),(346,13577312602188096593959),(347,8620910540316525224013882622099503),(348,886461786031288140784654999584),(349,139102449369175),(350,631415919036265032420110344324),(351,1035927981732978822),(355,837769598262722613),(362,3579082729298288107545),(364,1148550411634614448),(371,3914977999496187675971710406951044),(372,1085473625820594351),(376,8560302678328783331490),(377,9335137974921981083700),(378,9335137996364538290321),(382,76775866352537745550262422),(383,8194407950801318875095517702299680),(387,15385134050510213914643),(389,105565935550637),(390,12282388532),(391,12550823988),(392,12013690932),(395,9335160511064274591891),(396,1144045712428351662),(397,70126147105793340647440437),(400,1866130252360779871084523250941964),(405,103914923008052),(406,103366039732276),(407,103366039601204),(408,97867541938228),(409,846774597487591476),(410,103365100077108),(412,11437445232199360462895),(415,1265545583842869270),(417,1013430876867567718),(419,14093884491596093440065),(420,104465886920854),(424,29319845686869884097708052),(425,28412966809682178847457300),(426,1396149423549374486),(427,127008962699430),(436,1000348642941646050462498267156),(441,11363649248705133256724),(442,32038784983802034472189980),(443,1139536611148628020),(444,869298643609600157),(446,842263300809064500),(447,139100906020916),(449,106115557072948),(450,106115556941876),(451,77078356133923174768345140),(452,64985740238497216365363254),(455,67132261031769992436841700808414363654),(456,139100905906228),(457,139100905775156),(459,7084410015748688412725),(460,5172640919135090053105432797823128),(461,9408969986661927780404),(462,1135011021691519029),(463,136349642924065),(465,1000352269977598010409483690016),(467,14905541226988472623148),(475,1720444884026351671),(476,210015244501051),(478,9335020890129641816214),(481,1071984270166966487),(483,869299743725289634),(486,76171477301772016756031684),(489,131956496613585),(495,1044958823239434373),(498,9408978994412750389408),(504,9335137974922853499040),(505,1261055728781828116),(506,968387732492722311),(509,1139547059999383758),(510,56497869158019043824780075127055523860),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(518,1459212463857246217),(519,886463599641382996314285588558),(526,1031448024021835924),(527,71335183677961896652873934),(528,1026937276964839556),(532,3837386685925652897799),(533,67128589915629615827394634609185783828),(540,336236367558508343276317753060235941036085),(541,999917328669024391),(542,609136323133350497794323972231),(543,8560329705974398378119),(544,9076662876008936013876),(545,1062975419496824969),(547,139103322202327),(548,13208422760010325221414),(549,1148557009375387855),(557,15053020595190753755202),(559,923326993851793540),(560,1144037465621446861),(561,932334193106534532),(563,77078319244940828349309135),(564,986377388634980484),(565,119860593524899),(570,2576145825245948775514051426123793),(575,9408924951215812640820),(576,8560316192426536075462),(580,959367337286344756),(581,1148557009844699232),(583,10367642179909597126688),(587,314465182133603519358027694100),(588,139098758209588),(590,886471457437845056170932953120),(591,626465669888815046177879900213),(601,8781663607213365256334),(609,277330608654923736974124138512),(614,1139531665762689197),(626,279807698175895012607363776544),(636,1031424931324395572),(637,626466879183592091619087810613),(639,1116971880009179217),(641,968374535534575763),(642,841892317138354110433968857093),(650,41543364900656515875497789603230171189),(653,63477573991950504935607605853692813374),(655,1148557007093506231),(656,29319919527919614054105110),(662,122060220711062),(665,123709488226454),(671,29319919473846178935914516),(672,140200686117036),(674,14093884491595690663998),(675,9224480046622016987283),(681,436896997979660308),(687,1567305453124878364),(688,13023815693936053395461),(689,262471399174598936929398964252),(690,131951194325124),(701,1044956623343747208),(706,1139542661952815261),(711,3579078225696647258134),(712,21103644608692608973194863281422131204),(714,34155954870289456265691158),(720,1540300897656692758),(721,1148550411634614491),(724,9408979015305954599074),(734,1139534415615606868),(736,1071984270166769830),(738,1585388571379556377),(742,436899747228958745),(743,968366838886064180),(750,1139542661415542932),(758,15436906723),(761,9408979015304142626978),(762,911158025127196121707256872997),(763,107598567378292548068548676),(764,911231467481445198121057140781),(765,7221231096757792477544315527307269),(767,138003139313814),(768,9335115471769801638038),(772,38387195225417763256680495),(775,869298643609600052),(778,1013427027301343385),(780,1062975420436390052),(781,8560320698775479427205),(782,1860069667755450433),(783,136354543050768),(786,1044961022799651021),(787,3210026235790281318425),(789,1148544911525994671),(798,8560329701575210754183),(799,1139543211977121952),(801,136905372770519),(807,1044958821762605192),(808,105016045478050),(812,279807395833728110513388732462),(813,262463237744553761983627837444),(814,140204712886445),(815,76171182140357687318487176),(816,1139542110049198132),(817,127557309087877),(818,631419243840500862888850063522),(822,314473646385412920766806753312),(830,896314743211597958),(831,1080994217999302828),(832,623994323909329235073576706212),(833,76171219038349435975631020),(837,108203030288100962167349295),(844,2040039),(846,1396151622304178201),(847,135252212474006),(848,38387564200849227957854240),(852,1000352269977598010409617891360),(853,1148541613930717359),(854,9372026984762030350542),(855,1144046262788341934),(856,1080995317645164718),(857,13245334262553636167702),(858,860288146155643045),(860,8560226112736332939399),(861,21103786620222760761853058180589027350),(864,111225344864161882050142253),(867,435582533445409076593525453312685498605600),(868,9408924967160140628130),(869,77078356160951919358263348),(870,72846340961487382174638257),(881,1139531666299584700),(882,8117414155484079988869),(884,1878068121400131634),(897,1117019712993394712),(906,1139516820409344160),(908,1139547611030102068),(918,4706086072595375122592780919177269),(919,9408884439714182652111),(928,8523364153084907806882),(932,124826276857169123925016614),(936,9408979023552426246306),(937,122607224619151),(938,1139543212245557396),(940,1751936540138848260),(941,7121298999746992775313),(942,1787965337157812228),(943,71637415128334463239766069),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,11363649242107862032389),(948,1769972931565568044),(949,6937277362911205783909408464011289),(950,12655038443398636167190),(951,3514653),(952,3547445),(953,18135916674785816262918164),(954,2435051291319650533380),(955,435580207154399965940830382033066233430045),(956,9998612718994336612418),(957,3481873),(958,7785390790849267400756),(959,12987079838376621506589),(962,3449113),(964,3514649),(965,3547417),(967,3350811),(968,1148557008301646014),(969,262470492037476332793191841836),(970,3547421),(971,3383583),(972,10331293679543891730452),(973,3514655),(974,3547423),(976,2150183033198643116707902099070980),(977,9408979020804250935458),(978,38387564029689350561570836),(979,15089819494548301324294),(980,262472305979671133941301526556),(981,14942340130748496445506),(982,1783483730447679532),(983,3219805),(984,1819512527466643500),(985,3925084980185476507737997389529068100477354016),(986,3252549),(989,11252991316006586122306),(991,3416373),(992,2793793),(994,51177427936563469212387987540404125700),(995,117111746961556),(997,58492928527080002236423593118786592788),(1000,3547447),(1001,117111747141780),(1002,122060220711091),(1008,3547457),(1009,487302628465918862921509093492559708536876),(1010,139102919499972),(1011,9408861899173171347606),(1012,3318087),(1014,9076811512392852275335),(1015,74357129229031411410845828),(1016,11363577191111498047513),(1017,1013430876867567799),(1018,1148557007965921332),(1019,14610298737421724516418),(1020,1143994578694602878),(1021,9335160511064878801074),(1022,1139528367697477686),(1023,127008492937426),(1026,1139538264443289805),(1027,628947897750361596845895303334),(1028,14905446628856040898589),(1029,3514709),(1031,15237582613719651172374),(1033,3449175),(1034,111225344864159682825822285),(1035,3514711),(1037,1085473624411127961),(1038,77078356160943125077614754),(1039,1139543212245418148),(1040,38387896201692564689485856),(1043,1107989974219931700),(1045,3514721),(1046,262471399174598938578800623644),(1049,1661881595122647120),(1050,1031445275242373267),(1051,1139542662422683861),(1052,3383655),(1053,616566985794377865345715175477),(1054,3449191),(1055,3481959),(1057,19647332235249081842401300),(1058,1139548711078764750),(1061,4685909893919564873760),(1062,1008886589873487968),(1063,945894393560867997995703713862),(1065,279807698323500494243930701892),(1066,3481969),(1067,1148557009174143191),(1068,8301994206003068993669),(1070,139099160182836),(1071,1080982120351137945),(1072,1148557009375502524),(1073,1085494518890045575),(1074,9335065928322052685958),(1075,1085493419378909320),(1076,968374536339898420),(1077,136354073264332),(1084,7268841412844082880644),(1085,1116993323170717828),(1087,7121289989798959087778),(1089,5608481308422950846488),(1090,1335320),(1092,232759023736076107084845989908),(1094,1139543211977121997),(1099,232759023736076107085114449942),(1100,9408924972110761697442),(1101,557140121105158535093331165341),(1102,9335137989766461898914),(1103,864776896871931929),(1104,38386863053417298377515028),(1105,954848886466486293),(1106,116011228913830),(1108,14647097636781151133702),(1109,123709353992352),(1110,9335165016312028405812),(1111,139101174259764),(1112,1860039978256965687),(1113,11806425149670160539665),(1114,1724912745834782742),(1115,9408852905719422787737),(1116,1013428127953821748),(1117,76775091571273901044007118),(1119,3468379734762796032020),(1120,9335178533160573698252),(1121,139650796011693),(1122,1148557009173881015),(1124,1013431426489106595),(1125,77078356160951919358484642),(1126,9335178533160573698257),(1127,2039976),(1128,9335083931169112621080),(1129,67),(1130,9335133490567028842644),(1131,2576106206327918440218564071989270),(1132,16711860310),(1134,876598),(1135,1022608294668062850242652594198),(1136,2039920),(1139,1950092727203307558),(1140,8560316187477793742984),(1141,10330613577174004998166),(1142,981900731069595794),(1143,9408663734191759048854),(1147,12986944727638283509792),(1153,9150575969586484781190),(1154,1135039612349628552),(1155,139654620438583),(1156,77078356160941473930887350),(1157,279807698323500492044639010848),(1158,139650191073343),(1159,1139543212245672124),(1161,136349240836228),(1162,188022595969049),(1163,1400689311288639550),(1166,14227914836),(1167,1139548158973976733),(1168,1139535514053419196),(1169,131955623329879),(1174,117112082473093),(1184,131956026753228),(1186,4685968444013389955127),(1187,210469454010727376716709494813),(1188,1144034165945630846),(1192,1873533183141011485),(1193,12618036870511105556559),(1194,3578961114515558866969),(1195,14093884491596093382721),(1196,1085491218207809689),(1197,1720444882952806462),(1198,1013430876330533017),(1199,3416421),(1200,123709958095055),(1201,28412966809682178847457288),(1202,1540284404713701401),(1203,1022438075987951764),(1204,11363577188362450542617),(1205,1148557007630516431),(1206,3383639),(1207,3383607),(1208,5756068781163868618805),(1209,18740379584583234373206036),(1210,25691961310803128658108438),(1211,9335137989765186732084),(1212,84628386433217747979804692),(1213,14093884496544566927422),(1214,140202162659535),(1215,8560329705424642687109),(1216,70126220901775185808523398),(1217,13023973324872827199510),(1218,1148554259388358860),(1219,138003474981012),(1220,12987016787980898795549),(1221,1396149973036736534),(1222,1860034479021023285),(1223,140204713017564),(1224,1148541614467260563),(1225,3383679),(1226,8523538487),(1227,84627943612266493228793864),(1228,117112082432133),(1229,117112082309172),(1230,138003004563508),(1231,108203030288100962368938063),(1232,140204712886460),(1233,990909030103982132),(1234,2039977),(1235,102770058316503180099354629),(1236,1044949475913834641),(1237,1824030971037630470),(1238,38387453493361539474415648),(1239,11806208974138261053457),(1240,1022593785491953435013056020567),(1241,8276094662233603991441753449431069),(1242,67401193472189584621666336),(1243,7932847631706153353351),(1244,14093884491596093415511),(1245,2548021),(1246,3416405),(1247,1720444884026638383),(1248,1062975421309026473),(1249,544757999337699798199070425220),(1250,38387453493361539474243616),(1251,1148541614803312800),(1252,1031441426616230041),(1253,1044962121035686024),(1254,139101174472756),(1255,14130642861308592652320),(1256,968378385771675798),(1257,1040449725516931225),(1258,1866192158128120523177374324523020),(1259,115465033918161135642271766),(1260,127557309071495),(1262,140204713017532),(1263,122060220317831),(1264,14093884496543291547703),(1265,8215138491070938470153360337158150),(1266,38386973832963681350451225),(1267,38387453479834795660148768),(1268,38387896273750158727315488),(1269,1139547060267884750),(1270,2040049),(1271,135802303709236),(1272,869296994543542434),(1273,123709353992340),(1274,84628017354219986402648089),(1275,1139531664957014068),(1276,132506252443808),(1277,11363577185613537116185),(1278,4564086902800630179255114869301310),(1279,15089733919008555704326),(1280,117108257243269),(1281,1116976830227316788),(1282,172882219992887137873398128228162129575989),(1283,139104060145843),(1284,314470925933212746498435309600),(1285,2040023),(1286,968374537145360519),(1287,2039991),(1288,103364630306868),(1289,117110606028852),(1290,16712122537),(1291,132506520756400),(1292,968383332164452484),(1293,1139548159443738676),(1294,7748722306208515335563014614532116),(1295,16712007895),(1296,120960709206164),(1297,1148522370866495638),(1298,1148524020133707923),(1299,8449568166842102784136),(1300,9408978994411810750516),(1301,1107989974219931795),(1302,1139548159443443764),(1303,9335043396581027332258),(1304,14093884491596093440062),(1305,1139527817807241364),(1306,2292174748148151892795913272614918),(1307,127557107761288),(1308,1031448573777354885),(1309,1139543211641512124),(1310,1139543210634739869),(1311,140202833797280),(1312,2793781),(1313,117111746961555),(1314,2080894),(1315,74356059173766546995822742),(1316,1148522920622260386),(1317,29319587432472646057697300),(1318,17114800360),(1319,8892375584755768656008),(1320,9335137994714264338594),(1321,139102986403949),(1322,1031448024155627655),(1323,1720444883154198590),(1324,116010759012502),(1325,1139543211641413805),(1326,1139534415682732237),(1327,140198672515126),(1328,11363577188362450542621),(1329,2089209),(1330,1148557008301629628),(1331,7933032305682778603656),(1332,1139548159778988084),(1333,1139514621251829917),(1334,995412629462950021),(1335,111225344855152483302383633),(1336,1966192),(1337,626470203840308021488094879796),(1338,117111142899764),(1339,1441187619047645213),(1340,132505782591621),(1341,1108009218089869462),(1342,77078356084376432981581986),(1343,1085473624411127944),(1344,120410818715796),(1345,12618036868861837647879),(1346,1445688469291941908),(1347,720660063086346385),(1348,87971199107217),(1349,15237582613718174720022),(1350,38385793119740276106379296),(1351,720662262310830213),(1352,1044961022799683748),(1353,13023838211936069525533),(1354,1540282755445891091),(1355,631425893818038048723517841570),(1356,1441221706257014832),(1357,1148557009711120606),(1358,2576145825245948874594892160344089),(1359,77078245444448234050519202),(1360,1040449725516685447),(1361,8560320682279046381620),(1362,959367336950964276),(1363,1139514621251829812),(1364,32040223973969267557703684),(1365,959381083127947397),(1366,1013431976714281105),(1367,120960574447668),(1368,1139538264443338957),(1369,1139543211641364532),(1370,11806488200064608370720),(1371,314473646274736963220564008998),(1372,1396149973036736550),(1373,33853833920188962826453008),(1374,4686022487209253724189),(1375,1950106470964240409),(1376,572010483352510493),(1377,968374535937269895),(1378,1139511321575858228),(1379,11437553318590417379366),(1380,4685968438514355142688),(1381,4219246330294658315468693994274948),(1382,1387199398496583700),(1383,2064633),(1384,1148557007965921437),(1385,19647332235247982129446932),(1386,77078356133924276226678990),(1387,1148557006153900205),(1388,27808430166941764950343700),(1389,1139528917520195732),(1390,16711950549),(1391,106115489980583),(1392,103366375276596),(1393,77077581330132535361192086),(1394,1950128462002356249),(1395,1148557009710866622),(1396,1135030266232430748),(1397,76472786306872102081896584),(1398,11363577184513824161817),(1399,4685909890619016650777),(1400,1012719580079057849254460727304),(1401,1265547233580154912),(1402,102770058275970783923052564),(1403,38386863053417298511839264),(1404,10330559516384881221654),(1405,314470019017608721424500105241),(1406,76171440408285519812329668),(1407,8855446084306689687696),(1408,314470321470415540720478142508),(1409,19647258394216945212899336),(1410,240180014953544966570481205268),(1411,19647332181193240051105812),(1412,1396151622304055321),(1413,1139542662422692059),(1414,1148557009711120574),(1415,981902929958592674),(1416,2576106208444534829790038247866390),(1417,10330415389651463372805),(1418,1585320400987488321),(1419,1873533183275270176),(1420,18135842874288826065534996),(1421,29319919505397767626555414),(1422,1031445275242373253),(1423,9224480046622218576019),(1424,77078356138405333248000157),(1425,1396151622304178214),(1426,96718235024267886302036000),(1427,127008962281605),(1428,8892393620597372477615),(1429,1585320401323089985),(1430,19647258394216945212899348),(1431,1720444884831887425),(1432,1085498367650930864),(1433,9335137974920974434356),(1434,7822122132367738052740),(1435,11843381704155617222678),(1436,14093884496544566927454),(1437,702645114753835061),(1438,3137895),(1439,139650863194285),(1440,13134590746619634556996),(1441,5172633493308612027640250415694012),(1442,127008694296791),(1443,1108003719121903763),(1445,1117010917370028164),(1446,314473646274561299195126587417),(1447,74356280534688833165500468),(1448,1085491220154384591),(1449,1108007568553976006),(1450,120960574529683),(1451,77078356133923176916361426),(1452,1085491219684516000),(1453,91819959591047),(1454,136904567333012),(1455,9408978994411341062297),(1456,999917328870596761),(1457,56497869158019043824780075128464867353),(1459,139103322087584),(1460,87971467567237),(1461,124826276857169123924820030),(1462,1585336894332993561),(1463,8191336271656999207062),(1464,87971199107205),(1465,4685968444562810036279),(1466,77078356133924276428005582),(1467,96718751551107551914565649),(1468,9335137974922383736992),(1469,959381083127873669),(1470,139653010940109),(1471,77077913330993465621053602),(1472,1139540462795194525),(1473,1148524020133937318),(1474,103363288014900),(1475,1139548160853319868),(1476,9076843046387410665607),(1477,21103786620225480697445307646606786604),(1478,959382182505422900),(1479,8560320698771720708229),(1480,124807187562548),(1481,124805576818740),(1482,712789),(1483,968391031027605556),(1484,9408965512751396298927),(1485,1085498367449768112),(1486,314453394664005291722189996040),(1487,13577871053491706396720),(1488,1013430327111630998),(1489,1148541614467629206),(1490,1139516821281816738),(1491,1040432131183157383),(1492,1031445275242807444),(1493,1144019871287713966),(1494,118209782268051),(1495,8449568166842706763911),(1496,1107986125392363572),(1497,1445725306757038142),(1498,1080995317645164711),(1499,76473819180403598176731188),(1500,13208364209916567396390),(1501,1080950232232017972),(1502,314470925711982435748956061728),(1503,117659959222405),(1504,314470925933311831188466696224),(1505,7748766888976957276835357435682910),(1506,1585336894333091865),(1508,58337681351883070110957725),(1509,981902930092851399),(1510,123709353599109),(1511,1085494518889906311),(1512,38387564200851427920691238),(1513,38387564200851427920756801),(1514,7933050311282242281606),(1515,16644120592),(1516,125909182669013),(1517,1130533264211607716),(1518,1117015317967151310),(1519,103366039478324),(1520,1787965337627713540),(1521,1044962121102794887),(1522,27808430103891370167156756),(1523,123709353599121),(1524,8449478073406662582324),(1525,9335165022361691324468),(1526,15384967400829514850324),(1527,1148557009710989502),(1528,139104865665236),(1529,14647012062339038109700),(1530,123314603042287727034376258),(1531,8080633278767754698805),(1532,7859245309593845407878),(1533,1585320401255964704),(1534,1396149973036507155),(1535,1720444884026662967),(1536,12987079838376621940768),(1537,1148557008100319422),(1538,1261054627055607827),(1539,1080994217999442092),(1540,38386973855492675073212436),(1541,9408947495057036632279),(1542,9408979024651467980990),(1543,27808430076882417256439828),(1544,1013431426489106600),(1545,936862535100989575),(1546,8523125425466923597956),(1547,140204712763580),(1548,9408979024651467866300),(1549,140202162667727),(1550,9408979024651333779644),(1551,76473782543651419736154322),(1552,9408979024651468054580),(1553,1085495067840979080),(1554,13208440776058035019846),(1555,886440029462144621684131168357),(1556,14094708658021262041135),(1557,252),(1558,1013430326977044532),(1559,7637744768020833730696),(1560,12987016787981436035104),(1561,1396149973036711961),(1562,14130629332913497522198),(1563,1108007568553975958),(1564,118208238657671),(1565,72544109479557728331432071),(1566,1139516820878950452),(1567,127556637466705),(1568,106113140965521),(1569,214020291254243630300654520572190951057104303491694596),(1570,1044952225498341509),(1571,103364361871412),(1572,111225344864159682556985361),(1573,1035932929870848134),(1574,47525620721578902731620967879788380178),(1575,210469454010749894714980565017),(1576,1148550411634622679),(1577,115465402853049207104331808),(1578,108312969494662),(1579,127008023158934),(1580,38386973855493774584840214),(1581,118207567093831),(1582,175926222905361),(1583,1720444884026376251),(1584,9408979023553701355727),(1585,1148557009375166637),(1586,1080982118807576628),(1587,1044949476652384391),(1588,77078356160951372085706926),(1589,869298094457880751),(1590,9150584977888808198276),(1591,118211594346631),(1592,9408956502805040504967),(1593,19647332235236435579551764),(1594,1139547059999326365),(1595,76473265944715673285705885),(1596,132506252222617),(1597,1080982120351064196),(1598,1085494518219407493),(1599,1044962121573073032),(1600,1085494518219407496),(1601,136355616866513),(1603,7637681711578803675270),(1604,7859114711802325475380),(1605,74357129229057802105979026),(1606,139102516387892),(1607,77078097870501145153880262),(1608,2941239),(1609,1616826354777866278),(1610,122408425186410819356295234),(1611,38386973864499874327928857),(1612,140202162692303),(1613,29319587351400703724855321),(1614,12986944723789791100945),(1615,4685909891720206098454),(1616,9408979020801700601908),(1617,29319919473846178935898120),(1618,123159665344608),(1619,959372834509135924),(1620,1261037034668236822),(1621,1265545583842992150),(1622,19647332235249081641074710),(1623,7859209280796557885492),(1624,118211795263540),(1625,127008492937366),(1626,10330424396850718212104),(1627,8560316187477793636484),(1628,1945608371512672288),(1629,373896278838049340145084588064),(1630,1044957722989609096),(1631,959370085729984564),(1632,2398346975799809409046),(1633,29319919527918515347783700),(1634,1080995317645164735),(1635,572017632325673008),(1636,112713230590085),(1637,122060220588167),(1638,8523395679379461947524),(1639,1148557009375371469),(1640,3210026235790281293856),(1641,3468280650073100206105),(1642,1148554259522642124),(1643,1396151622304153625),(1644,10551960984264655446030),(1645,8855405513423243591812),(1646,3456759802610970293228846808983953707041439748),(1647,122060220457095),(1648,1585320400517718048),(1649,1261043633482833928),(1650,140202431144134),(1651,9408947495606859612358),(1652,12544240884268098854917),(1653,4685968436315331944470),(1654,8265145769249046364316),(1655,1035950524204638342),(1656,9408979023553030185167),(1657,27808430090393216138551316),(1658,9335178524913900683425),(1659,1139548160853319900),(1660,1139534415078654100),(1661,1080986520948162764),(1662,15680241429891131244592),(1663,968374535937269908),(1664,1391682107537268761),(1665,9408979010356273111092),(1666,29319919527919614859411478),(1667,19647332230744382502076436),(1668,13135149190774271000644),(1669,1139542661952872654),(1670,574473094822490829554969542788),(1671,11363577191111229612061),(1672,631425893449112169500175245474),(1673,968382783818088601),(1674,572010484359159833),(1675,4685968444011242233881),(1676,16712122597),(1677,123709353599123),(1678,14093884491596093464641),(1679,38385793119740276307656724),(1680,7637744759774295195784),(1681,87971199090823),(1682,123709488275661),(1683,70126184003809825900249221),(1684,8892375593003582357679),(1685,139102516387973),(1686,1108003720128938134),(1687,38387564200849226280116249),(1688,1148557007496159389),(1689,626464763342024317485643481222),(1690,42374213577181127046981053151580307589),(1691,272378244514564324466885181462),(1692,125908847091925),(1693,125908847075538),(1694,1121520016703529167),(1695,168),(1696,1139540463198052540),(1697,1085497267669303465),(1698,1085498367583903910),(1699,13134590746619634556964),(1700,1139543211977195725),(1702,136349643104279),(1703,1387141674270367764),(1704,120960574963845),(1705,3579051193653321211926),(1706,887312490618208308),(1707,77078245480487479987011759),(1708,10330613566177009647636),(1709,1441187618577842208),(1710,1040449725718012039),(1711,12544222866020157857817),(1712,16644907237),(1713,1585336895406874641),(1714,968358592548855860),(1715,70126147096801535897665589),(1716,132506252460252),(1717,120960574529669),(1718,990910129816936500),(1719,999917327058518166),(1720,1148545463832297679),(1721,959372834844647476),(1722,1148555360108077278),(1723,1071984270166999255),(1724,139102919041076),(1725,1031438677165801605),(1726,7261909813400476285068477719035982),(1727,954848892909838389),(1728,135802303840308),(1729,1139540463197888669),(1730,864795044049289269),(1731,92919001432212),(1732,125908377288852),(1733,1139511321576022068),(1734,9372053975568166846516),(1735,62871263855893024783581320),(1736,1108003719927685270),(1737,74356059200793092361044020),(1738,38386973864503722820165657),(1739,1396185707164639257),(1740,11843246591219194896409),(1741,117112082899092),(1742,8449478073406662443060),(1743,1031427681043161140),(1744,959370086669557812),(1745,116009483796532),(1746,1080994217999245484),(1747,11806425167262682431505),(1748,1441205211435032624),(1749,59243416400322270162124933),(1750,122406174453910658544091140),(1751,1245208),(1752,9335137996365948010660),(1755,77078245480486929828659406),(1756,139102651064525),(1757,12987016787982039588881),(1758,1139527817807241369),(1759,1139528917520195737),(1760,1085495067438252168),(1761,139102986592444),(1762,138003609215111),(1763,28412044404934395033763862),(1765,125908376780947),(1766,1441221704109490201),(1767,1441187618913443865),(1772,262474421489161483201370275844),(1773,140201759989950),(1775,139102516814029),(1777,11437553318590417354774),(1778,11437553318590417379350),(1781,382841706145816601),(1782,15680241429891399680048),(1783,127008022667411),(1784,38387453493361538668937248),(1785,16712122609),(1786,62871706577752443885592712),(1787,8560325195776425787526),(1788,1148550411701575856),(1789,1085497268139319472),(1790,1085493418707820751),(1791,1044962121103302792),(1792,11806353092076257116189),(1793,1004416529646256264),(1797,1108007568822427798),(1800,1085495068646211720),(1802,125908376821907),(1803,87971199107207),(1805,16712122473),(1806,1139534415078768836),(1810,968374535467376775),(1812,16711983287),(1813,136349240860804),(1815,8744801651410431770822),(1817,1044962118283944007),(1820,1040435979809603750),(1821,125359158239381),(1824,1148550411634393254),(1825,2576128490155799620174094440783916),(1826,1008928926910300366),(1827,123709689569415),(1831,999917328065290393),(1832,123709354033357),(1833,131957436235919),(1841,9408852905718818726041),(1846,139104932864213),(1847,125908511531156),(1851,4686022490505305563183),(1854,131957302001805),(1856,9335137989765186732189),(1858,123709823770784),(1860,626473226597592421681140826272),(1863,1139543211641372845),(1864,9335137996365679403184),(1865,1139534415213011092),(1866,1139543210634780829),(1867,13245334269153927553118),(1868,123314344747336099095494722),(1870,11363649242107861958661),(1872,9224480048822248685746),(1876,1144046262788169905),(1879,1085491219550183581),(1884,85771571437601),(1885,2064553),(1886,122060220211335),(1887,1720444884026613847),(1888,14094852773213029195801),(1891,1585320401457225760),(1893,1116979029519540358),(1895,8276094660117651752209828521984032),(1896,12876304794493026664514),(1900,8892402627796626940069),(1904,122060220588179),(1908,139104060407987),(1911,999917325045055623),(1912,968389931113570457),(1916,7822243731756700311687),(1918,120960574496901),(1922,9076766458802244731033),(1923,87971199082632),(1925,16711983319),(1926,2040037),(1927,959354691828908165),(1932,968391028141875336),(1933,968374535937269896),(1937,1139534415213011077),(1938,1441221704109391897),(1942,15089914069593136472110),(1943,11806353092076257017881),(1945,1860022383923339302),(1947,38387453493357689371549721),(1952,15089828501747556081668),(1957,435579043897361968613270922097335309008913),(1966,9076667379610442629270),(1970,1148557008100139191),(1974,1040445876421034153),(1981,9408978994411810865312),(1985,14905446628856040955950),(1989,1112516666678870180),(1990,13134550211474074664996),(2012,3579060210200840937497),(2013,1085498367180931241),(2014,1932095923027591238),(2016,554659404806723919120503537800),(2017,9334921800490532847778),(2021,6494042136800291659911),(2025,14093884496544566591535),(2029,2576170584953502760916402861260828),(2036,1116978479696093205),(2040,136354475008087),(2042,12987016787981905371153),(2044,631422266376500917382956843142),(2048,1085497268139303088),(2057,1116992771669549141),(2058,4169401061503622692881),(2060,314470018906806646047871598609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c245ec12d1299 0x1fb40b18a7b1796 0x16bc2a547ed82a6 0xffc299828308d6) (w 0xa0e3f686eb02c6 0x10d42998ba1001d 0x369439d894c93b7 0x64e0c9827f06ba)) (q (w 0xb0c05a88bd0419 0x66425986af04fa 0x64c2a5894107a6 0x14a402980591ad2) (w 0x3544287828313b6 0x1fb437587050e16 0x18343f98d3909de 0x382a0c9cd250686))) (q (q (w 0x14cc00985af0872 0x34940058aaf01ae 0x56c4ed41938326 0x43c442850f07fe) (w 0x349427781691dfa 0x1f5c5bb89008333 0x365c4a6896f025a 0x23e44a5894f1102)) (q (w 0x14a455681131ad6 0x1c2c69289db1126 0x6640c988b90e0a 0x276c2948d690fe6) (w 0x35ac38289131a4a 0x1fb40cc81930226 0x13bc0cc81930226 0x13bc2888d250fe6)))) (q (q (q (w 0x34f42ba894c8327 0x64c2b985670026 0x9fe17c8d428333 0x321a141cd3d1299) (w 0xd0e286844f1d7a 0x159c2ba82831281 0x2412141c1930ae6 0x64c2ba816300a6)) (q (w 0x10b429982830332 0x58e27781530e26 0x13bc1a1899908c5 0x5a421d8885085a) (w 0x6640c985b302c6 0x30420b1c28309b6 0x10041ff844d0ca6 0x58c00788c90012))) (q (q (w 0x15cc0cc828309b6 0x2c3a0b1c1930ace 0xaea0c9c5690af2 0x2734197419992b2) (w 0x24a44ca88f08507 0x1c5c4568bea8577 0xd0e49289cd0caa 0xd0c650821d0575)) (q (w 0x1c64492421d9232 0xd0e21a8cb68577 0x1c2c39585b90e99 0x10e64e68a5086bb) (w 0x157a21dc4430a55 0x1ab40ce41a5834a 0x167c1df8bd08887 0x1efc4de8af48967))))) (q (q (q (q (w 0xcf40e08ab88a97 0x27ac2f341c18606 0x1914301433d96b2 0xdd22afc4130ce2) (w 0x1f441ee8de506aa 0x32b2338c3ad0fc2 0x2d32357c30306da 0x1c5e1d68cad0dc2)) (q (w 0x144c01a829f0475 0x1bb43778f8b0c06 0x1934119860a8c07 0x191453c84568e33) (w 0x1d365df8b708e57 0x11223f6c8d91261 0x1f3455b87f3907e 0x22e61d68ac70d0e))) (q (q (w 0x61a3f9c7f30f99 0x46c6c448bd8232 0x192632488e29193 0x272420b88d988ae) (w 0x24160038e150102 0x224acc47b0b11 0x128447649998942 0x19344e0845308fa)) (q (w 0x20427886f9082e 0x27064828e15000e 0x114c6b38ab11331 0x105c47286490df2) (w 0x13c400389050102 0x238a472c9c11c2a 0x2704472812116ba 0x391c609894091cb)))) (q (q (q (w 0x34ec20b8bd90ae6 0x24b470a856500ea 0x1324609457391ca 0x342c2a18958920b) (w 0x10d41fa852d089e 0x9ca2a1c07502b6 0x1842708185018a 0x114c574847b00be)) (q (w 0x1d432680ab1392 0x38542b285730a86 0x23944648d3b125a 0x34644a640ab882e) (w 0x11142508d0b15fa 0x239469d847b082e 0x11143248452888b 0x24b470a856500ea))) (q (q (w 0x2364055841711ca 0x38542b280750156 0x2ae472892d082e 0x115c22680750801) (w 0x114c045883a888b 0x1c2008913080a 0x24b420b8b8d1c2a 0x1286055864511ca)) (q (w 0x2e344d286030e35 0x105c055864511ca 0x1284007856d129a 0x11142638d3b08f6) (w 0x3854472892d0c8a 0x2ae0558007082e 0x16240a7866f083d 0xa475d808c829f)))))) (q (q (q (q (q (w 0x53c278856d1b12 0x11ec26d84df098e 0x2ac20b8453089a 0x1f940a7441f8c8a) (w 0x37f432284171b72 0xa40bf8d88888b 0x8ea0bfc4170106 0x287c4a6423b84ca)) (q (w 0x9960b184450c8a 0x37dc76c823b0da9 0x11464180350952 0x1f943aa866f07f6) (w 0x107c3228417129a 0x99449880ab1126 0x8ec40f894c8477 0x180c6f9423b882e))) (q (q (w 0x8ec3228417134a 0x157c43385888477 0x1d5418d86f900ee 0xc59d8bf71b12) (w 0x191405584170476 0x13cc30d812a8477 0x8ec28785170df2 0x8ee32280ab082e)) (q (w 0x157c03b8dc1001d 0x1be42788d670806 0x1c2878b1d16aa 0x99611d8645082e) (w 0x359c20184c7175d 0x105c00384f311da 0x131c633431b8c8a 0x27b4489441f801e)))) (q (q (q (w 0x107c18d8d890226 0x8ec13285810ade 0x1caa18dc4170c8a 0x9942b7831b02fe) (w 0x5fe32284170476 0x23b420f817b08c5 0x1f1c6c48a810df2 0x29d43228007024e)) (q (w 0x53a11dc41702fe 0x100c226850f09b6 0x1c200845f08c6 0x105c0bf8a750c8a) (w 0x134c4ec414f8476 0x1be44cd4265883e 0x9940a7431b82f6 0x19140bf831b082e))) (q (q (w 0x50409f88f2829f 0x1c643678272883f 0x1c6c02b806111c6 0xc6c23489d90dda) (w 0x5fc0a78a75000e 0x21f202bc4170c8a 0x236a0edc1db1d72 0x76c0ba878b1972)) (q (w 0x19403b84b5110e 0x8ec055805708a6 0x15346c480e717b2 0x276426f84f10a1e) (w 0x1c18d814f08d2 0x105c322817f14ea 0x7441fb889e80af 0x8cc4f688e2829f))))) (q (q (q (q (w 0x19140bf80571522 0x13cc27888ec80af 0x118c03b86b882ff 0x8ee03b8d9c83b7) (w 0x13e424481151225 0x11165948aa68637 0x2762244c5991261 0x2f3468d89131ac2)) (q (w 0x24e45ec83d3082e 0x74c45344a180ae 0x74e05588930942 0x2412250c1131b95) (w 0x289c471407180e2 0x25b44c989d689c3 0x224c0ef81d289e3 0x49471541d38156))) (q (q (w 0x150e25f8552824b 0x259a2afc5831299 0x105c2af8835024a 0x16042c180ac824b) (w 0x2b60928057082e 0x12840568b1d1c55 0x3dc2a18bd6815b 0x15c4a580ad114e)) (q (w 0x2c0a092c0ab1126 0x32fc47c8363028e 0x8cc18d82dd1c56 0x238c5eb80770106) (w 0x2ac44980571296 0x494480806503a6 0x244c08a8aa28637 0x193411d80830466)))) (q (q (q (w 0x1c092831b1a7e 0x364467d4125882e 0x18647c58485186e 0x13bc69c8057082e) (w 0xfec4a6423b8c9a 0x24c412e852d085a 0x9745d688f884bb 0x38ac06b823b04c6)) (q (w 0x229c055889311c6 0x39bc0148d39015a 0x38aa056c1251262 0xf346c440d78052) (w 0x105c06b841d19f2 0x35e056893900ae 0x35c2798e1d1299 0x2b60568939082e))) (q (q (w 0x138c52c81b911f1 0x18428b850f01ce 0x24c40e9841700be 0x108c05588931a72) (w 0x35c657851681af 0x197a06bc417000e 0x105c38c837708fa 0x358422888e300ae)) (q (w 0x35e06b80ad082e 0x197a092cd6108a5 0x193438c8377090a 0x15c20b80d711c6) (w 0x358422b40d7815a 0x105c49c8bd907a6 0x1daa0dcc0ad00ae 0x1b7c2e6423b922a))))))) (q (q (q (q (q (q (w 0x98e07d835284bb 0x108c51384b50a7d 0x3ec05681d304c6 0x2ac44980d70372) (w 0x98e05588930282 0x238a18dc0ab1a99 0x98e0dc859904c6 0x160c216897114cd)) (q (w 0x24c47378d3907f6 0x2ac20b801704c6 0x5e4a680d7015a 0x34e41fd842d0249) (w 0x4964a680ad082e 0x98e21185990a41 0x153413180ad09c1 0x74c0dc81251262))) (q (q (w 0x98c25a835084c7 0x15342c188a701ee 0x253406b81b903a6 0x158a131c0ab1126) (w 0x205c76388731d7e 0x13c428e8d051046 0xd462ca85970d0e 0x1c3268a3903b5)) (q (w 0x2744a088e3082e 0x36ec2ea8881096a 0x15c4a581b903a6 0x208c0558893129a) (w 0x39c41689670a6e 0x1e645958b150b2a 0x160c41a81410b32 0x244420b84fd0336)))) (q (q (q (w 0x252c0dc81d31286 0x2534022893f00ae 0x208c3c081251262 0x2ac44980d71202) (w 0x22cc0a2813a83b7 0x3dc1b6816f02ea 0x244448081db114e 0x224c00b80d703a6)) (q (w 0x252c09289310156 0x4ee3c087d700ae 0x5164d98f4102dd 0x23e47b2894f0b2e) (w 0x250c48880f713ea 0x5c4a680d703a6 0x49449880ab1126 0x1e0402b894b0372))) (q (q (w 0xd420edc13b1046 0x12dc41684eb0282 0x253c2cb85d10baa 0x4ec0ed88a71a62) (w 0x250c48884fd1046 0x15c4a581b903a6 0x253406b8045127e 0x49449880ab1126)) (q (w 0x165c34384f08277 0xca44c487a083b7 0x1e2c16d87bf105e 0xdb41508b2d0f06) (w 0x39c2a9435181ee 0x376427184bb1752 0x16644b28a950a3a 0x5c4a182630206))))) (q (q (q (q (w 0x24fc02b894b0372 0x494498894d008a 0x224c06b813b12da 0x49449881410156) (w 0x24c209dc0ab1126 0x2ea2131c1250636 0x138c07388a70b06 0x165428e816f06a2)) (q (w 0x1754417878b04c6 0x74c4a185ef17ea 0x2a543b280571296 0x24fc5418911002e) (w 0x4ec2c6894d008a 0x24040dc81251262 0x2454055889301ae 0x224c092893112da))) (q (q (w 0x2afc41742638156 0x4cc69888a71366 0x2a0c54a876504c6 0x74c4a1891112da) (w 0x15c4a581b9002e 0x253406b8045127e 0x49449880ab1126 0x512099c13b0b1a)) (q (w 0x244469888a701ee 0x5c4a680d71286 0x252c09988230f02 0x224c092893100ae) (w 0x6e409d858d0156 0x14dc4a0414583a6 0x13f40cd809d0ac6 0x3d044d9426380ae)))) (q (q (q (w 0x98c45380f70542 0x24044718a27094e 0x2b44a18911028a 0x1e044a680d7002e) (w 0x36ec4408ec70ba2 0x208c2ea84b7096a 0x24c405588930266 0x4ec2c681d3024a)) (q (w 0x5e0dc80571296 0x98c0bf812b1751 0x33bc253800b0006 0x1184270854d0156) (w 0x220425a84b7002e 0x17447638dbb0baa 0x4ec2c681331046 0x25340928931008a))) (q (q (w 0x2b406b81b90b92 0x2444449894303a6 0x5e02b80ab1296 0xd1a022c59f0771) (w 0xf4c2ef40ad939e 0xeac0a886ae81af 0x4ce1b18dcc824b 0x103a09dc70b1039)) (q (w 0x1d0c3b486dd0fd6 0xdb468f414598be 0x74e1d68e008373 0x11bc1fe42639b32) (w 0x355c535431b8a12 0xd462698675147a 0x1cea1a9c107134d 0xee638f86dd1a12)))))) (q (q (q (q (q (w 0xf3653087bf12a1 0x35e2da80df01ad 0x25021fec5791475 0x215c1cc85790d4e) (w 0x253a207c16301ae 0x243f7441d9416 0x2974009846b001e 0x107438585b50896)) (q (w 0x233a20ec44709b6 0x103c5224451934a 0x5a419b8447083a 0x13cc69a8402881f) (w 0x27cc7288b3b0dde 0x37c355886b1bbe 0x34c43fa85a9174a 0x2fc4463857514ca))) (q (q (w 0x29140b48a630e4a 0x298c24540df881e 0x103e2e48daf0412 0x257431f88371291) (w 0x12449485750156 0x4c4104893516ce 0x37e06f840f112a 0x257431f88371281)) (q (w 0x8245b385750156 0x18bc38e8924881f 0x1076104891d13fa 0x1072230c0490fd9) (w 0x1c9c39a8667077e 0x27e42f38a7107a6 0x103c230820901be 0xaec45a8a30883b)))) (q (q (q (w 0xefc0a8819914e2 0x16f426285e50b1a 0x103c48c891d083a 0x36bc230820901be) (w 0x2d1c5ef812c8333 0x14a429389f70dee 0x103e4e685d919ea 0x2e60cc81310171)) (q (w 0x1bac37a85d90a55 0x34fa0ccc7370e7a 0x120c26884331eda 0x11865058656883b) (w 0x4d41d08cab02d5 0x11ae39885ff07de 0x11be27b85290a8d 0x1ce4072837b032d))) (q (q (w 0x11ac23785310de2 0x13dc0b4812f1146 0x103c2ff8a1a88d7 0x20c134812d08d6) (w 0x38bc227806508c2 0x120c22381630172 0x74426885790bbe 0x37c39f8b670406)) (q (w 0x19e420e85ed0cea 0x21d43c58cb4881f 0x39c1f783a10e8a 0x194041812d01ca) (w 0x39605c80df0e7e 0xefc6138b3d0e89 0x39422b862f127a 0x1ca4398819713e2))))) (q (q (q (q (w 0x111c06f86f70e3e 0x80c0e884830cf2 0x19d4538800716ce 0x103c29285270b1a) (w 0x269426885790bbe 0x18c46488c2681cb 0x24f449f83bf1866 0x26940728a1b0606)) (q (w 0x29c433c80b901be 0x103c20e85790cea 0x111c12f40e59a7e 0x97e46183ee832f) (w 0x194c134840f8cfe 0x1084005844f011a 0x8dc399820b025a 0x65c262842d1c5e))) (q (q (w 0x1945ce423782c6 0x22b432688a308aa 0x113c2fe845484d3 0x13dc0a98269011a) (w 0xa4409682370016 0x82c09a81d10406 0x10b4262853301c6 0x1cfc19b80e5032e)) (q (w 0x58c05c816901be 0xefc4dd8c32811b 0x282c181892512d2 0x38c0cc8363139a) (w 0x58c05c80df085a 0x34046a740e3811a 0x1cf41b189cd1146 0x360c07181970af2)))) (q (q (q (w 0x37c39f8163011a 0x11445f8408d8172 0x3a072c08d01c7 0xffc6b48fbb095a) (w 0x34fc42e8a7305f2 0x1c9c4ce8411082e 0x27345578a1b0dc6 0x4b6072857507ae)) (q (w 0x35020cbc2f91f75 0xcdc06f873f081e 0x2304003872913e2 0x11744b084ad032e) (w 0x1dca0ccc0e50aea 0xf9c5d282d10482 0x1ca44f8819906c6 0xc0c46a88c101ce))) (q (q (w 0x12bc742845d025a 0x2e40468337083e 0x25842568197000e 0x1cb20ccc0e50aea) (w 0x80c00381990c9a 0x15d405c81691d0a 0x13ea0ccc12d01ca 0xf4c45d420397b2)) (q (w 0x1d7a105c575106e 0x1ce40088ba50592 0x311439385110256 0xbe40cb85c702fe) (w 0x3abc446865304fe 0x80c1058d6909b6 0x5a406f873f0332 0x3942ba808d0172)))))))) (q (q (q (q (q (q (q (w 0x34fa008cd3f025a 0x2e6168808d85c2 0x21aa06fc9071261 0x8f439b40e58b5e) (w 0xc44141412d970e 0x6661188334832f 0x189a101c6791281 0x1df2105ca6506c6)) (q (w 0x268c01c851710f2 0x49201ccaa50242 0x361439c412583ae 0x309211bc72518d2) (w 0x56c4ef423d9d2e 0x1cdc603873884d3 0x4fc1df897284ff 0x13e469f429183be))) (q (q (w 0x8be1178d3e87ff 0x34fa207c6471a7d 0x94c69f441d9b3e 0x24a4024893484a7) (w 0xa062198280883f 0x161a042c0851a7d 0x1642230c45d08ca 0x11ae63984090816)) (q (w 0x11be008802711e5 0x2c62245c9ad1985 0x1e7443a44a181fe 0x131661a8744895f) (w 0x34fa269c63b1a7d 0xdb424b44e18ca6 0x13ce6b98d3e89e3 0xcd427cc9cd1855)))) (q (q (q (w 0x8c469f44fb823a 0xe1a27dc4fb0a13 0x29e4227451d8d96 0x9d613a8d3e8a53) (w 0x30aa29fc1991a7d 0x8ac69f45438262 0x151e1418c2a8457 0x150c426810d0622)) (q (w 0x34fa27dc4fb0fda 0x192c69f407380e6 0x95612a8d3e8a87 0xddc21083f51f81) (w 0x1d603a84350006 0x10d42968b7d1a7e 0x8140ad873f1856 0x1fd424289dc86ef))) (q (q (w 0x11f42274485939a 0x1214615455f8906 0x14b429885bb11da 0xddc49d82b10e16) (w 0x13ec21a800b02b6 0x34fa005c4f30fda 0xb3c05d42338466 0x18e031843d0c5a)) (q (w 0x1fb427d800b1871 0x2c1048e168017 0x2e3f684fb02b6 0x2ee08683110661) (w 0x65a10fc21f1829 0x33b47054197821a 0x2d7c0bb84611282 0x28a47bd87f5090a))))) (q (q (q (q (w 0x30ac003870b1ae6 0x286465b42cf8b92 0x1c5278d9d0462 0x8c62e7808b0ca6) (w 0x1fb41678ca11855 0x8c2167c00b1a7e 0x8c669f87ed1ae6 0x361a1bbc8af1665)) (q (w 0x14b20ccc19919b6 0x159450c807516fa 0x8140cc811d02ee 0x27340038d7318ca) (w 0x8c461585c9032e 0x2c3f68d3f059e 0x1d60ae8bb08017 0x5de0ab815b1225))) (q (q (w 0x34fa0cbc26b1a7d 0x8140364199849e 0x8c608e853e80db 0xcba127c2e11f95) (w 0x2e54005426b8dee 0xa145cc83ee859f 0x86413589ef034e 0x8ac2a3830f066a)) (q (w 0x13cc15d41a7866a 0xaee615800b172a 0x348c0c3802b0ac9 0x4b44cd8bf085c3) (w 0xc3c1ea8adf1036 0x30f414183ef0dfa 0x14644f68c2b05e6 0xcd410c826b0016)))) (q (q (q (w 0x4b627c82bb034e 0x3620d3c0171279 0x364c69f40d99286 0x4b44708a028433) (w 0x36215dc00b172a 0x24f206cc00b134a 0x2fa406c8631134a 0xaec0b488851a7e)) (q (w 0x36410e8c2a81b3 0x4b409085191a7e 0x484167891d0016 0x285469f400b825a) (w 0x4b612084b281b3 0x34b210ec6551a7d 0x22141c4815b1432 0x99215dcf1902d2))) (q (q (w 0x2274329856d1c76 0x9f411f824e84cb 0x1c4c47c424f8016 0x34fa15dc4510576) (w 0x29fc69f427184e2 0x252c09689b6859f 0x1b412782650ea6 0x2534055893d0306)) (q (w 0x14b40c282091272 0x2864696870b129e 0x11440ad800d1e32 0x1144550893f1a7e) (w 0x1384229400d8576 0x14646f7821e80db 0x1cbc3798d748157 0x34cc587412d8b76)))))) (q (q (q (q (q (w 0x87e21a84ef1b72 0x93e1fd88450e71 0x52132c9171315 0xaee08e810d03ae) (w 0x21da179c1d7114d 0x75c0f0801500f2 0x604691818702aa 0x1c1c179401583a2)) (q (w 0xaec77c8b5b069e 0x74418680150242 0x546c58c2a802b 0xc345068d3e802b) (w 0x54228839e8577 0x9461288d3e802b 0x79e45381e71125 0x2b82179c251069d))) (q (q (w 0x16ec4a043898456 0x2f6c39d43d58b72 0x9be1378d3e887b 0x118c2b289ed10d5) (w 0x117e003845f08d2 0x2f721e9c4db07a5 0x1c52844638946 0x12ce318899e88d3)) (q (w 0x33c2279c70b1815 0x16ec0b244f98e12 0x1e603c8daa82cb 0x1b2a174c3cb05d1) (w 0x1c9454b44fb915e 0x151e34f8a468a7f 0x3522c3c1dd1ab5 0x1a6438140d582c6)))) (q (q (q (w 0x36e06e80da8b13 0x8206ec3ad11ad 0xb2c173402187f2 0x89e083822685cf) (w 0x147201cc00b0071 0x1ccc22243f9915e 0x14760fa8b04888b 0x35f2282c0fd0a09)) (q (w 0x297c47745918c62 0xbac69f45c7866e 0xbb61768d3e85d7 0x34fa177c2ef1a7d) (w 0xbdc69f422d845a 0xbe617c8d3e85ef 0x34fa2e6c6371a7d 0x190469f45cf8c9a))) (q (q (w 0xbee17d8d3e8bb3 0x34fa172c2e51a7d 0x99c69f42e385c6 0x2260448d3e84cf) (w 0x34fa045c08b1a7d 0x1ec69f407f80fe 0x1be0378d3e80f7 0x34fa03bc0771a7d)) (q (w 0x93469f424b8496 0x8d611a8d3e849b 0x34fa041c0831a7d 0x9cc69f426d84da) (w 0x177e07c87ca84e7 0x181a226c3d30899 0xbe413945ef8466 0x180e12986288bfb))))) (q (q (q (q (w 0x1b2229c08b08a5 0xf1c5e4406d8116 0x186e3848ce68c33 0x188a301c7110c05) (w 0x159434d80070802 0xde2200c7f9080a 0x134c20043798496 0x10063fc87090aca)) (q (w 0x101640c88751d81 0x3ec0b8801d0649 0xac5d6845e82e3 0x28e37380a28057) (w 0xf1a311c08b04e1 0x18a61388e39045a 0x117a316c7131e09 0x2bcc578463784a2))) (q (q (w 0x103c36a463b8752 0xc8437389d48c7f 0x7600e801f0032 0xc0c3b38a4119d1) (w 0x264c4178c528c83 0x1e2c1b88e430dbe 0x25d456c84090f02 0x4fc5f28af90942)) (q (w 0x3e60f480f90606 0xa12322c59f1b29 0x213a323c2ef05ca 0x2dba324c8731082) (w 0x192e232845d118e 0x253c04e8985010d 0x34744a68881026a 0x1f444c98da70676)))) (q (q (q (w 0x231c42d88510fc2 0xc92326c3ab0606 0x9bc3d682211152 0xb6c1b28241048a) (w 0xf7419c8b2305a6 0x1f843e887711b52 0xc961d5830303ca 0x5dc11a841b00f1)) (q (w 0x253c04e8985010e 0xc9443a8d1d129a 0x250c463808b0b9e 0x184479940799222) (w 0x29bc6d386c30fae 0x1e444084bf05ba 0x344a03cc3ab0c9a 0x60c765843504a2))) (q (q (w 0x23da043c08b02ba 0x2a141d1409d896e 0x18460018d268747 0x193604584e108a9) (w 0x240a072c5b301c9 0x13bc2c18a3318de 0x4f409b8c428ca7 0x24941a98c0115f2)) (q (w 0x2a646cb88f90ca6 0x1e743b889bd1056 0x21cc3f087d10f16 0x24444a1887510da) (w 0xdac1b2894d0766 0xd4e56088a7008e 0x32a32ac2531705 0x23e2028c0cf00a2))))))) (q (q (q (q (q (q (w 0x61a065c931120e 0x43c0c0465780fe 0x19e603f88588cbf 0x3c1c0c2815908bd) (w 0x197e0aa865e8cff 0x19e433f807308bd 0x26c30c465f8cbe 0xbdc0cb80cf0496)) (q (w 0xe8437d851a8c33 0x237c09a8349069e 0x264c4b6871104a6 0x19e6085845e8a37) (w 0x1a6667f8b711586 0xd22006c0730019 0x19e20b0c25102c2 0x5740c281811c4a))) (q (q (w 0x1a7e087845e8cf3 0x12945c4866308bd 0x67431a85eb0d5a 0x35aa252c4330e1e) (w 0x15bc15e463594da 0xaf664c863519ca 0x210a331c15508bd 0xb4c13746ab8756)) (q (w 0x10dc12a85c08d5f 0x1b2e2848aa48d73 0x60c0c080850425 0x1b5626c80c88d9f) (w 0x1c2c21685251b6d 0x13a466e45258dea 0xc277800c8dbb 0xa141898628801b)))) (q (q (q (w 0x9c4175808d047e 0x18a62ec825304e6 0x5744e9825314b1 0x9cc18986468dc7) (w 0x316c5b546f18c5a 0x19fa37ac9931462 0x4d46f147039e1e 0x1c664ca893a8e0f)) (q (w 0x9c238ecb951235 0x9ca15fc275057e 0x1ad61a4834f0d6a 0xc4c1a4824b0509) (w 0x9d2189c8ef1492 0x1c0438c472b85de 0x283c10e88f50e36 0x5660ac8662843b))) (q (q (w 0x9ca10ec21d1271 0x9c2331c25309a6 0x55451247018442 0x1c6e35a82708e33) (w 0x232a396c25100ee 0x11ec6ab472f8e16 0x19d460b8735154e 0x15c43a847318e4a)) (q (w 0x2d82399c70b0b72 0x65a39bc5b909ea 0xf240b047438442 0x138412885fc8ea7) (w 0x1a6c35c475580ee 0x8ac13a475f89c2 0x1561268055050a 0x97a174c39d05d1))))) (q (q (q (q (w 0x1384800425f8716 0x16e4101898e873b 0x80e53e853f1a16 0x1c9428f8d0b183d) (w 0x145229fc20309de 0x263c39c848306f6 0xdee39287f51182 0x9fa241c4f91a21)) (q (w 0xc2e1e8830b06b6 0x3bbc0408d7b08bd 0x4c22f435b89ee 0x15a4004c009001e) (w 0x16cc5a8400f8af2 0x4401388f08027 0xd6c18543d191fa 0xb3439288b71cc6))) (q (q (w 0x3c258896b12fa 0x35c0c985b510ae 0x1b22166c791000e 0x191c36b430b9d1e) (w 0x12c64878db086b7 0x1c2078233088a 0x103c119860a89f3 0x162c39b82be8a2b)) (q (w 0x28647088c55082a 0x1384326808b086a 0x15a60fe899109b6 0x1e9a02ac05504d9) (w 0x197a2bcc45b048a 0x159c1e942098412 0x222b3c5e50bc6 0x22ac2b385b70b62)))) (q (q (q (w 0x26c17682a48acf 0x8bc302409b845e 0x1fc22f458b8cf6 0xa7c13a407380e6) (w 0x8b431b45b18532 0xc5403945b78d6a 0x5540868440862b 0x944037819682ab)) (q (w 0xe261c883888c6f 0x220dec1bd08b5 0xe345a1465f8e62 0x1ad61e487250a3e) (w 0x16de18985b704e9 0x2a3a1e8c3d1124d 0x30e422f46c983f6 0x2239bcb691e0e))) (q (q (w 0x1c94225873306a2 0x426084865a86a3 0x33821a8c70b06a1 0xb74624465b896e) (w 0x1dd462e87ac8ecf 0x1414602813d17c2 0x16e42b8830a8ed7 0x112c12c8b210012)) (q (w 0x1fc4469876a84b3 0x65a185c0ff0512 0x112c00745718482 0x136c2b485e48ed7) (w 0x15a62da8d690ed6 0x7f40458b690cfd 0x26e33d809a8bcb 0x15c233dc22b0e55)))))) (q (q (q (q (q (w 0x10242fb45718442 0x11542b5889a8bef 0x13740448aad0402 0x904357456b800e) (w 0x1abe0fe88bc8cff 0x9d2395c72514d1 0x1aba3b5c2d300ca 0x19440cb46af8116)) (q (w 0x18415f4651868a 0x16e4004406184e2 0x1d6e17b875a8ee7 0x2243ad837904e5) (w 0x22413a437985ee 0x10ec13a477d85ee 0x13d45bf822f0ce6 0x37e450b80090b72))) (q (q (w 0x8be38584e105f2 0x16da21dc13f11d5 0x1c34045871902ba 0x2e6c26f820e8b6f) (w 0x183c35186830db2 0xe144e6800b08fe 0x5746b743838706 0x114c20d80aa88ff)) (q (w 0x95421985d90116 0x8d459345b986ae 0xa1427a83170802 0x1764558858b0012) (w 0xd5c0cc82550bd6 0x59451b8940862f 0x10cc2ec808b19ca 0x13dc31e840282cb)))) (q (q (q (w 0x10cc1408ba307be 0x339453c4281968a 0x134c045821b0156 0x10cc34d8d450ebe) (w 0x1992055cc510df2 0x18ac45286fb15ae 0xd5e1e482530caa 0x1a6c1ae812d0011)) (q (w 0x1c2ec8280825b 0x17ac6b883168503 0xc5e2ec87090e7e 0x112c398835d0011) (w 0x10063848c8e86bb 0x1a6c2698b310259 0x318432f412d85f2 0x183e2938cc88807))) (q (q (w 0x8e61c28bbb0471 0x1dca315c15d104d 0x1c2c601844b0e62 0xd743518aa68c7b) (w 0x2d4a32ac70b10c2 0x1c2c6dc83d5043e 0x3c6450c421f800e 0x1bc03d856487ab)) (q (w 0x28041ea853080f7 0xf56277815d0116 0x1d442b2c56d0011 0x197e3858ccf0896) (w 0x1bfc29a80e1058d 0x2a6c2f683c50952 0x1c2c3928a7d17de 0x65a070c00709de))))) (q (q (q (q (w 0x8d413a42c7847e 0x120a1e2c0830b9e 0x38456a4483800e 0x47e08f845e81c3) (w 0x120c10185ed06f5 0x13bc3858ccf0afe 0x1c29f437b800e 0x31ec515845e8a6b)) (q (w 0x13bc0908d9a8a7f 0x13840458c228ccb 0xdee29a837a8ce7 0x1d6c067829d078d) (w 0x63a14ec2f70c32 0x34e0e781cd01a6 0x36c20c7c3bf0a89 0x26fc3c941cd8492))) (q (q (w 0xc1468342499602 0x18662cd8bbc8a6b 0x2be2341c71301b1 0x1e2c3b889bd0616) (w 0x328c41788250fc2 0x1a8e0fa80ff0baa 0x26f43c2850502e9 0x1f643ed8be10f7e)) (q (w 0x1fdc0de86a90a3a 0x3fc0fa85350f56 0x167425b86a28e33 0xcdc46e87190eb7) (w 0xc9a3afc6831222 0x1efc1c781af0446 0x2cb43ec813d17c2 0x6f43c98f2d07c6)))) (q (q (q (w 0x12dc5fa87ab0fee 0x2cb209ec1f501fe 0x71c74c81bd1e5a 0x6be09e86a30b3a) (w 0x7d43af83a5075e 0x23742aa854f01fe 0x224c3418911066e 0x6f20e3c683010e)) (q (w 0x88e6f889e7096e 0x1b1c0de8cfd0fb9 0x88a3afc59b0b96 0x1dce29a8497140a) (w 0x1e6634180871125 0x252a3d0c2b5009d 0x23ea0e3c1c70d06 0x1412341c8f914c6))) (q (q (w 0x1f645f987bf137a 0x1e4c354851d0c76 0x3a643d587f7037a 0x3fc29a85550a9e) (w 0xc0c0fa8c4f06d6 0x1a0a3e5c75b0c77 0x22a44f147eb9bd6 0x9140a4893d0f5a)) (q (w 0x2c8c19d85cf06ca 0x1dc419286a907ba 0xb6c16b87e10fa2 0x167432d84e5105e) (w 0x250c18184b70d12 0x2b4a272c3ab03ca 0xce41228f2d1152 0x1aa43eb896f1646))))))))) (q (q (q (q (q (q (q (q (w 0x153c74c87ab0fee 0xeac0f283030aaa 0x59449f84e50d13 0x253c4a188930116) (w 0x234c34187eb1416 0x1d7c3b944e5838e 0x1a0e2aa854f0a6a 0x2e2a354c0231551)) (q (w 0x14d43b986830b36 0xeb42aa854f0f4a 0x11c1b282228d07 0x2a32111c9430b3e) (w 0x3cb43b28cad0096 0x88c347868d1d32 0x153c34180f3020e 0xeb418189430aaa))) (q (q (w 0x139450588f903ca 0x2aea025c1c711a6 0x37c430489e70972 0x252a079c3ad0b36) (w 0x12e02581079416 0x71e3f087710511 0x279c43a82a911cd 0xeb42cd86970e8e)) (q (w 0x90c3f98e768447 0xa261818b010672 0x3ca154c1490eb9 0x1c3c17e40f39602) (w 0x12d465d44e58866 0x3cc49f8c8109ca 0x3e0c3c98c95091a 0x24444a186b70b92)))) (q (q (q (w 0x22c1d6873f0606 0x1524295468386d6 0x320c01984f50376 0x32040368cb711d2) (w 0x138438784330b72 0xa2449f40338116 0xdac1b280330d06 0x224c0f2804706c6)) (q (w 0x282c48884fd15de 0x15342a785550096 0x7941d589b48067 0xe046ab8909096a) (w 0x19d451e836314d6 0x1c94225873310d6 0x23e4019894f0e16 0x1c0258a0b07ae))) (q (q (w 0xab43ce80d28067 0x1a5412489e710ea 0x1bdc39d406d84ee 0x19bc04d8c7681a7) (w 0x1aa20ddc007127a 0x1efc5f6832906e6 0x9641d9894e8493 0xcc0258a0b04ef)) (q (w 0x92458b4289800e 0x153c74c87931e5a 0x331a124c5350aaa 0x1a8c24984b905be) (w 0x125c1b587690f72 0x250c35b82490b36 0x14d412c894f1222 0x7943cc80ff0512))))) (q (q (q (q (w 0x1c019804b1416 0x94c3428d44855b 0x1b413c893f198e 0x3a643c7859f0d46) (w 0x1adc2aa854f0336 0x9644a789111286 0x1e6407f81e50a6a 0xd4c0dd406d800e)) (q (w 0x37c43a384b91102 0x29ac036859b0d2e 0x1e6414482ad054e 0xcc12c894f03ca) (w 0x1c025854d1416 0x31dc379858a8067 0x29ac49e866f0e76 0x3cc319404b800e))) (q (q (w 0x153c79687931092 0x1adc48889430aaa 0x11c1b2836b0606 0x18cc2cf860881e7) (w 0x3cc11187ab108e 0x23e41a88303129e 0x24444a185550a9e 0x1c01981e50d6e)) (q (w 0x12e41b58aba81e7 0x1a4c6f8849713ce 0x6ee29a82490b36 0x88e003827701e5) (w 0x18cc24b8f2d1091 0x88c12481bb0b36 0x79435b89111286 0x3fc12c894f0066)))) (q (q (q (w 0x6ee00380f30f32 0x166c34b83530e8d 0xa9c1d8806d0096 0x9643cc894f0376) (w 0x18bc2a681e501e6 0x196a025c0070066 0x224c0458325105e 0x1a2425b859d0d46)) (q (w 0xcc48889430c5e 0x3562036c04b1296 0x1f2c44940f3867e 0x250c036893f02ca) (w 0x6ee025894b1222 0x1e6407f875b0491 0x24444a181bb11f2 0x6ba0ddc04b1296))) (q (q (w 0x3fc2aa854f074a 0x6ec1d588f90f32 0x12c4a589111286 0x12dc34886c2835f) (w 0x24f44fd863b0be2 0xc5c3df88551126 0x24fc3ec87dd02ca 0xcc1d4806d07c2)) (q (w 0x6bc16b89111286 0x1b6003804b1296 0x8543cf81370eb1 0x28e07f89110146) (w 0x94c3018ae30fcd 0x28c318893f0866 0x1e140ba85050082 0x1f6c09a87bf137a)))))) (q (q (q (q (q (w 0x18bc1f0851d0fb2 0x23e41d7879901fe 0xcc0d782d700da 0x1862036c04b1296) (w 0x153c796879317ea 0xd941b583ad0aaa 0x1f742e58dec8147 0xb5c34783e113ce)) (q (w 0xd8c39e86670146 0x250c2a683ad008e 0x294c36140a39222 0xa9c347885514d6) (w 0x1b1c12481bd0fba 0x1dcc29a859b0b96 0x1c2aa854f0a9a 0x23e43cc80ff0766))) (q (q (w 0x250c036894f0146 0x794025894b1222 0x1a9431280088097 0x1b636d86d30de6) (w 0xcc02587051c35 0x1d4466789848067 0x93a025c0070e16 0x347c22a8363098e)) (q (w 0x39c7158a1911f2 0x34ac270865316aa 0x1c025894f1442 0x36fc44981f50a9a) (w 0x253a051c033124a 0xcc4928137843e 0x163413241af8146 0x17fc6e283ad026a)))) (q (q (q (w 0x307c50c88f90e3e 0x34ac078865316aa 0x1c4a584ef002e 0x249405181af0377) (w 0xce50580330a9a 0x253a051c66f0c7d 0x229c02581af9582 0x3dc1b686aa842b)) (q (w 0x2b0410a81368447 0x69a09bc925114e 0x117a0d3c93f0c62 0x856277810f1542) (w 0x15344538557026d 0x36a019ca0b0066 0x36e469c80090bda 0x13bc4b8812b1b22))) (q (q (w 0x4ae09f8cc081b7 0xaf448187c710d5 0x1c2778c711836 0xce019894c826f) (w 0xc0c2508dad0745 0xc0c250814301fe 0xce50580328493 0x2a1a12cc00706a1)) (q (w 0xe9409e427783f2 0x4f625b8719075e 0xeb44b782290de9 0x26e1ca809a8453) (w 0xe3c3e88bfd0ec5 0x28c412287bd10ea 0x22e411482270c12 0x18c42f48303075a))))) (q (q (q (q (w 0x9e623b87a8844f 0xe72144c08b0e6d 0x28f433a83810c8e 0x1c223801310d6) (w 0x8d45c7826e855b 0x10fc403845f04ae 0x94c38985cd0bd6 0x22041008df484af)) (q (w 0xf4c16982dd17ae 0x16342d780e513ce 0x11c423b86c28403 0x14e42d688550f52) (w 0xb7479289e70fba 0x15341008aad1102 0x66c48889431272 0x29ac49043178766))) (q (q (w 0x11346bb80e50332 0x2d142ec83c30b82 0x1a14343893f0866 0x252c449839f062e) (w 0x15340198939055a 0x282c4a680071416 0xc5e38587508333 0x24e40cc813b129d)) (q (w 0x1c505854d0066 0x3920ccca0b129a 0xc9619e85e309ae 0x24e40cc81fd129a) (w 0xca6505854d0066 0x2840bb81fd1511 0x664019893901ca 0x3f6c4f0433f9416)))) (q (q (q (w 0x279c3eb868d1326 0xb7433c88f907c2 0xecc19f888103c2 0x3944a7846d0142) (w 0x24444a1858d0b6a 0x24e40cc81fd0336 0x282c194894b0066 0xcfe0ae86988143)) (q (w 0x1b0c29c85ad04f1 0x24fa13cc687068e 0x379409a82791966 0x1f744b7899310aa) (w 0x78416e83e10fae 0x250c1d98aad1102 0xca44a5819b1222 0x153405085e1096a))) (q (q (w 0x24e40fe833f11f2 0x28650581990066 0x7f405089c7129d 0x282c49c854d0332) (w 0x2cfc1cb40a18066 0x786450894e8333 0x3dc1b6858d0b6a 0x2213cc8a71126)) (q (w 0x4e6a484470026 0x24e40508279129a 0xca62a68a0b0066 0x24fc1b982571279) (w 0x1b847e9897b0f26 0x24942ad8c4f0fe2 0x264c3df8ee1093e 0x1f6447c85390b5a))))))) (q (q (q (q (q (q (w 0x373411188a10fae 0xdb448889430766 0x229c44980f703ce 0xcc49c80a104f2) (w 0x282c194894b0e7e 0xc5a111ca0b129a 0x88c4a7894d000e 0xcc49c854d04f2)) (q (w 0xd6a111ca0b0142 0x1cd410a87290632 0x16cc4928e931e46 0x39433a83250bb6) (w 0x251a10ac0070026 0xc6447c86d705a6 0x18b447c431793a2 0x1b441698621128e))) (q (q (w 0x180418b84d30db6 0x6b218bc6751dd2 0xc5c0d6c13502ba 0xecc6c28199042a) (w 0x3940e885db07fa 0xf5c00983250b66 0x13c2072c73f114e 0x6661d981d70b1a)) (q (w 0x39c0828e931249 0x24fc129847e842b 0x1f5c370899312f6 0x23e41d98a7715a6) (w 0xc5e4a5836d1a3e 0x7440f5861f0bc1 0x39410a8199062e 0x88c05088a70a9a)))) (q (q (q (w 0x25340198a0b1272 0x1c09d40a19416 0x24e4050894f129a 0xce2a680331416) (w 0x1b667b866f00d9 0x19ac3a4804f0c91 0x208c41587230782 0x2863368df11216)) (q (w 0xd2437b8bb50e9d 0x1d0406d413b9446 0x13bc510850f1aa2 0x31aa06dc0070e26) (w 0xefc13241eb811a 0x247c38f859f027e 0xcc480865311f2 0x95c1298bac842b))) (q (q (w 0x85610a89388447 0x33dc207872700d9 0x1b6003889d05f2 0x371c3df81a10645) (w 0x365c09f83bf0f92 0x23e20d0c0f70606 0x167c0d080db81b6 0x85445381e90a9a)) (q (w 0x68650589391126 0x192402285f90f41 0x167c34385e90e92 0xdec46040459326) (w 0x1c9402582038406 0x24042a681a1129e 0x6860038a0b0066 0x6844928aef1125))))) (q (q (q (q (w 0x2e7a10aca0b1272 0xb4c21e825790aa 0xf1420d82351052 0x220429f84bf1ac6) (w 0x1c4c1c6837902c2 0x1cfc111893f0d0e 0x99600385cf1296 0xf1c6f8809b09fd)) (q (w 0x77c34382650742 0x23e4111893f0b3e 0xcc480854d042a 0x24942ab88a71126) (w 0x282c49c894b0342 0x24e204dc0070e7e 0x18c45e1421595de 0x18a457c893f026a))) (q (q (w 0x1943c588391326 0x1754651882f1046 0x24f44a5892501fe 0x7fc14e4265800e) (w 0x12d425f888117ae 0x1c4a58265053b 0x85447c859f03be 0x24942ab88a7071a)) (q (w 0x85601989011272 0x38aa022c6310089 0x94c3148bad0106 0x2842ea4265800e) (w 0xa74050c6310d0e 0x252c4a18265127e 0xa7600388f9127a 0x684449809b0429)))) (q (q (q (w 0x21fc47c409b9416 0x296c1c682f915de 0x224c2a6809b000e 0x6844928557114e) (w 0xcc50589011272 0x25bc13d89fa8137 0x12843c187810f7e 0x77c181813f0876)) (q (w 0x155c56888a6842b 0x26c4a7854d1202 0xcc49c81a1124a 0x26e505894d1416) (w 0x14fa0c8c191161d 0x68638587530792 0x9e008802711f1 0xc66480827b929a))) (q (q (w 0x26e505809b0066 0x14446a8800d0d3d 0xa22191c92509de 0xc8c2ab88a703f6) (w 0xcc480809b0a9a 0x4c44a643239272 0x240404d83230263 0x1a8405040338066)) (q (w 0x282c019409b8b3e 0xc8e07b82908067 0xca64498325914e 0xca400385a9129d) (w 0x139c56c43299272 0x3dc0f480f9027e 0xca6194894c81f3 0xd5c19fc22304c9)))))) (q (q (q (q (q (w 0x1c194834791f2 0x1c941014329929a 0x252c4928d2f129e 0x27ea101c007127e) (w 0x1efc4b78cdd0046 0x1e0c3c084e906e2 0xed456c84a117ca 0x303c09f8ca90776)) (q (w 0xcc18182030047 0x3dc0f489111286 0x229c06d8203927e 0x167c24540db9126) (w 0x7a44a580330d0e 0x2494449893901ee 0x1ec23e80c886a3 0xd2c10780991dd2))) (q (q (w 0x1472982c90586 0xf241f28c0d18d2 0xd444a781a1118a 0x80c47c871301b6) (w 0x24fc45389391126 0x2664a680070652 0x1f8a06dc5bb01c1 0x34bc4a740e18d16)) (q (w 0x252c49f833701b6 0x118c0418b7a81b7 0x2c3c6c8852b1696 0x15fc06d88f90e26) (w 0x1c277856d1a16 0xcc181802281b7 0x3dc0f489111286 0x1ec0644023927e)))) (q (q (q (w 0x1ac4161820f090e 0x118c67680051ca6 0x3d940d088c507ca 0x8c47c8351129e) (w 0x24fc06d892508c2 0x26445389391126 0xcfc47c4005800e 0x8e241894f0646)) (q (w 0x1cfc07c84431279 0x1ee48889430066 0xdc4417858d0f65 0x12843c58bef09ce) (w 0xe841dd83b515b2 0x253c607813f0876 0x250c019830300f6 0x3dc0f4894b1222))) (q (q (w 0x249423083470e1e 0x229c49c80050046 0x253400380991126 0x252c697893e800b) (w 0x8e49c8d31129e 0x1742e086851a2d 0x315c2ec843301e2 0x253c2c1894b0046)) (q (w 0x23e2011c9391a62 0x852011c0230ca6 0x24940cd83d71286 0x224c49c80050046) (w 0x264c59c893e80f7 0x330c41182230dbe 0x1cfc2cf8bc5053a 0x77c07f894b0066))))) (q (q (q (q (w 0xd5c35a409991f2 0x23e43898099129e 0xe34011892500f6 0x1c00289391126) (w 0x37ec1fd4005929a 0xbe4036840f0cde 0x20e415b83688047 0x1e043c387bf12de)) (q (w 0x2b62036c3030f06 0xed41b8896f0dba 0x12843c086410776 0x32a449e892512e6) (w 0x112c5c38c1d027e 0x253c38587251196 0x24444a18033064a 0xc0c45380f703d2))) (q (q (w 0x3f0a03dc94d000e 0x17f417a824b078e 0xbe427084df0112 0x2de41078099800e) (w 0x23e44a680db800e 0x224c49c893f00f6 0x1bc015407b800a 0x198c5bc826d041e)) (q (w 0x1c26982f904a6 0xac14888f88057 0x224c45380f71272 0x1403d812d129e) (w 0xe84606402b929a 0x77c1488973129e 0x2b6c492407b827e 0x1ea07cc0e701fe)))) (q (q (q (w 0x1401580f91d2a 0x117a03dc8931272 0x140c1168b4b05e6 0x6d40d88a07054a) (w 0xf1c52d86770366 0x23e43898b7907de 0x1417c838d00f6 0x22002c0070056)) (q (w 0x22015c5810ade 0x4dc64c82bd0b02 0x10b4294407b800e 0x18d4041841908ca) (w 0x16002894c81f3 0x3dc10f81b9129d 0x74589412d9126 0xdb42a582490f06))) (q (q (w 0x4b44a6413781ee 0x250c0198137124a 0x252c44981f51222 0x87c0dd894e825b) (w 0x144a689010b06 0x249407f8cf2826f 0xcc09688a7026e 0x14480889303ea)) (q (w 0x87c4a6412d9272 0x6865608137929e 0x7440687710f89 0x2d8c16d82d70082) (w 0x12dc1f182a102ea 0x30c42eb87d90f06 0x6844928a930a96 0x250c019836d01ee)))))))) (q (q (q (q (q (q (w 0x252c44981f51222 0x6c6329894c8343 0x4f20dac3b31811 0x7d461885d717f6) (w 0x2be41858174827b 0x1f843c58771137a 0x3fc09e882f104a 0x68445381b1124a)) (q (w 0xcc4a5812d11f2 0x24040fa89111286 0x4b649c8893000a 0x12a09ec9551201) (w 0x197a025c44b07f6 0x20bc4a685d10b1a 0x68600380330f16 0x26120d8c0330c89))) (q (q (w 0x4d40328c371846 0x253c0d082a102ea 0x3dc48081f51582 0x4f609e88f90e26) (w 0x743b881c70f89 0x5d440682ab0082 0xc6c70083e315f2 0x175c3ec87830922)) (q (w 0x2494549854b0ba2 0x24444a18033027a 0x3dc480836d03ea 0x6c4480401d89c2) (w 0x44c52181908083 0x31bc5a5845f0a62 0x3e402088f90e26 0x229c277807b129e)))) (q (q (q (w 0x253a020c007003a 0x3fc4a68259036a 0x7d40198041124a 0x4b400e88a71202) (w 0x1600289391126 0x2200ec90104f6 0xa12020c53314f6 0x1c524407b800e)) (q (w 0x44e0038ba481f3 0x28ba096c007154d 0x1c432413d800e 0x68600388788323) (w 0x2c3a0d8c0071911 0x1c66641b5800e 0x6ee0038a9e8373 0xf1a0e3c007176d))) (q (q (w 0x1c3d14203800e 0x88e00385f2842b 0x2c82124c0071d01 0x1c0a54285800e) (w 0xa46003889c8297 0x25da14ec0071385 0x1c17842a5800e 0x20600380808557)) (q (w 0x2fe215bc0070ea1 0x1c53e42bd800e 0xbc60038b4e8587 0xfc217ac0071131) (w 0x1c21c430b800e 0x64e00381928647 0x2862192c0070889 0x1c01c4329800e))))) (q (q (q (q (w 0xcfe00385b68073 0x1cc21a3c0070ad1 0x1c1174351800e 0xd4e0038382845f) (w 0x19421abc0070de1 0x1c314435b800e 0xdc6003864686d3 0x1cba02ac00700a9)) (q (w 0x1c10c4379800e 0xc4e00383128433 0x100a1aec00706b9 0x1c31e437b800e) (w 0xe0e00386548703 0x224a003c00707a9 0x229c1b681e70256 0x2921c7c303003a))) (q (q (w 0xec22b860b09ba 0x173c041841b046a 0x2ac437c8c6c8077 0x1c4c5a5804104f2) (w 0x23e2052c005003a 0xec0524279871e 0x140b1812f0b9e 0x141c20487928077)) (q (w 0x1efc4de8fd306e6 0x16b437086e71326 0x313c3eb87d90b4a 0xecc6e688a10a6a) (w 0x250c01980a581fe 0x58c49288931222 0x229c1b681e7000a 0xec49e894b003a)))) (q (q (q (w 0xd140cb403b84f2 0x117c176822d0112 0x3b8407c820d0a66 0xa0451f8b751996) (w 0xec4a785b50f22 0x1400e83d704f2 0x3a440da80d48077 0x64c24040d5888e)) (q (w 0x35417d820c825f 0xec26d84e1067a 0x2534002801d07ae 0x3c94110876a8077) (w 0x1e243eb8aed02d6 0x1f243e7896f0f7e 0x23e4181869d027e 0x95a0c9c89301fe))) (q (q (w 0x115c30587dd096a 0x20c20d823507c2 0x3b84440845f05ba 0x1a1c1008aad1996) (w 0xaac356819d127e 0xecc1cf85cf0326 0x253c0b189251296 0x1401d857d01ae)) (q (w 0x16b4070422d803a 0x20fc34385e9044e 0x18bc2ec87cd127e 0x146447c81930d3a) (w 0xdac07f83b30a6a 0x140b18925014a 0xcc4a189111126 0x17d428340a5803a)))))) (q (q (q (q (w 0x1efc4de885515da 0x1b8436f87d90fba 0x220416e89e907c2 0x24fc3438201155a) (w 0x3fc019862f0bb2 0x224c0028163124a 0x30fa0c9c01d0076 0x1a1c31886c5184e)) (q (w 0x24fc219897e844f 0x1f7441c8855044e 0x117c16e83e10fae 0x2ab46658ee11102) (w 0x10cc12985c0844f 0x8043428687127e 0x24f40528193044e 0x253c1cf83b3045a))) (q (q (w 0x1400e857d01ae 0x764a6894b0076 0xec002857d0559 0x117a002c94d003a) (w 0x13bc0068f19125a 0x181a006c08b124a 0x14c40c1806b0cfa 0x1c4c0ae834d080e)) (q (w 0x23e477881610a0e 0x2ce45ff83a10dbe 0x16e449f86871462 0x22c2cf800d0b9e) (w 0x208c4c98825137a 0x1a1c5ff8044803b 0xefc50e403b9326 0x99422988f9080e)))) (q (q (q (w 0xec49f84330bb2 0x264c42a801d127a 0x20a441589bd12be 0xcc2e988251046) (w 0x142cf800d1286 0x61c0178176803b 0x81417b8c41019e 0x22c25a84bf1102)) (q (w 0x104c2bd8804805f 0xee2e782c30012 0x118460d838b1b85 0x1c2c5f78db70a82) (w 0x2b340cb40458e4a 0x1a141208b0d07d2 0x61421186130c2e 0x34082808b0a62))) (q (q (w 0x20bc3b8870b000a 0x1ae41188390606 0xc9c04682c90e85 0x15041b18113161a) (w 0x113c23d84cd0e7a 0x5dc29384150abe 0x261438580050116 0x14941de8aea814b)) (q (w 0x41418180a500d6 0x17a44a58631001a 0x22c279803b127a 0x26140028165127e) (w 0x1dc82f0ee2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,136353871495221),(3,1108003720128815257),(4,14631420108),(5,12953264180),(6,1117010918041133140),(7,139103322218702),(8,139103321989175),(9,9335137992517187502295),(10,100609676443681),(11,16644874453),(13,1261025489527685125),(14,41210429065280419897489771921311793172),(16,32039855012066195602448405),(17,9335169526511141822657),(18,124521868339641412000743429),(19,139104865755329),(21,121510330744989),(22,108312164221061),(23,74961333785337552245104721),(25,14429167669),(28,990909028292042804),(29,480521076366794475130869313533359082086429),(32,1108009217821343894),(33,28412966787176825094217735),(34,42374274409554657678177744181020598428),(35,572010483352567861),(36,16979255381),(37,9408979024653212901589),(38,1139537709519003701),(39,32039153918684608174850087),(40,7674638256168252833927),(42,8560127016499953066036),(43,16175112405),(45,13825794191),(48,8560325187529149284488),(49,4990044759108075236537775745466503),(54,67131713458705688051124431552608706580),(55,9731907719),(56,113812608000135),(57,10268852361),(58,9076766458802043297844),(59,1122439),(60,22655829106623151743419654751734171223064047968309),(61,12483674284),(62,1148549861475549332),(63,10268778629),(64,116008745582729),(65,1122437),(66,10268844169),(67,1117010917370077337),(68,1187977),(69,1253513),(70,12953460911),(76,1139543209829392529),(77,314470926044064373018454523936),(78,12987016787981905813536),(80,21103786607845174016140741836808831008),(81,9335137999664482746544),(85,1148550411634532505),(86,2576145825246059586599376894042144),(87,47522051017484428944849675546773340177),(90,4422080338314117699579800034803847),(92,8781519478279179124878),(93,90170222338100),(99,7047444454062500708488),(101,139654621479094),(104,3468280650071422443539),(105,1139540462862303411),(106,9335137996365679485104),(108,2040054),(109,76473450430181254989316248),(110,314466089639638480372145266710),(111,139654621478967),(112,3991987216445864941503620972782266136431878188),(113,16980295892),(114,344406966280476911413578995436773035221045),(116,17614157431096058850378155918396276740),(118,17614360242809067532637432951517421589),(120,990909026547056753),(121,240180014953576495066407682068),(122,2150098845719558013830939430526982),(124,140200551833772),(129,1540284404982276118),(131,16107888752),(132,267915721892509537641663233690957889401138943075958788),(134,84122639949876),(136,86321663205428),(137,139101174472878),(138,117107988783156),(140,86321931657268),(142,84122639835188),(143,959350843269857414),(144,117108257234996),(145,86321663090740),(146,391848905400557597),(147,117108525670452),(148,117107988668468),(149,2398346975799809409049),(150,139100905914420),(151,626467785988668796629268725968),(152,1117016417075994777),(153,1441255793130741785),(155,1117024663413366910),(157,631423777828923336450127618198),(158,1139531664621707438),(162,4259929638372505564529667108835480893705797676),(165,1139531663682142260),(167,6936768491017625411609),(169,1108009217821393103),(170,9076662876009137332276),(172,100615582834820),(177,15101255893),(178,1148549861878718617),(184,93097618525725993520513029),(187,1117010915356762244),(188,68916926115772027462951048),(189,1044961022799028276),(191,117112150016204),(199,14093884491595690663991),(200,1139534415078260870),(203,96768164659336),(204,8227819849764820983828),(206,130857387729111),(208,887309742174822532),(209,11806335077677747380245),(210,12839366271999003828257),(211,1117019165720191081),(214,5030569942169491067630837442191389),(215,9372062935482716561437),(216,959364588843016244),(218,119861197504711),(220,1040453574142902404),(221,9408965508355497320620),(222,2292174755704676234238833057022001),(223,1071984270166843558),(224,1396146124611698715),(225,123160269340877),(227,9335183005420361007156),(230,626470506366942364320038092964),(233,96718751479049958212427805),(234,47189744013587044282383003896950980625),(237,124826276857168573766492182),(240,628948496826069939479667482644),(243,1116978479695929377),(245,106115490046127),(246,106389641527148872808505361),(249,14093884491596093177907),(251,4169401060404111065105),(257,106115691372716),(260,1013427027100229785),(261,5172640914600990418672844781559833),(266,1148557009375518913),(267,17614339990118186069326309215617474566),(268,1107991623890296884),(269,70126220901799928511389849),(270,15033172055),(271,1148557009308278997),(273,1148557008704118973),(274,34156213151735781605679149),(276,8377167518912596803964546518016053),(277,11611185204),(279,1148550411500314817),(280,103364361756724),(281,15369281588),(283,42374274424412960685503253092146315317),(284,72543998654944558195810356),(285,846835615589746799793427546137),(286,38387896287281850947977286),(287,1026915284114505781),(291,32038674285319895036256262),(292,1139543211641258141),(293,12282355879),(294,11745419399),(295,1139547059462455484),(296,12282290311),(297,15503646887),(298,15503515783),(300,1148557009375387805),(302,553996086655246361),(303,9372085506265264292013),(304,1035927981531652230),(305,2576106205723566224386490624090137),(307,15637815461),(308,122060220342407),(309,138001326964788),(310,127555161342116),(311,1044931881714614408),(312,127554490237064),(313,127555161342088),(314,127555161325704),(315,707149264204234897),(317,16644841665),(319,9335178533160573436076),(320,140203236532439),(321,1139516820543406132),(322,9408979020801432281245),(323,86441664509200697686990870),(324,118208238690457),(327,1000352270494138392211066683424),(328,1139543211641413806),(329,111225344864159680141066285),(330,9372031484513433788581),(334,66498779216022859259379844),(336,10330469431197724491796),(337,130302598029444),(338,1139543211641258036),(340,14647012062338903752708),(344,140202431144086),(346,13577312602188096593959),(347,1148557009710989532),(348,886461786031288140784654999584),(349,118209782014004),(350,959380530352267398),(351,8560325178182092259462),(355,68915265746658213221138485),(358,9408979020254092648601),(359,132504104517768),(362,3579082729298288107545),(364,1148550411634614448),(368,8855180337290299998354),(369,11879702673),(370,16174686383),(371,477902587829124472164515381380),(372,77078319244919384315232309),(373,12953460909),(374,11879686289),(375,16174686381),(376,9076694401206528942132),(377,1107986125593690247),(378,1148550411634614465),(379,12953460881),(380,16174817457),(381,16174686353),(382,76775866352537745550262422),(383,8194407950801318875095517702299680),(387,15385134050510213914643),(389,1139543209829449888),(390,12282388532),(391,12550823988),(392,12013690932),(393,140200014872726),(394,100617327681673),(395,337599989328671795705516638436022028574740),(396,16644841536),(397,56497869158019043824793587025449263124),(400,1866130252360779871084523250941964),(401,1139543212245393460),(402,626470506219318860588716105780),(404,118210855846020),(405,103914923008052),(406,103366039732276),(407,103366039601204),(408,97867541938228),(409,846774597487591476),(410,103365100077108),(412,11437445232199360462895),(415,77077581258062846158569625),(417,70126110221336580933607556),(419,77077913367027761674879129),(420,104465886920854),(424,9408979023553701191732),(425,77077913376017366998450228),(426,1396149423549374486),(427,72846340889406145347920008),(429,7047507517102942773384),(430,77078356160951922378596404),(436,8523422688884007436341),(440,16174760113),(442,32038784983802034472189980),(443,1139543209829204020),(444,9408979020803177193661),(445,77078356160951921506205748),(446,842263300809064500),(447,139100906020916),(448,9408979020803177168948),(449,9408979020804116897844),(450,106115556941876),(451,77078356133923174768345140),(452,139100503253044),(456,139100905906228),(457,139100905775156),(460,5172640919135090053105432797823128),(461,9408969986661927780404),(463,136349642924065),(467,14905541226988472623148),(475,1720444884026351671),(476,881489780646695517812570234948),(486,3136239259495443111965),(488,123709285892160),(489,15101280465),(495,1044958823239434373),(505,1261055728781828116),(506,968387732492722311),(508,77078356160944772532568116),(509,1139547059999383758),(511,125906363514932),(512,9408911461862038290630),(514,1945624865395105817),(518,1459212463857246217),(519,16175145189),(526,125906699345972),(527,1144053407936053374),(528,1026937276964839556),(532,3837386685925652897799),(533,67128589915629615827394634609185783828),(544,9076662876008936013876),(545,9372026980363983839438),(548,13208422760010325221414),(549,1148557009375387855),(552,249),(557,15053020595190753755202),(559,9798992004),(560,1008927826794635420),(563,77078319244940828349309135),(564,1139543212245393596),(565,778587062603543563924094323620244463963240719766211731476),(567,1139534415145738326),(570,2576145825245948775514051426123793),(578,1148557006959288372),(580,136353803935839),(583,10367642179909597126688),(588,139098758209588),(590,886471457437845056170932953120),(594,9372026980363983839378),(599,3137823),(600,9335137996365947699364),(601,13208377720165559361615),(609,277330608654923736974124138512),(610,38387896201690913408499734),(617,16175145191),(624,1974505),(626,9371986444118107209878),(636,76473450452714647967096884),(637,9408979023553701093428),(644,11074052148),(650,1085497267937902644),(653,15238051037011849756759),(655,1148557007093506231),(656,29319919527919614054105110),(662,122060220711062),(665,123709488226454),(672,140200686117036),(673,16712016101),(674,14093884491595690663998),(675,9076667379610174193814),(681,436896997979660308),(687,130305886830728),(688,13023815693936053395461),(689,262471399174598936929398964252),(690,1139532216055480524),(691,140202833780896),(693,8560302682177610686609),(696,96766150369317),(697,1080989819751538841),(700,144296839210550977012521007721243650236437),(706,1139542661952815261),(707,1441187618577842201),(708,127005405511704),(709,1139538264443338925),(711,3579078225696647258134),(712,886463600268612827217258004558),(714,34155954870289456265691158),(720,1540300897656692758),(721,1148550411634614491),(728,130307698565256),(732,127008962699417),(734,1139534415615606868),(738,1585388571379556377),(739,1148518522240204950),(743,1908965),(748,1908967),(750,1139542661415542932),(751,7140250064340820585500926894383129),(754,123707340333209),(758,15436906723),(759,1044961022799544372),(763,107598567378292548068614221),(764,911231467481445198121057140781),(765,7221231096757792477544315527307269),(767,138003139313814),(772,38387195225417763256680495),(775,8228216243504421150853),(776,8560325195777566638213),(778,1013427027301343385),(781,1148550411634622662),(782,1860069667755450433),(785,127554490237081),(787,3210026235790281318425),(789,9076766462650870865972),(795,824255499839086727),(801,136905372770519),(802,4685909894467978453017),(804,129359748680723983330164806),(805,1117014767808667798),(806,132505111412889),(807,1044958821762605192),(811,87971199090821),(812,279807395833728110513388732462),(813,1585329197751590944),(814,140204712886445),(816,1139542110049198132),(817,1085494516071661704),(818,968391031631585332),(824,71947041400341170785480792323603529750),(825,132505447014553),(829,1085495065156059188),(831,1044925282630639655),(832,623994323909329235073576706212),(837,108203030288100962167349295),(853,2398346975800010735636),(855,123705595469876),(857,13245334262553636167702),(860,130857454854279),(861,21103786620222760761853058180589027350),(864,111225344864161882050142253),(868,869281050014056581),(869,959367336212602932),(870,72846340961487382174638257),(871,8265006121922510110868),(874,72845344589564887233036424),(881,127008022913177),(882,8117414155484079988869),(884,1878068121400131634),(890,1022603457747123634779745738814),(896,127554490007589),(897,959367336682528904),(899,11437661439067005837362),(906,1139516820409344160),(907,2576138386119663353243921593606166),(909,9076843019995104592008),(910,123159530176599),(917,1148557008301170740),(918,1108013063964115079),(934,963870386554085509),(938,132504104657031),(942,1787965337157812228),(944,1751958533056086060),(945,1823994134176776196),(946,1842008532686258180),(947,111225344864159682557124625),(948,1769972931565568044),(950,12655038443398636167190),(951,3514653),(952,3547445),(954,2435051291319650533380),(955,435580207154399965940830382033066233430045),(956,9998612718994336612418),(957,3481873),(958,127556302176401),(959,12987079838376621506589),(962,3449113),(964,3514649),(965,3547417),(969,262470492037476332793191841836),(970,3547421),(971,3383583),(973,3514655),(974,3547423),(979,15089819494548301324294),(981,14942340130748496445506),(982,1783483730447679532),(983,3219805),(984,1819512527466643500),(986,3252549),(989,11252991316006586122306),(991,3416373),(992,2793793),(995,117111746961556),(1000,3547447),(1001,117111747141780),(1002,122060220711091),(1008,3547457),(1010,139102919499972),(1012,3318087),(1014,1753174),(1018,1148557007965921332),(1019,14610298737421724516418),(1021,9335160511064878801074),(1022,1139528367697477686),(1023,127008492937426),(1028,14905446628856040898589),(1029,3514709),(1031,15237582613719651172374),(1033,3449175),(1034,111225344864159682825822285),(1035,3514711),(1040,38387896201692564689485856),(1045,3514721),(1046,262471399174598938578800623644),(1049,1661881595122647120),(1051,1139542662422683861),(1052,3383655),(1054,3449191),(1058,1139548711078764750),(1061,4685909893919564873760),(1065,279807698323500494243930701892),(1066,3481969),(1071,1080982120351137945),(1073,1085494518890045575),(1076,968374536339898420),(1077,136354073264332),(1085,1116993323170717828),(1089,5608481308422950846488),(1092,232759023736076107084845989908),(1094,1139543211977121997),(1099,232759023736076107085114449942),(1104,38386863053417298377515028),(1108,14647097636781151133702),(1112,1860039978256965687),(1119,3468379734762796032020),(1120,9335178533160573698252),(1121,139650796011693),(1126,9335178533160573698257),(1128,9335083931169112621080),(1129,67),(1130,9335133490567028842644),(1136,2039920),(1140,8560316187477793742984),(1155,139654620438583),(1158,139650191073343),(1161,136349240836228),(1166,14227914836),(1169,131955623329879),(1184,131956026753228),(1186,4685968444013389955127),(1193,12618036870511105556559),(1195,14093884491596093382721),(1197,1720444882952806462),(1199,3416421),(1201,28412966809682178847457288),(1206,3383639),(1207,3383607),(1212,84628386433217747979804692),(1213,14093884496544566927422),(1216,70126220901775185808523398),(1217,13023973324872827199510),(1218,1148554259388358860),(1219,138003474981012),(1222,1860034479021023285),(1225,3383679),(1227,84627943612266493228793864),(1232,140204712886460),(1233,990909030103982132),(1236,1044949475913834641),(1237,1824030971037630470),(1239,11806208974138261053457),(1240,1022593785491953435013056020567),(1243,7932847631706153353351),(1244,14093884491596093415511),(1246,3416405),(1250,38387453493361539474243616),(1253,1044962121035686024),(1254,139101174472756),(1262,140204713017532),(1264,14093884496543291547703),(1266,38386973832963681350451225),(1268,38387896273750158727315488),(1269,1139547060267884750),(1270,2040049),(1271,135802303709236),(1273,123709353992340),(1274,84628017354219986402648089),(1279,15089733919008555704326),(1280,117108257243269),(1281,1116976830227316788),(1284,314470925933212746498435309600),(1285,2040023),(1287,2039991),(1288,103364630306868),(1289,117110606028852),(1293,1139548159443738676),(1294,7748722306208515335563014614532116),(1296,120960709206164),(1302,1139548159443443764),(1304,14093884491596093440062),(1306,2292174748148151892795913272614918),(1307,127557107761288),(1313,117111746961555),(1317,29319587432472646057697300),(1318,17114800360),(1322,1031448024155627655),(1323,1720444883154198590),(1325,1139543211641413805),(1330,1148557008301629628),(1335,111225344855152483302383633),(1336,1966192),(1344,120410818715796),(1345,12618036868861837647879),(1349,15237582613718174720022),(1354,1540282755445891091),(1357,1148557009711120606),(1358,2576145825245948874594892160344089),(1365,959381083127947397),(1367,120960574447668),(1369,1139543211641364532),(1370,11806488200064608370720),(1371,314473646274736963220564008998),(1374,4686022487209253724189),(1376,572010483352510493),(1378,1139511321575858228),(1380,4685968438514355142688),(1381,4219246330294658315468693994274948),(1383,2064633),(1387,1148557006153900205),(1390,16711950549),(1392,103366375276596),(1394,1950128462002356249),(1395,1148557009710866622),(1403,38386863053417298511839264),(1405,314470019017608721424500105241),(1407,8855446084306689687696),(1411,19647332181193240051105812),(1412,1396151622304055321),(1413,1139542662422692059),(1416,2576106208444534829790038247866390),(1420,18135842874288826065534996),(1421,29319919505397767626555414),(1423,9224480046622218576019),(1425,1396151622304178214),(1426,96718235024267886302036000),(1431,1720444884831887425),(1434,7822122132367738052740),(1435,11843381704155617222678),(1436,14093884496544566927454),(1439,139650863194285),(1440,13134590746619634556996),(1442,127008694296791),(1445,1117010917370028164),(1451,77078356133923176916361426),(1453,91819959591047),(1462,1585336894332993561),(1465,4685968444562810036279),(1467,96718751551107551914565649),(1470,139653010940109),(1472,1139540462795194525),(1474,103363288014900),(1480,124807187562548),(1481,124805576818740),(1482,712789),(1483,968391031027605556),(1491,1040432131183157383),(1493,1144019871287713966),(1494,118209782268051),(1496,1107986125392363572),(1497,1445725306757038142),(1500,13208364209916567396390),(1501,1080950232232017972),(1503,117659959222405),(1504,314470925933311831188466696224),(1510,123709353599109),(1511,1085494518889906311),(1512,38387564200851427920691238),(1513,38387564200851427920756801),(1514,7933050311282242281606),(1515,16644120592),(1519,103366039478324),(1521,1044962121102794887),(1523,123709353599121),(1525,9335165022361691324468),(1527,1148557009710989502),(1528,139104865665236),(1533,1585320401255964704),(1534,1396149973036507155),(1548,9408979024651467866300),(1551,76473782543651419736154322),(1552,9408979024651468054580),(1555,886440029462144621684131168357),(1556,14094708658021262041135),(1557,252),(1558,1013430326977044532),(1559,7637744768020833730696),(1560,12987016787981436035104),(1565,72544109479557728331432071),(1566,1139516820878950452),(1568,106113140965521),(1571,103364361871412),(1573,1035932929870848134),(1574,47525620721578902731620967879788380178),(1580,38386973855493774584840214),(1585,1148557009375166637),(1586,1080982118807576628),(1592,9408956502805040504967),(1594,1139547059999326365),(1596,132506252222617),(1598,1085494518219407493),(1599,1044962121573073032),(1600,1085494518219407496),(1601,136355616866513),(1605,74357129229057802105979026),(1606,139102516387892),(1609,1616826354777866278),(1611,38386973864499874327928857),(1613,29319587351400703724855321),(1614,12986944723789791100945),(1615,4685909891720206098454),(1618,123159665344608),(1619,959372834509135924),(1622,19647332235249081641074710),(1624,118211795263540),(1627,8560316187477793636484),(1630,1044957722989609096),(1633,29319919527918515347783700),(1634,1080995317645164735),(1635,572017632325673008),(1640,3210026235790281293856),(1641,3468280650073100206105),(1642,1148554259522642124),(1643,1396151622304153625),(1644,10551960984264655446030),(1647,122060220457095),(1649,1261043633482833928),(1650,140202431144134),(1653,4685968436315331944470),(1658,9335178524913900683425),(1659,1139548160853319900),(1665,9408979010356273111092),(1666,29319919527919614859411478),(1670,574473094822490829554969542788),(1671,11363577191111229612061),(1674,572010484359159833),(1676,16712122597),(1677,123709353599123),(1678,14093884491596093464641),(1680,7637744759774295195784),(1684,8892375593003582357679),(1685,139102516387973),(1686,1108003720128938134),(1688,1148557007496159389),(1691,272378244514564324466885181462),(1699,13134590746619634556964),(1705,3579051193653321211926),(1706,887312490618208308),(1708,10330613566177009647636),(1710,1040449725718012039),(1711,12544222866020157857817),(1713,1585336895406874641),(1714,968358592548855860),(1716,132506252460252),(1718,990910129816936500),(1723,1071984270166999255),(1724,139102919041076),(1727,954848892909838389),(1728,135802303840308),(1733,1139511321576022068),(1734,9372053975568166846516),(1735,62871263855893024783581320),(1736,1108003719927685270),(1744,959370086669557812),(1745,116009483796532),(1747,11806425167262682431505),(1748,1441205211435032624),(1752,9335137996365948010660),(1756,139102651064525),(1757,12987016787982039588881),(1758,1139527817807241369),(1759,1139528917520195737),(1762,138003609215111),(1766,1441221704109490201),(1767,1441187618913443865),(1772,262474421489161483201370275844),(1773,140201759989950),(1783,127008022667411),(1788,1148550411701575856),(1791,1044962121103302792),(1793,1004416529646256264),(1800,1085495068646211720),(1812,16711983287),(1813,136349240860804),(1817,1044962118283944007),(1820,1040435979809603750),(1821,125359158239381),(1824,1148550411634393254),(1826,1008928926910300366),(1831,999917328065290393),(1846,139104932864213),(1854,131957302001805),(1860,626473226597592421681140826272),(1866,1139543210634780829),(1870,11363649242107861958661),(1872,9224480048822248685746),(1876,1144046262788169905),(1886,122060220211335),(1891,1585320401457225760),(1895,8276094660117651752209828521984032),(1896,12876304794493026664514),(1918,120960574496901),(1923,87971199082632),(1925,16711983319),(1926,2040037),(1933,968374535937269896),(1943,11806353092076257017881),(1947,38387453493357689371549721),(1952,15089828501747556081668),(1957,435579043897361968613270922097335309008913),(1966,9076667379610442629270),(1970,1148557008100139191),(1989,1112516666678870180),(1990,13134550211474074664996),(2012,3579060210200840937497),(2014,1932095923027591238),(2036,1116978479696093205),(2040,136354475008087),(2042,12987016787981905371153),(2044,631422266376500917382956843142),(2057,1116992771669549141),(2058,4169401061503622692881),(2060,314470018906806646047871598609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720997 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c0ae83c90275 0x23e401d85d280d7 0x1142c685bb00d6 0xbc00e894f02ca) (w 0x76400684fd020a 0x24e44a588a70066 0x764a680051202 0xdb411487d703a5)) (q (w 0x24fc4a581a7026e 0x249408286aa805f 0xbe1b681ef005e 0x32201dc5bb0c95) (w 0x21ac05e809f09aa 0x9f410982ed0076 0x2b044a783130562 0x217c00381831afe))) (q (q (w 0x57438983d70116 0x24e400e802f11f2 0x6ba003c005114e 0x74003800502ca) (w 0x2402003c8a71272 0x249200ec0050262 0x741b68163079a 0xc5a017c8a7000e)) (q (w 0x6644f585e103a2 0x116082894d000a 0x1144a782cd1299 0x14cc00e8163124a) (w 0x140ae804109a2 0x1c01788f90e26 0xd41734007914e 0xfdc0be81970226)))) (q (q (q (w 0x81404287150616 0xc4063401d85f2 0xfdc0bb81970226 0x21400e87150616) (w 0x150200ec2f9040a 0xbe1bc83ef18c6 0x6ba018c3fb14b5 0x253445380070096)) (q (w 0xbbc04f86d4806b 0x57478d83130426 0x1164f580e48083 0x35fc3d882a704c1) (w 0x5240c581830ec6 0x2bc0d48135029a 0x24c04787970ede 0xc843de87c30122))) (q (q (w 0x312a035c303064e 0x11a41f7823f0006 0x414440806b06c6 0x3400e825f09fa) (w 0xcc47c83bf129a 0x88413989431222 0x1c27082f904ea 0x253c2cf88a703b2)) (q (w 0x151a006c0050116 0x574389824b052a 0xbe41398275001a 0x14045800709c2) (w 0xc6388342801b 0xcfc01782e904c2 0x22c139800d045e 0x1400384e105f2))))) (q (q (q (q (w 0x229a006c9391202 0x23c16f401d835e 0x1da43d687b90eba 0x62412283d9051a) (w 0xdb40e083ab0316 0x6a40d583030672 0x1efc4b7876f0fb2 0x41468787bd0f86)) (q (w 0x24440198035124a 0xdb400386b71286 0x21aa017c8a703de 0xec158805b0082) (w 0xbc47c815d06ae 0x1400384e10116 0x3400e83d7127e 0x9544c0400d9272))) (q (q (w 0xbe4045827504e6 0x1c00689010c72 0x229c4a78ac1000a 0x320c10d401d9272) (w 0x186c7208ce50df2 0x3431c8433003a 0x1a006c005000e 0x76006800518f2)) (q (w 0x6b42998045000d 0x58c49288a7000a 0x74480894d001a 0x1c0028347129e) (w 0x244a00ec00d02c6 0x746f7886318fa 0x14003800d09b6 0x7942cf80ac800f)))) (q (q (q (w 0x6040858072801b 0x1cc364401d830a 0x7ec00e815702ee 0x764808005000e) (w 0x20f403c85911279 0x21bc25b86bd0fd2 0x34740068cc705fe 0x24940f2859f008e)) (q (w 0x21c47c894d1b7e 0x144a180330a32 0x253c00e8687000e 0x1d92006c94b1272) (w 0x30c060845b0032 0x9140a481c50b26 0x2c8c19d809d0ba6 0x1f7c4b7877b1056))) (q (q (w 0x369c25f87d70fba 0xeac0f2830305ba 0x22040fc82888033 0xac4435846d0032) (w 0x250c48880330076 0x1c04388f9003a 0x31d44a64019800a 0x7e404a86e5185e)) (q (w 0x36a46d382d31102 0x32b44b783630fae 0x6409a81770676 0x23e418181e50756) (w 0x1c0458087003a 0x24fc006894b000a 0x19bc5c0400d9272 0x193465b8c830033)))))) (q (q (q (q (q (w 0x138408581170652 0x1932017cdbf0116 0xaa201ac4c7085a 0x12f47a54041829a) (w 0x260c54585d30fae 0x1162cf83ad03ca 0x287200cc0191279 0x1ef43e189931016)) (q (w 0x22a400c8e9d0816 0x14dc022814d0082 0xeb418189431222 0xd941b583630b3e) (w 0x1ce200cc94d008e 0x244c27b852f0dd6 0x170c22b8269082a 0x220400c8c8310d6))) (q (q (w 0x249447c803304ee 0x11c1b1802f1b7e 0x21c4a6803518ea 0x1384002808b000e) (w 0x3d2a00cc939129e 0x21d444084bd14ae 0x19c437285d30fae 0x4d40bb89831516)) (q (w 0x25343d68c750032 0x18241b1836b06ca 0x253c1d6859f008e 0x66c4a189110066) (w 0x21c0f288f90606 0x1401a8939000e 0x6412c894c8033 0xac44354019800e)))) (q (q (q (w 0x6400e402f8076 0xa22006c93f001a 0x14003800d03fa 0x662cf8b10801b) (w 0x5340a489ab196d 0x253400c82ff1b7e 0xcc2cf804703ca 0x12d400389431222)) (q (w 0x34219800508aa 0x2d141e94007875a 0x253c47c80071272 0x594371801d08aa) (w 0x142ec808b0b72 0x1e4a5800d0866 0x139425a81350031 0x253c47c890d03ca))) (q (q (w 0x1b8c00e80350c9a 0x1c21980330156 0x6649c8005001a 0x2d1443183df1225) (w 0x10cc00386390032 0x282c002800d1bde 0x1e044864e800b 0x3649f804d1299)) (q (w 0x24e200cc00501bd 0x1b44fa401d84f6 0x17ec7a0403381ee 0x26c43c0883102de) (w 0x1eac22d803311f2 0x7a407b85590aa2 0x24c42cb89431222 0x214a019c5e9000a))))) (q (q (q (q (w 0x158c416847708e6 0x1e2c409823a8077 0x26e4020c87510de 0x24c44a7894308b2) (w 0xcc01d4045800a 0x24c45ca89431222 0x25340138939000a 0x254a019c5e90d0e)) (q (w 0x8f432486df102e 0xca02dc597084a 0x9c49c805b008a 0x14498894f129a) (w 0x25345f88017127a 0x2fc449f81a7000a 0x24c4449894d009a 0x214a019c901000a))) (q (q (w 0x252a022c47308e2 0x3b442ae40338066 0x11623b804480d7 0x2e5429c859700d5) (w 0xdb407b842a80db 0xec3d5806b03de 0x1ebc400403b808a 0xf6c0f884c1034a)) (q (w 0xb5c15c82b51e5e 0xc145dc82470762 0x1f84374883d10aa 0x21b44378871084e) (w 0x14ec4dc823d10ea 0x1b454e803b0e42 0x17a40228225172a 0x1b7c7de403b8d0e)))) (q (q (q (w 0x10942d3823d0c92 0x69c00b893d0076 0x25340268bf1127e 0x1449889431222) (w 0x252c019894f1126 0x165c12e8b388067 0x253448080271272 0x9c49c89430082)) (q (w 0x14498894d1202 0x12ec41988148077 0x165c00b893d0076 0x224c48080271272) (w 0x1a1c5f881a70066 0x24c44a6804d127e 0xce4a7894b000a 0xee4498ae50809))) (q (q (w 0xecc5648a3517a1 0x2a74078803d073e 0xdb445385830b56 0x224c4a1803b06ca) (w 0x2fc400b893d044a 0x13449f894f0d0e 0x252c4a680051262 0x1424440338066)) (q (w 0x1400689308077 0x1065ca8924801b 0xd8c41785c51341 0x7a44bc8b190f16) (w 0x9c453893901ee 0x24044a68bf11a62 0x1449881470606 0x1ae4498033008b))))))) (q (q (q (q (q (q (w 0x147c00b8b0b0b7d 0x25345f880271eca 0x147c1fd40279202 0x14480894d004e) (w 0x104019806b11f2 0x24c2013c0051262 0xdb444b406b972a 0x2c946a3406d83ea)) (q (w 0x5bc18f831d0baa 0x1e2c4af86e91046 0x2064408896d0fc2 0x158c29e853b0206) (w 0x1b40fa85950bd2 0x1e2c3b8817080e7 0x13ac276882f1bb2 0x148468285d10dce))) (q (q (w 0x1dd2039c1f500e6 0x5cc00d8a9514de 0x109c3c5896d10aa 0x2c6c41788231052) (w 0x1cc33484bb1d8e 0x7d44a189110076 0x69c27e80051262 0x5c49e860d1296)) (q (w 0x1ce00289310282 0x340398fb91249 0x9c44980051262 0x141058930801b) (w 0x9c47c8893129a 0x1ce00689390066 0x24c444480e70bb9 0x5042c68237000a)))) (q (q (q (w 0xd8c1cf82b701f2 0x13453285750cba 0x9c1eb80051262 0x1c3400689391126) (w 0x1044a6803300e6 0x922006c0051262 0x9e1c6858303d6 0x144988045120d)) (q (w 0x9c06d40339126 0x23e4480894d17e2 0x142e4800d0066 0x35a200ec901003a) (w 0x3fc4013cbf10aea 0x163400680051262 0x5040364033929a 0x24c400e88a70066))) (q (q (w 0x782022c893000a 0x2fc4013888d19aa 0xdb4019800d000a 0x224c45380f7003a) (w 0x1164a680451272 0x123c416896d0b41 0xecc1f98c590f02 0x7d45ca81410aa6)) (q (w 0xe9c34a901880db 0x1a43ae87630f5a 0x250c0cd806c80e7 0x1449880451222) (w 0x23e2036c893003a 0xd8c1428889028e 0x7d4036894f1342 0xcc449801d001a))))) (q (q (q (q (w 0x25345f885831262 0x5aa036c045000a 0x21b43c5830700e6 0x1ce438f8b2f10ea) (w 0x22841b1836b06ca 0x7744a7803d0282 0x2f9c66a845f1102 0x9c4468bcd1a36)) (q (w 0x24f42f4806d1272 0x2fc42c1893f00ae 0x250c488894d009a 0x7400680051262) (w 0x9e02280331126 0x20bc4ff81031d9d 0x1e2c247842712da 0x1b60b989630f02))) (q (q (w 0x1e61ee89af074d 0x73a033c06700e5 0x2a0c01f88190f3a 0xdac1b280670eea) (w 0x5041d9804700da 0x250c488804d127e 0x9c07580fb0066 0x7d40028931129e)) (q (w 0x11e4a6801d1126 0x1e5c39087231899 0x5041d987d71042 0x22041b1878d00f2) (w 0x2f9c39c875d0ec6 0x250c4888191007a 0x15dc4c3819b1262 0x24e41cf894d124a)))) (q (q (q (w 0x74002894f008e 0x3ec07380450066 0x224c01380ff01d6 0xa1431388f88067) (w 0x24c42c189a106c6 0x11400e800d000a 0x224c01380ff124a 0x229a006c94d0066)) (q (w 0x158a00ecd3103b2 0x13ac0e587930316 0x25142fc82430f3a 0x21d425d883110a2) (w 0x16540ed868717a2 0x69c2f48a310136 0x2e544a18911127e 0x59a013c3bf18b2))) (q (q (w 0x8146208be31e0e 0x358c2ea8881096a 0x9c2ec880f1046 0x24c42cc8017127a) (w 0x2fc404583bf066e 0x38cc2914033929a 0xd044ad87470482 0x1164b7896d1326)) (q (w 0x11e04683eb0279 0x117c39a810f130d 0x9cc11f829f04aa 0x153477e80470b12) (w 0x814453888103da 0x2fc400b816903f6 0x24044a685990116 0x17640028931001a)))))) (q (q (q (q (q (w 0x9543808326808f 0x61c3a6891301ce 0x1ef441180471e0e 0x16644a585d9008a) (w 0xefc18183371262 0x11600680050116 0x7642718dbd114d 0x1a1c4a68027128a)) (q (w 0x24f44a58045127e 0x2fc44988599002e 0x9e0068005129a 0x88c4ee85b104fd) (w 0x2fba022c7250bb2 0x23041f386ef0386 0x11e39289a1183e 0x101c5a0866b0211))) (q (q (w 0xed457386ef0a26 0x3bc080898d0742 0x1e544af81d501ce 0xfec2e9882f104a) (w 0x220425f80470a9a 0x344a18911040a 0x34c445383030b92 0x12cc4b7894d17e2)) (q (w 0x20e434580051262 0x1364a5893d0bd2 0x307c466850b089d 0x376c1e5811280cf) (w 0xfec2bf81791d12 0x1d34489805f00ce 0x5c0c28f07030e 0x17e4a6872517e2)))) (q (q (q (w 0x22042a6882303d9 0x17c1028047009a 0x229c022893f034e 0x9c4a78d31003a) (w 0x5c4a585c9066e 0x2fc404589310b32 0x344808005129a 0x10640d08c40803b)) (q (w 0x12fc211844f1102 0x250c0508d37096a 0x24f42f488f90116 0xaf2013c687002e) (w 0x1bac37b884505e6 0x3bf439a887b053a 0x7b435f854d0cce 0x8144538881097e))) (q (q (w 0x2144411808b03f6 0x7442cc8026808b 0x9e04588f90e06 0x3d9428f8e45008d) (w 0x69c3818027129e 0x7447c8369127e 0x24c448085c90116 0x2fc400b800d1296)) (q (w 0x18a00ec005129a 0x2e9c21b825b0df6 0xa7443d810f1226 0x2802023c7111dfa) (w 0x13612f823f177e 0x198c3088295047d 0x22c2708275009a 0x8c00682f90e7e))))) (q (q (q (q (w 0x1360028bf11202 0x9d43088031047d 0x85404584e11bf2 0xbe4011804d129e) (w 0x145f88901001a 0x764a6801d0047 0xc4a018c2eb00f5 0x4d40a888f915ae)) (q (w 0x264c022404d929a 0x69c1d086871462 0xda41a4894b127e 0x244c47c82510eaa) (w 0x60c0c2810f02a2 0x16644a780171402 0x24c44a6804d17e2 0x340458135000a))) (q (q (w 0x7600e8901008b 0xda449f81a7004d 0x2fc400b893111f2 0x1140458005129a) (w 0xca013c901001a 0x114002888103c6 0x253c0138901001a 0x17416340339296)) (q (w 0x3c1c1f681671186 0x81417b8c410e9a 0x22c01383370066 0x252c00e83631202) (w 0x25345f88017001a 0x7b2013c94f000a 0xd0444087cf1056 0xfbc12082050742)))) (q (q (q (w 0x252c045819700be 0x26842a68d31114e 0x1c9413f8299053e 0x147c47c89dd002e) (w 0x24044a68bf1049e 0x147c47c830302a2 0x25345f88027049e 0x741b18901001a)) (q (w 0x8c01d80051262 0xc5438d401d929a 0x1c442698253069e 0x9e087811e8047) (w 0x160c08d8d2b0539 0x253445389250067 0x24c40458ac1172a 0x253c00e800d000a))) (q (q (w 0x334200cc01911f2 0x2fc42c189a106c6 0x494453894d1262 0xc0c00289310032) (w 0x740f2801d11f2 0xa7c14d80d28077 0xbb41288637069e 0x21ec14e8313004e)) (q (w 0x116045870d1dfa 0x136013850d00e1 0x6ec17680970191 0x2aac25484ab094e) (w 0x1324026818310f6 0x1c94045804507f6 0x1140198212808b 0xec4a6808b0e06)))))))) (q (q (q (q (q (q (q (w 0x172400e83d70032 0x144988041001a 0x7618c89388033 0x3aa413940338032) (w 0x494453403b88aa 0x1401988f91262 0x11600280ca8067 0x178c2f3847919a9)) (q (w 0x7f42bb8615008a 0x3400c89390066 0xce00289310082 0x11a022c6a7037d) (w 0x2f044a6893f0aea 0x81c44082dd03a2 0x21ec2e340478e06 0x2d5c77e86fd0cba))) (q (q (w 0x253c4a685730aea 0x824480836d008e 0x22c4a580051262 0x6449c85e5114e) (w 0x24c4020800d0066 0x2cfc11f4047800a 0x9c12886230692 0x24c45ca892500ae)) (q (w 0xb40c18c79000a 0x340458e110066 0x11c27080191272 0x1cb41778ff8804f) (w 0x8c013870d0626 0x19342708033000a 0x24e4006804709b6 0x106402040238032)))) (q (q (q (w 0x1384708802310f6 0x24c401980470116 0x6449c800d000a 0x362ba8bf0800b) (w 0x1e02002c4510009 0x74a00cc16f03b6 0x8e34383ad1766 0x9e3f280710011)) (q (w 0x117a016c4c90011 0x36c2019c08300ee 0x22023ccf70de6 0xa2c149404d89b2) (w 0x18e23788fe80bf 0x24ca033c24b0695 0x234018406380c6 0x1b620784b08063))) (q (q (w 0x1592009c5750025 0xf4448d40718afe 0x1e61e98c7e80e7 0x17442a680e71441) (w 0x1354016408382de 0x2f3c20c845e805b 0x21627080331c22 0x159c17d8a430419)) (q (w 0xb6404284670012 0x15c27085a305ea 0x129427b815280af 0x1e2042c70f0886) (w 0x1e65a2808b0bb2 0x12b41fa819d0841 0x35740dc82fd16fa 0x10cc387800302b6))))) (q (q (q (q (w 0x23e046807a810f 0x11a048c809051d 0x11e0028233081e 0x8cc20b8f8b01b1) (w 0x5e00b80050a86 0x329a049cb910c09 0x12d45254095800a 0x434051888f1106)) (q (w 0x154136845f0cc2 0xdfc073803705ca 0x2e445c98407025a 0x5c3378db10a2a) (w 0xde002840f0466 0x15622f807f057d 0x2bfa01bc0371855 0x337c22a8a37018a))) (q (q (w 0x15413a827100c2 0x16e42e7808b18ca 0x172400282330176 0x224c3f6803700c3) (w 0x1419188d0806f 0x2c47f407f9856 0x18204bc0051122 0x18601b809700fe)) (q (w 0x117c03d824d04e1 0xc3c2c5817b0066 0x27341968b910622 0x1411985cf1856) (w 0xde03080371116 0xde01b80170081 0x9d414b85b10125 0x117a030c0050466)))) (q (q (q (w 0x141c28a11170a 0x9d4030808e80ff 0x8e41968077061e 0x142e78233070a) (w 0x19bc1c981cc80c3 0x103c119854d129a 0x1dc03f408f800a 0x103c11982f904ea)) (q (w 0x19144a7407f800a 0x2e544a689310706 0x2494047807f1202 0xdc002894b002e) (w 0x155c322407f91f2 0x24c2047c017124a 0x24945ca894d0706 0x23c4a78005002e))) (q (q (w 0x14191408f9296 0x23c480894b129a 0xdc47c807f114e 0x357c3e0877680ff) (w 0x1dd42b0801f1862 0xa840ba81390286 0x1dda00fc55703ea 0x1e2c3ef882f1862)) (q (w 0x7e0fa801f0f12 0x17bc5c889cd1299 0x20944de8d5f080e 0x1df42ab88811fea) (w 0x5c4928061114e 0x142e782330d6e 0x9045eb826e80c3 0x2c1c07982d305ba)))))) (q (q (q (q (q (w 0x23e0fa813f0756 0x20ac01e865b01d1 0x335c0bd87cf08be 0xccc18086fb0622) (w 0xe4c04780e701fa 0x24942a78555129a 0x173c1198943002e 0x14030890103ea)) (q (w 0x173c119808e8127 0x25e00280611202 0x1ec171824d04dd 0x162c019888108be) (w 0x1bec18881f702f6 0x25341c983330756 0x14119837d0b9e 0x2404049809701ce))) (q (q (w 0xdc47c807f00c2 0x3fa4047409391a6 0x173c03089010126 0x249401b81690466) (w 0x1403f88f9002e 0x1419640379e1a 0x1fe002833080c3 0xcd2047c005065d)) (q (w 0x140934093800a 0x26e002810c812f 0x47204ec0050229 0x14094409f800a) (w 0x296002830c8147 0xcaa055c005061d 0x144e640ad800a 0x2f60028392815f)))) (q (q (q (w 0x268a060c0050721 0x1450140c3800a 0x31e0028a2c818b 0x2b12065c00515c1) (w 0x145cb40cf800a 0x35e002812c81a7 0x2e4a06dc0051761 0x145f540df800a)) (q (w 0x3a6002839a81cb 0x30f2075c0051841 0x141ba40ef800a 0x3ce00287f481e3) (w 0x1982000c0050001 0x140d840f7800a 0x3f600284fa81f7 0x355207fc00517bd))) (q (q (w 0x1450d4101800a 0x4160028d648207 0x35b2084c0051961 0x144f7410b800a) (w 0x43e0028d78821b 0x3602089c0051919 0x140e34115800a 0x46e0028d8a822f)) (q (w 0x340a08ec0051b19 0x1424c411f800a 0x49e002814a824b 0xa92094c0051565) (w 0x146d0412d800a 0x4de0028aae8263 0x110209cc0051425 0x14434413b800a))))) (q (q (q (q (w 0x5260028da2827b 0xdda0a5c00505e1 0x14632414d800a 0x586002838682a7) (w 0x4420b3c0051859 0x1408c4111800a 0x48600281208233 0x2eea0b5c0050709)) (q (w 0x140914171800a 0x5d600283248247 0x2a0bcc0050465 0x141fc400b800a) (w 0x5f6002848482f7 0xa0a0c2c005188d 0x141354193800a 0x66e00285088333))) (q (q (w 0xe200ac0050029 0x141154039800a 0x1d60028074833b 0xd4205dc0050175) (w 0x1420e41a1800a 0x6a600283fe834b 0x1aba0d5c0050461 0x141a941ad800a)) (q (w 0x5560028154835f 0x19ea0d8c0050711 0x1427c41bb800a 0x70600282ba837f) (w 0x1b2a0e1c0050431 0x141bd41c5800a 0x7360028380838f 0x19920e8c00506b9)))) (q (q (q (w 0x1439541d3800a 0x16002862a83ab 0x2ec2e78a5500a9 0x1a047c540bb82f2) (w 0x24da08ac6ed022a 0x76601b89390c86 0x24ac00b80370e39 0x6fa0ecc03703b2)) (q (w 0x249c02385bd0996 0x132c0ba41bf802e 0x5e4023806d001e 0x764321894d081e) (w 0x1b6091845e808f 0x30ac3f68049037d 0x252a023c1d9008e 0x248a024c0471e16))) (q (q (w 0x11c024892f002e 0x1260b5808e808f 0x48e01b8f0b1271 0x5c09180371949) (w 0x2ec78588928247 0x1cfc02386b7010a 0x215402f41758246 0x4ac50481450f9a)) (q (w 0x28c437085ad19ae 0x1acc0ee83ad12f6 0x1bd202fc687027e 0x5161d6896f0e0e) (w 0x156c2038fe90a0d 0x6f4003856b01e2 0x2ddc2c3888105b6 0x1f244b789bd0fae))))))) (q (q (q (q (q (q (w 0x16b466b812b1412 0x28c437087210b1a 0x250c0b483b712f6 0x4fc67581dd075a) (w 0x253400889010d0e 0x2c245eb867e800f 0x1f843e88b770b0e 0x44480800710ea)) (q (w 0x173c492893f129a 0x5e402388d3002e 0x1e0ba81231e16 0x1adc091873f0109) (w 0x1122003c007008e 0x4655b86e11926 0x173c0bc81151a31 0x38e0718c2a810b))) (q (q (w 0x1e0038115802e 0x253c44982810175 0x2ee01b89390fda 0x1adc00b83991855) (w 0x253c1408169008e 0x2ec01b8939000e 0x24945ca8931000e 0x107c0424037802e)) (q (w 0xdc2a18f0b149a 0x1c02386b7002e 0xeac0eb83e0800f 0x1c78588f8806f) (w 0x11c35b80848177 0x5c05d88f90ffa 0xa41ad4007800e 0x92c06d834b1696)))) (q (q (q (w 0x5e4052894d01ae 0x1c38981a9034a 0x1e08a80071c52 0x200c411831b0bad) (w 0x133c02640178f02 0xd403840298192 0x252c4498c2b0216 0x20a01ac9250fda)) (q (w 0x167c4c18a8b0f02 0x7d447c83ad027e 0xd44808931124a 0x3fc22f40359272) (w 0x28c22f40478272 0x66c03f404d813a 0x27409d407f8146 0x70403f8b4b08be))) (q (q (w 0xd40528713124a 0x57c09d40359262 0x70403f845f013a 0x432041c713014a) (w 0x2160c08d91036e 0x40422f81b70cad 0xac042815b02ae 0x34c085812109de)) (q (w 0x1b3c08481768057 0xae44981210056 0xd540e7849b01c1 0x1acc43a87d10f3a) (w 0x1a1c2f48a3117a6 0x24f44a1893f034e 0x2532042c007075a 0x2142ec89cb049e))))) (q (q (q (q (w 0xb6c5bb888117ae 0x373c1b181f5156a 0x4fc2cf8a8b0fae 0x249401a802b11f2) (w 0x20c48089391262 0x23a2015c931124a 0x60c04d809f0652 0xd600384e10116)) (q (w 0xb8c13f872900f5 0x3202042c00705da 0x15413a80df0d9a 0x55c0bb809f0336) (w 0x22c01a84e102b6 0x369a01ac89309fa 0x60c4408135166e 0x1561d6811903f2))) (q (q (w 0x17fc17e84610e71 0x61407281770652 0x9ba04ec0070356 0x9042ec80871302) (w 0x8c57b82e3127e 0x30ac04e836301ae 0x54c02a88a70426 0x79427e859f0116)) (q (w 0x1cfc4a589391126 0x8e01588f9006a 0x5ca01ac4af19b1 0x1e042ea83e1017e) (w 0xeb454589830fae 0xd43a3405583ea 0x1542618493092a 0x250c1d6813f1a2a)))) (q (q (q (w 0x212c46985550b3e 0x191447c83ad03ea 0x336201ac8f91272 0xb43ce80c90152) (w 0x22045eb8875010a 0x1adc1d6901513c2 0x1c7c2cf810f017a 0x2f439e80c71cfa)) (q (w 0x1c35b854d129a 0x23e449c80350c8a 0x1d8c2b08c9c806b 0x7d41b388090f26) (w 0x11ac13140858aae 0x21e1d68c9703ea 0x1e4c0a184091aa5 0x2161b78367010a))) (q (q (w 0x26f43c2882b0bbd 0x2763ec87db0fbe 0x2143db801f05bd 0x2741f08c290ec2) (w 0x2ff4043836706de 0x166c00b896f1326 0x229c7f48557192e 0x5a40fa884b006a)) (q (w 0x24f449c83ad0046 0x234c01588f91286 0x1ea00bc901000e 0x414049835f033a) (w 0x7e0d5845f0136 0x8e09280cf08bd 0x140e08bab003d 0x1cfc389889300ea)))))) (q (q (q (q (q (w 0x704011894c800b 0xecc2cf8c96803f 0x24e4002801f114e 0x24c401580171202) (w 0x14347018070800b 0x14b42ff810d0206 0x4e419480331a5a 0x2e200bc109015e)) (q (w 0x37142e1807b095a 0x7e08187270e52 0xae175819d032d 0x9c046820f07d9) (w 0x4341b0850d00f6 0x2c64587d51b8a 0x174015832909de 0xcc084845f002e))) (q (q (w 0x2bc09c856d032a 0x99c168807a806b 0x38ec0c980930156 0x128c2568455089e) (w 0xca400f8071006a 0x5c02e802b00b2 0x4e4019810908be 0xfba00bc007015e)) (q (w 0x24a00fc0af05f2 0xd622f802b8336 0x17603b824d059d 0x1c4c0e081c3008d) (w 0x28c0154047814a 0x8c59a402b88be 0x3bc0d880ff1eba 0x2c05287130382)))) (q (q (q (w 0x5c401a4085815e 0xd609c8034810f 0xaa024c0970091 0x444036402b8272) (w 0x66c2638d0c80db 0x43c13a81b50012 0xcc17c84e11d2a 0x1ea046c007024a)) (q (w 0xd40ce80ab00ba 0x25c04a816b0092 0x1c057827e806b 0x176089808c8093) (w 0x220417b81ff00a1 0x224c5b68d63096a 0xacc10b40518016 0xd040e785451462))) (q (q (w 0x208c3e8879d1326 0x4fc1df8051105e 0x2c44989431222 0x153439d8e7d007a) (w 0x44c04288f9124a 0x2bc09280871296 0x146003871f0dc2 0x1404204818f08b5)) (q (w 0x208c3d389bd1326 0x1442e88cc3104a 0x2c44989431222 0x21447c893d124a) (w 0x21c01e894b0226 0x1c8436f80af024a 0x77c4494051800e 0x167c028408d8016))))) (q (q (q (q (w 0x24c402e8939011a 0x363a028c005129a 0x2a425a888105ee 0x20ac0e78b6d1ac6) (w 0x1d1443a88730f3a 0x2c449813f077e 0x21447c8e2b011a 0x21c001894b0226)) (q (w 0x17449c80af024a 0x24c449c80510b3e 0x2712028c94d000a 0xb1434281270a9a) (w 0x137c46182730db2 0x1cfc04c84e10112 0x17600f83a105f2 0x15fc2b684cf0169))) (q (q (w 0xa8c014408780e2 0x40c39e82cb0e4e 0xc03780870522 0x2bc023802b1186) (w 0x2492001c01f05f2 0x83c2cf8003192e 0x1cfc00f814d0742 0x229c00588931272)) (q (w 0x220403480248007 0x2d422d8765080e 0x6240cf8993089e 0x128c11085510ab2) (w 0x1d14018848d01ce 0x37140308abd098a 0x1c9c39488450332 0x230c02486f70e3e)))) (q (q (q (w 0x36e403b8435002e 0x7a44a189110e7e 0x24e42cf8003114e 0x4fc057802b007a) (w 0x23e41df800b1126 0xefc64b4003808e 0xc492808511f2 0x2c44989390b3e)) (q (w 0x144a68931114e 0x1b4047400380a2 0xe2288002800b 0x24f200bc15d0239) (w 0x10c422f401f800e 0x1934061813702fe 0x12d4012c6731dfa 0x544480854d193e))) (q (q (w 0x7bc0a88c590006 0x24041d68113114e 0x2e5449288930006 0xa64a580031856) (w 0x3b1c2d084930f75 0x260c3b685d505be 0x37402a828b055e 0x279479b83ad03ea)) (q (w 0x234c2cb89431202 0xa60018029028e 0x714023c1590d9d 0x249406288f90236) (w 0xc6158b951126 0xb9469440498052 0x1461a484e1025a 0x92c12880d70055))))))))) (q (q (q (q (q (q (q (w 0x12d42a6805080ab 0xe840a08c9f18b2 0x15448081f50692 0x146001851917e2) (w 0xb9413981370065 0x1534019c4e1025a 0x14430e88230ba2 0x15448081f50b2e)) (q (w 0x23e4001851917e2 0x124014894b129a 0x174107402988a2 0x2c0018597029a) (w 0xbe44a680af029e 0x29c40058893006a 0x10400140298052 0x1de2014c8e10052))) (q (q (w 0x73c0e580b1031a 0x215425988150ece 0x21bc438879d107a 0x28c4122824310ea) (w 0x165c318868717a2 0x7bc4a183ad11a6 0x26a42088940806b 0x1764109802d1396)) (q (w 0x60c09a8035127e 0x7c480808b030e 0x1adc41b88930242 0x30ac08988a70052) (w 0x3cda016c0070006 0x7d40a389e50d76 0xeb401480030b2e 0x2e544928901005a)))) (q (q (q (w 0x46c023402d8006 0x1fc4498c2b0242 0xd601688f9014a 0x153409382a70121) (w 0x208c3bf85d10f56 0x26c402d84bb0fae 0x542cb80a10c62 0x2f5c06640418362)) (q (w 0x12d409382c10596 0x175410888810a9a 0x38e44118dbb0ba2 0x229c020893f0a36) (w 0x1540d889111286 0xd40b4894d0226 0x7c05280290b2e 0xb447c8901002a))) (q (q (w 0xc5ca89250006 0x15c47c6402d88a2 0x2ce4437883d1772 0x18c434385970772) (w 0x5b201ac1db1062 0xbdc01a8021081a 0x36ec3fb88810f6a 0x208c03b854d0ab2)) (q (w 0x16c0ed8afb0f02 0x13f42cb86870c62 0x250c48880af0056 0x229c0f481470b1e) (w 0x153408140218226 0x1a140188afb0e52 0x176403b86b904e6 0xac010893f04aa))))) (q (q (q (q (w 0x8608988a7015e 0x38e40a08019127d 0x6c4077820301ce 0x8447c80a500aa) (w 0x253408988a703d2 0xa40018893003e 0x36200cc02d0016 0x114400c402181ca)) (q (w 0x2bc01089248033 0x1adc0018b951856 0x1c00c802d0052 0x6410e80028033) (w 0x13840978d688007 0x4e003801309b6 0xdc42d9800f0251 0x3a82007c0d50026))) (q (q (w 0x57c5d6811704a6 0x6c407f845f09ee 0x1c05287130382 0x6602681908027) (w 0xc61584e1001d 0x3af45ea400f8fda 0x24ba010c7ff0372 0x92007c00f020e)) (q (w 0xca014c00d09b6 0xb60968019049a 0xc615800d17e2 0xc64f6800f0a32) (w 0x224a006c00d0059 0x252a005c9010016 0xc736802d8062 0x3c491802d159e)))) (q (q (q (w 0x6b4449400f8062 0x512016c8a70006 0xdc4f487d70dc2 0x54c103888105ba) (w 0x1adc00187ed1126 0x18c434381d70766 0x24fa018c01f001e 0x224c3f6800300f2)) (q (w 0xcc01888f88067 0x33d45ad402d805a 0x52c22f8e4f0bfe 0x55409e80d7013e) (w 0x1c4c0ae8075002e 0xf5c3f680030e7e 0x5e6158893005a 0x5e00b8a0b0fd9))) (q (q (w 0x101c2d682870a0d 0x26f422780e101da 0x309c5b9879d0ce2 0x1acc675887510da) (w 0x373402f84dd05b6 0x22045eb8587027e 0x5c0b48b77073e 0xc0b189251286)) (q (w 0x44121893d0bd2 0x1c00783ad0d0e 0x264c0f981448023 0xeb400780110fae) (w 0x163459b8b768023 0x8609f802117ae 0x2d142ec83df196e 0x58c008893f0866)))))) (q (q (q (q (q (w 0x5c0b4800f0006 0x4600388f911a6 0xf4c1ef802108a9 0x18c449f8433168a) (w 0x3c00180110c5e 0x23e449e801702d2 0x4cc0094011800e 0x866158011002e)) (q (w 0x265c0cd806506b5 0x36c1a581351696 0x249406b88a70496 0x70404180130046) (w 0x1e1438980a507ae 0x5c61580210fb6 0x463f68a0b0022 0x282c00883190005))) (q (q (w 0x46001801100c6 0x1c0018add1279 0x220423a893e802f 0x30ec1b182070bb2) (w 0x16ac0eb813105c2 0x1bf40a480810032 0x59c06189f3026e 0x224c45383ad018a)) (q (w 0x1adc736811311f2 0x15d427e8011001e 0x16ac54540218006 0x1a2c07a816f0f02) (w 0x234c34385e90d66 0x229c0a38943002e 0x5a4007811303ce 0x4447c8019007a)))) (q (q (q (w 0x3c34387170006 0x5e00888f9028e 0x95421b803b0d71 0x3c35b873f0bb2) (w 0x69c00b402380ee 0x79c00c8023127e 0x5a47368113114e 0x30ac00780030042)) (q (w 0x24948098010802f 0x1ca00bc451002e 0x2e5461583191cda 0x5c00880030b92) (w 0x13a010c039002f 0x62c15986590d82 0x21540e581cf031a 0x21d443884250f3a))) (q (q (w 0x1a1c4ab8bd317a2 0xcdc007893f034e 0x5449e89111286 0xecc2d58113114e) (w 0x8444981410632 0x2e5449280170aea 0x1c00880031856 0xc0118018801f)) (q (w 0x2e544928c2b001e 0xe00b8a0f0022 0x1fb44a5804b129d 0xfec012400f8006) (w 0x84c17d84df1bf2 0x44c270808b030e 0x252c062894f0052 0xf5c00785191126))))) (q (q (q (q (w 0x3e00184fd1856 0x1c944c2811f0dfd 0x224c27781d30e16 0x17b41eb87ed129e) (w 0x4600380030c1a 0x29c03882e31a41 0x1f4c0ce80c300f6 0x24c02c86fd0156)) (q (w 0x22c089802b0262 0x145c208817e802b 0x13f406283fb0186 0x132405b8aca802f) (w 0x304171801708ba 0x84c5df801501ae 0xf5c04581870d9e 0x4427e80c50a32))) (q (q (w 0x224c06288d50226 0x13f4615800f0d6e 0x47c3fd400f800e 0x112c0d0874b0012) (w 0x4638581d1039a 0xb143ab860f1309 0x84c171819701ee 0x6ac0cd80d7017a)) (q (w 0x253c392870b02ee 0x26da00ac0030116 0x1cf406b824d0166 0x1354227855f1c76) (w 0x27c109832908be 0xbc0c181190136 0x54c166808b002a 0x440018007129e)))) (q (q (q (w 0x253c30685ed07ae 0x224c0718003000e 0x253a007cc2b001e 0x24c44a6800301d6) (w 0x116c01f87a6802b 0x17dc6718d590392 0x1e243cd859d0b26 0x1f243e78cd312be)) (q (w 0x4fc184835506b2 0xb6c07840218756 0x373c2c3802105ae 0x15e2010c3ab1936) (w 0x12742fb8d5917f6 0x257c3c2882b1612 0x1f6c3ef896f1072 0x24e401087d70fb2))) (q (q (w 0x4fc4a583990c62 0x17b41eb839f0022 0x5a42f488d30c1a 0x23e44a6894f1286) (w 0x1c00189251262 0x4600a800f003e 0x22c445f87d70345 0x561d5859905aa)) (q (w 0x229c00a800d1271 0x3628c8bf10226 0x1e04068801b0001 0x166400a88b1117e) (w 0x10a4000c1f5028e 0x7c006894b0c62 0x23e40088b95129a 0x83200ac8d3001e))))))) (q (q (q (q (q (w 0x1dc126819705c6 0x159c32e8127015a 0x299403e801903aa 0x3400a89390aea) (w 0x253c007816907ae 0x4428c8bf111f2 0x2c7a006c003129a 0x19a007c45f01d2)) (q (w 0x4638680a5079e 0x3e386804d001d 0x3e40ce835b0195 0x9441a7834b00a6) (w 0x29403f80fb001e 0x4a007c0110e1a 0x44498894d01ae 0x2e54001800d129e))) (q (q (w 0x344a7800f124a 0xc1eb860d0bda 0xf4c6ff400d800e 0x7444a6400f8012) (w 0x3449f87090d36 0x460018931129e 0x24c40068165127d 0xc0088893129e)) (q (w 0x1ae437d80048027 0x31a002c5d91aee 0x1c9400886a70b0a 0x253405e8005129e) (w 0xc006893f1262 0x24e41d58c9a800b 0x23e410f8281123a 0x24c44a7800d127e)))) (q (q (q (w 0x140f388a70022 0x2534001801302d2 0x10bc65e8400800b 0x1f1c54080090d4e) (w 0x272c00b894c8013 0x22c0c380090426 0x24fc4a783d70bb2 0x224c09085c9001a)) (q (w 0x1428c80e30006 0x1e040218ce28013 0x13f42cc80011162 0x234c47c80050012) (w 0x45ca891c8003 0x3a000c005001a 0x4842ec808b13e6 0x3449f889302ce))) (q (q (w 0x15a004c0011272 0x24fc38485a3038e 0x449c894f001a 0x3e001800902d2) (w 0x28dc0bf8b571299 0x95421b8077008a 0x253c2ec807d009a 0x449c800d127e)) (q (w 0x1c007800902d2 0x1428c80e30006 0x3e40d8894c8003 0x253c49f82531c72) (w 0xc0068001014a 0xc4a7400188a2 0x1dc0dd85408007 0x13840d7802b07de))))) (q (q (q (w 0x4538890105f2 0x83a002c9250006 0xac7448e3b004e 0x584392817d01e6) (w 0xc4a68113015e 0x4480800b02d2 0x249400286b7000e 0x16000801d0b92)) (q (w 0x11843be85d91989 0x6cc0ce8a9b041e 0x5ec13f8e89130a 0x3f40be80f31832) (w 0x5a44a680af0e4a 0x1427e89010016 0x1c001870b0002 0x418c800500d6))) (w 0x8a2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h79 h92 h100 h108 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720997 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,(R u101 (R u65 Z1698 65) 101),Z2586⟩,⟨⟨(R u100 Z182 100),(R Z3915 u60 60),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2803⟩,⟨⟨Z476,(R Z4076 u60 60),Z476,Z476⟩,Z1235,(R (R Z2138 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨(R (R Z614 u92 92) u108 108),Z1536,Z2373,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,Z1763,Z2639⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2840⟩,⟨⟨Z501,Z4119,Z501,Z501⟩,(R Z1309 u28 28),(R (R Z2195 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨Z681,Z1553,Z2394,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3791,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1817,(R u100 Z2683 100)⟩,⟨⟨Z377,Z4008,Z377,Z377⟩,(R u85 Z1157 85),(R Z2033 u36 36),(R Z2881 u64 64)⟩,⟨⟨(R u15 Z519 15),Z4155,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1367 u59 59),(R u37 Z2287 37),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u15 Z736 15),(R u15 Z1573 15),(R Z2431 u79 79),Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,Z988,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z446 65),(R Z4030 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,Z2061,(R u57 Z2925 57)⟩,⟨Z558,Z1496,(R Z2353 u62 62),Z3323⟩,⟨(R u15 Z785 15),(R (R Z1631 u28 28) u64 64),(R Z2483 u108 108),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,Z822,Z1729,(R Z2592 u122 122)⟩,⟨⟨(R u100 Z186 100),Z3924,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2812⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,(R u57 Z1248 57),(R (R Z2143 u44 44) u58 58),(R u121 Z3036 121)⟩,⟨(R u15 Z619 15),Z1540,Z2379,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z906 u20 20),(R Z1787 u36 36),Z2644⟩,⟨⟨Z300,Z3960,Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z2850⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,(R (R Z1314 u28 28) u58 58),Z2215,(R u121 Z3138 121)⟩,⟨Z694,Z1558,(R u15 Z2400 15),Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z959 u20 20),(R u100 Z1854 100),(R u100 Z2687 100)⟩,⟨⟨Z402,(R Z4014 u62 62),Z402,Z402⟩,(R u85 Z1168 85),(R u100 Z2044 100),Z2888⟩,⟨⟨(R u15 Z524 15),Z4161,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1388 u92 92),(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨(R u15 Z745 15),Z1586,Z2435,Z3574⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,Z1034,(R u101 Z1898 101),Z2765⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,Z1217,(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z565,Z1506,Z2358,Z3329⟩,⟨Z790,Z1640,(R u57 Z2490 57),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z826 u79 79),(R u100 Z1749 100),Z2601⟩,⟨⟨Z261,Z3930,Z261,Z261⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z2816⟩,⟨⟨Z491,(R Z4097 u60 60),Z491,Z491⟩,(R u121 Z1271 121),(R (R Z2166 u108 108) u122 122),(R u121 Z3040 121)⟩,⟨Z651,Z1544,Z2385,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,(R u100 Z1798 100),Z2648⟩,⟨⟨(R Z323 u5 5),Z3986,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z2855⟩,⟨⟨Z510,(R Z4130 u60 60),Z510,Z510⟩,(R (R Z1338 u92 92) u122 122),(R Z2220 u108 108),Z3193⟩,⟨Z701,Z1562,Z2411,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u100 Z1867 100),Z2691⟩,⟨⟨(R u1 Z411 1),(R Z4019 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,(R u100 Z2048 100),(R Z2906 u128 128)⟩,⟨(R u15 Z531 15),(R Z1392 u92 92),Z2333,(R Z3260 u128 128)⟩,⟨Z777,(R Z1600 u79 79),(R (R Z2458 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3884,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1039 u92 92),(R u37 Z1907 37),Z2791⟩,⟨⟨Z466,Z4054,Z466,Z466⟩,Z1222,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R (R Z589 u28 28) u44 44),Z1517,Z2365,Z3339⟩,⟨Z794,(R (R Z1655 u92 92) u128 128),Z2554,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R u65 Z862 65) 85),(R u100 Z1753 100),Z2623⟩,⟨⟨Z286,(R Z3943 u20 20),Z286,Z286⟩,(R u85 Z1106 85),(R u37 Z1970 37),Z2829⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,Z1282,Z2170,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),Z1549,(R u15 Z2389 15),Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,Z1808,(R u100 Z2679 100)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3998,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1144 21),Z2020,Z2865⟩,⟨⟨Z515,(R Z4138 u60 60),Z515,Z515⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z719,(R u15 Z1569 15),Z2420,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,Z981,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),(R Z4024 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,Z2053,(R Z2910 u128 128)⟩,⟨Z546,(R u21 Z1455 21),Z2344,Z3317⟩,⟨(R u15 Z781 15),(R Z1627 u28 28),Z2465,Z3615⟩⟩,⟨⟨⟨Z178,Z3899,Z178,Z178⟩,(R u21 Z1052 21),(R u101 Z1932 101),Z2796⟩,⟨⟨Z472,(R Z4062 u60 60),Z472,Z472⟩,Z1226,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z596,Z1529,Z2369,Z3384⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,Z819,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122)⟩,⟨⟨(R u100 Z183 100),Z3918,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1069 85),(R u101 Z1937 101),Z2804⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,(R u57 Z1239 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨(R (R Z615 u92 92) u108 108),Z1537,Z2374,Z3433⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,Z900,Z1765,Z2641⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2841⟩,⟨⟨Z502,Z4120,Z502,Z502⟩,(R (R Z1311 u28 28) u58 58),(R Z2196 u59 59),(R u57 Z3118 57)⟩,⟨Z684,Z1554,(R u15 Z2395 15),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3792,(R u1 Z91 1),(R u1 Z91 1)⟩,Z954,(R u100 Z1848 100),Z2684⟩,⟨⟨Z378,Z4010,Z378,Z378⟩,(R u85 Z1159 85),(R Z2034 u36 36),(R Z2883 u64 64)⟩,⟨⟨Z520,(R Z4156 u60 60),Z520,Z520⟩,Z1379,(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z737 15),Z1580,(R Z2432 u79 79),Z3569⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,Z1018,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),(R (R Z4031 u20 20) u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,Z2064,(R u57 Z2926 57)⟩,⟨(R Z559 u79 79),Z1500,(R Z2354 u62 62),Z3325⟩,⟨(R u15 Z786 15),(R (R Z1632 u28 28) u64 64),(R (R Z2484 u108 108) u128 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1732,(R Z2593 u122 122)⟩,⟨⟨(R u100 Z187 100),Z3925,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1078 21),Z1957,Z2813⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R u57 Z1251 57),Z2152,(R u121 Z3037 121)⟩,⟨(R u15 Z621 15),Z1541,Z2380,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R Z1788 u36 36),Z2645⟩,⟨⟨(R u15 Z305 15),(R Z3981 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z2852⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,Z1331,(R Z2217 u108 108),(R u121 Z3143 121)⟩,⟨Z697,(R u15 Z1559 15),(R u15 Z2401 15),Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R u100 Z1860 100),Z2688⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,(R u85 Z1169 85),Z2045,Z2889⟩,⟨⟨(R u15 Z525 15),(R Z4162 u60 60),(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1389 u92 92),Z2325,Z3257⟩,⟨(R u15 Z747 15),Z1588,Z2437,Z3575⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨Z462,(R Z4047 u60 60),Z462,Z462⟩,Z1219,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨(R Z586 u28 28),Z1511,Z2359,Z3331⟩,⟨Z791,Z1646,(R u121 Z2516 121),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z827 u79 79),(R u100 Z1750 100),(R Z2615 u59 59)⟩,⟨⟨Z262,(R Z3937 u60 60),Z262,Z262⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z2823⟩,⟨⟨Z492,(R Z4098 u60 60),Z492,Z492⟩,(R u121 Z1274 121),(R (R Z2167 u108 108) u122 122),(R u121 Z3041 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1545,(R u15 Z2386 15),Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R u100 Z1799 100),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨Z332,Z3988,Z332,Z332⟩,(R u21 Z1141 21),Z2009,Z2856⟩,⟨⟨Z511,(R Z4131 u62 62),Z511,Z511⟩,(R Z1339 u122 122),(R Z2221 u108 108),Z3204⟩,⟨Z710,(R u15 Z1563 15),Z2413,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R (R u100 Z1868 100) u108 108),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z417 1),(R Z4020 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R u100 Z2049 100),(R Z2907 u128 128)⟩,⟨Z532,Z1393,Z2336,(R Z3261 u128 128)⟩,⟨(R u15 Z778 15),(R Z1603 u79 79),(R Z2459 u64 64),Z3602⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,(R Z1040 u92 92),(R u37 Z1910 37),Z2792⟩,⟨⟨Z469,Z4055,Z469,Z469⟩,Z1223,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1524 u62 62),Z2366,Z3341⟩,⟨Z795,(R Z1656 u128 128),Z2557,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1754 100),Z2626⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z2837⟩,⟨⟨Z498,Z4115,Z498,Z498⟩,Z1288,(R (R Z2191 u44 44) u59 59),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z671,Z1550,Z2390,Z3465⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,Z930,Z1809,Z2680⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4000,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1145 21),Z2025,Z2869⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2281 37),(R Z3209 u122 122)⟩,⟨Z722,(R u15 Z1570 15),Z2425,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),(R Z4025 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,(R u100 Z2054 100),(R Z2911 u128 128)⟩,⟨Z547,(R u85 Z1475 85),Z2347,Z3318⟩,⟨(R u15 Z782 15),(R (R Z1628 u28 28) u64 64),Z2470,Z3616⟩⟩,⟨⟨⟨Z179,Z3905,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2797⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,Z1227,Z2112,(R u121 Z2943 121)⟩,⟨Z602,Z1530,Z2370,Z3395⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z820,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122)⟩,⟨⟨Z184,Z3921,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z2806⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨(R (R Z616 u92 92) u108 108),Z1538,Z2375,Z3434⟩⟩,⟨⟨⟨Z61,Z3759,Z61,Z61⟩,Z901,Z1782,Z2642⟩,⟨⟨(R Z297 u69 69),Z3952,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1128,(R u101 Z1987 101),Z2842⟩,⟨⟨Z503,(R Z4121 u60 60),Z503,Z503⟩,(R (R Z1312 u28 28) u58 58),Z2207,(R u121 Z3132 121)⟩,⟨Z687,(R u15 Z1556 15),(R u15 Z2398 15),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,Z956,(R u100 Z1850 100),(R u100 Z2685 100)⟩,⟨⟨Z399,(R Z4011 u60 60),Z399,Z399⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R Z2884 u64 64)⟩,⟨⟨Z521,(R Z4157 u60 60),Z521,Z521⟩,Z1384,(R u101 Z2313 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z742 15),Z1583,(R Z2433 u79 79),Z3570⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1027,(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,(R (R Z4032 u20 20) u62 62),Z455,Z455⟩,Z1215,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨(R Z560 u79 79),Z1501,(R Z2355 u62 62),Z3327⟩,⟨(R u15 Z787 15),Z1634,(R (R Z2486 u108 108) u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z824 u79 79),(R Z1734 u36 36),Z2594⟩,⟨⟨Z188,Z3927,Z188,Z188⟩,(R u21 Z1079 21),Z1958,Z2814⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R u121 Z1265 121),Z2161,(R u121 Z3038 121)⟩,⟨(R u15 Z622 15),Z1542,Z2382,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u100 Z1796 100),Z2646⟩,⟨⟨(R u15 Z308 15),(R Z3982 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1132 21),(R u101 Z1998 101),Z2853⟩,⟨⟨Z507,Z4128,Z507,Z507⟩,(R (R Z1336 u92 92) u122 122),(R Z2218 u108 108),(R u121 Z3144 121)⟩,⟨Z698,Z1560,(R u15 Z2402 15),Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,(R (R u100 Z1865 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z404,(R Z4017 u20 20),Z404,Z404⟩,(R u85 Z1170 85),Z2046,Z2895⟩,⟨⟨(R u15 Z529 15),(R (R Z4165 u60 60) u62 62),(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1390 u92 92),Z2329,(R Z3258 u128 128)⟩,⟨(R u15 Z748 15),Z1592,(R (R Z2456 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,(R Z1037 u92 92),Z1905,(R Z2778 u62 62)⟩,⟨⟨Z463,Z4049,Z463,Z463⟩,Z1220,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨(R Z587 u44 44),Z1512,Z2361,Z3333⟩,⟨Z792,(R Z1653 u92 92),Z2537,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1751 100),(R Z2616 u59 59)⟩,⟨⟨Z284,Z3939,Z284,Z284⟩,(R u85 Z1103 85),(R u37 Z1962 37),Z2824⟩,⟨⟨Z495,(R Z4100 u62 62),Z495,Z495⟩,(R u121 Z1277 121),(R Z2168 u122 122),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨(R (R Z666 u69 69) u79 79),Z1546,Z2387,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,Z925,(R u100 Z1800 100),(R u100 Z2676 100)⟩,⟨⟨Z333,Z3992,Z333,Z333⟩,(R u21 Z1142 21),Z2011,Z2858⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2222,(R (R Z3205 u122 122) u128 128)⟩,⟨Z712,(R u15 Z1565 15),Z2414,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,(R (R u100 Z1869 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨Z429,(R Z4021 u20 20),Z429,Z429⟩,Z1190,(R u100 Z2050 100),Z2908⟩,⟨Z541,(R u21 Z1449 21),Z2340,(R Z3262 u128 128)⟩,⟨(R u15 Z779 15),(R Z1605 u79 79),(R (R Z2460 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3886,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1041 u92 92),(R u37 Z1911 37),Z2793⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,Z1224,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1525 u62 62),Z2367,Z3351⟩,⟨Z796,(R (R Z1657 u92 92) u128 128),Z2560,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3743,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z873 65) 85),Z1755,Z2627⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,(R u85 Z1108 85),(R u37 Z1972 37),Z2838⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,Z1294,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨Z678,Z1551,(R u15 Z2391 15),Z3467⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,Z932,Z1810,(R u100 Z2681 100)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4004,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1154,Z2026,Z2875⟩,⟨⟨(R u15 Z517 15),(R Z4145 u60 60),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2284 37),(R (R Z3210 u122 122) u128 128)⟩,⟨Z723,Z1571,Z2429,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,Z983,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z441 65),(R Z4028 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R u100 Z2055 100),(R u57 Z2923 57)⟩,⟨Z548,(R u85 Z1481 85),(R Z2350 u62 62),Z3321⟩,⟨(R u15 Z783 15),(R (R Z1629 u28 28) u64 64),Z2476,Z3617⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3909,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2799⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,Z1231,Z2117,(R u121 Z2944 121)⟩,⟨(R Z612 u92 92),Z1532,Z2371,Z3410⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),Z2579,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,Z821,Z1712,(R Z2591 u122 122)⟩,⟨⟨(R u100 Z185 100),(R Z3922 u20 20),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1076,(R u101 Z1940 101),Z2811⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,(R u57 Z1245 57),(R Z2142 u58 58),(R u121 Z3029 121)⟩,⟨(R (R Z617 u92 92) u108 108),Z1539,Z2377,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,Z1785,Z2643⟩,⟨⟨(R Z298 u69 69),(R Z3958 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u101 Z1995 101),Z2849⟩,⟨⟨Z504,(R Z4122 u62 62),Z504,Z504⟩,(R Z1313 u58 58),Z2214,(R u121 Z3137 121)⟩,⟨Z690,Z1557,Z2399,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z957 u20 20),(R u100 Z1851 100),Z2686⟩,⟨⟨Z400,(R Z4012 u60 60),Z400,Z400⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R Z2885 u64 64)⟩,⟨⟨Z522,(R Z4159 u62 62),Z522,Z522⟩,Z1387,(R u101 Z2316 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z743 15),Z1584,(R Z2434 u79 79),Z3572⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,Z1028,(R u101 Z1896 101),Z2753⟩,⟨⟨Z459,(R Z4033 u20 20),Z459,Z459⟩,Z1216,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R Z564 u79 79),Z1503,Z2356,Z3328⟩,⟨Z789,Z1635,(R (R Z2487 u108 108) u128 128),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z825 u79 79),(R Z1735 u36 36),Z2598⟩,⟨⟨Z258,Z3929,Z258,Z258⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2815⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,(R u121 Z1268 121),(R (R Z2164 u108 108) u122 122),(R u121 Z3039 121)⟩,⟨(R Z643 u5 5),Z1543,Z2383,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u100 Z1797 100),Z2647⟩,⟨⟨(R u15 Z309 15),Z3984,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z2854⟩,⟨⟨Z508,Z4129,Z508,Z508⟩,(R (R Z1337 u92 92) u122 122),(R Z2219 u108 108),Z3192⟩,⟨Z700,(R u15 Z1561 15),Z2409,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,(R (R u100 Z1866 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨Z405,(R Z4018 u20 20),Z405,Z405⟩,(R u85 Z1171 85),Z2047,Z2901⟩,⟨⟨(R u15 Z530 15),(R Z4166 u60 60),(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1391 u92 92),Z2330,(R Z3259 u128 128)⟩,⟨(R u15 Z749 15),Z1597,(R Z2457 u44 44),Z3578⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,Z1038,(R u37 Z1906 37),Z2790⟩,⟨⟨Z465,Z4052,Z465,Z465⟩,Z1221,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R (R Z588 u28 28) u44 44),Z1514,Z2362,Z3337⟩,⟨Z793,(R (R Z1654 u92 92) u128 128),Z2541,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,(R u21 (R u1 Z842 1) 21),(R u100 Z1752 100),(R Z2618 u59 59)⟩,⟨⟨Z285,Z3942,Z285,Z285⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2826⟩,⟨⟨Z496,Z4102,Z496,Z496⟩,(R u121 Z1280 121),(R (R Z2169 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R (R Z668 u69 69) u79 79),Z1547,Z2388,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,(R u100 Z1801 100),Z2677⟩,⟨⟨Z336,Z3996,Z336,Z336⟩,(R u21 Z1143 21),Z2019,Z2859⟩,⟨⟨(R u15 Z513 15),Z4137,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1341,Z2276,(R (R Z3206 u122 122) u128 128)⟩,⟨Z713,Z1566,Z2416,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,(R (R u100 Z1870 100) u108 108),Z2695⟩,⟨⟨(R u65 Z434 65),(R Z4023 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1191,Z2051,(R Z2909 u128 128)⟩,⟨Z542,(R u21 Z1452 21),Z2342,Z3263⟩,⟨(R u15 Z780 15),Z1606,(R (R Z2461 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3896,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2794⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1225,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨Z592,Z1527,Z2368,Z3359⟩,⟨Z797,(R (R Z1658 u92 92) u128 128),(R Z2562 u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z875 65) 85),Z1758,Z2632⟩,⟨⟨Z289,Z3946,Z289,Z289⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z2839⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,Z1296,(R (R Z2194 u44 44) u59 59),Z3105⟩,⟨Z680,Z1552,(R u15 Z2392 15),Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,Z1811,Z2682⟩,⟨⟨Z372,Z4007,Z372,Z372⟩,(R u85 Z1156 85),Z2031,(R Z2880 u64 64)⟩,⟨⟨(R u15 Z518 15),(R Z4151 u60 60),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2285 37),Z3211⟩,⟨(R u15 Z734 15),(R u15 Z1572 15),(R Z2430 u79 79),Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),(R Z4029 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u20 20),(R u100 Z2056 100),(R u57 Z2924 57)⟩,⟨Z554,(R u85 Z1487 85),(R Z2352 u62 62),Z3322⟩,⟨(R u15 Z784 15),(R Z1630 u64 64),(R (R Z2482 u108 108) u128 128),Z3618⟩⟩,⟨⟨⟨Z181,Z3910,Z181,Z181⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2802⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,Z1232,Z2135,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z613 u108 108),Z1533,Z2372,Z3417⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),Z2580,Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
