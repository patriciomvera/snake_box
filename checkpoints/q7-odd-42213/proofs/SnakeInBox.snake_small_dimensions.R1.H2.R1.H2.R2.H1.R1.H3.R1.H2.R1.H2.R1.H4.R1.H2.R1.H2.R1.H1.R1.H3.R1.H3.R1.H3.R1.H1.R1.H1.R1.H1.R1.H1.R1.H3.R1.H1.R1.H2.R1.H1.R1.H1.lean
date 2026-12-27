import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2716915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951059927056) (lf 57349) (lf 57349)) (lf 4228243495) (lf 132506252353743) (lf 13503521126143398363182)) (node (node (lf 1216014783430647814) (lf 139652204838996) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103366241173668) (lf 136904298930329) (lf 8523833435)) (node (lf 118207768879239) (lf 35738356244535) (lf 140202699612375) (lf 9482770506747171700928)) (node (lf 12148056197) (lf 127008023109831) (lf 131407143526567) (lf 3178821))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 14430150867) (lf 1974385)) (node (node (lf 936845489248256136) (lf 139653278580836) (lf 936845489248256136) (lf 936845489248256136)) (lf 104465887019158) (lf 1810525) (lf 68727664771132)) (node (lf 84122707067016) (lf 12953575599) (lf 53332488618016) (lf 3293449)) (node (lf 15503581351) (lf 6241787981) (lf 136904835916005) (lf 3260753))) (node (node (node (lf 9597689991) (lf 125356540198966) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 990910679573217476) (lf 141303419314353)) (node (lf 117108257235091) (lf 12550824091) (lf 139103053766869) (lf 69827176415294)) (node (lf 12684796045) (lf 35738289143856) (lf 59930162520133) (lf 3195173)) (node (lf 127554490237064) (lf 6376005711) (lf 62129722466349) (lf 3318163))) (node (node (node (lf 10268778631) (lf 1736788) (lf 10268778631) (lf 10268778631)) (lf 3691405331) (lf 119311441649815) (lf 2056371)) (node (lf 47830433718291) (lf 139101174472891) (lf 69825498701911) (lf 141304358969569)) (node (lf 999903581216882830) (lf 55530505150469) (lf 1062975421309026468) (lf 3178801)) (node (lf 3984766962290204639244) (lf 16040845519) (lf 130307497500845) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 123709085556881) (lf 132507192058063)) (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 103366241058964) (lf 1117015867454570648) (lf 16980599003)) (node (lf 118209782145171) (lf 69823350956079) (lf 14967038159) (lf 3162371)) (node (lf 125906229502117) (lf 117661570228358) (lf 1071984270166999206) (lf 3227975))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 62125695688721) (lf 14430134419) (lf 62129722695761)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 4228358203) (lf 53332555767885) (lf 141304224653501)) (node (lf 118757524684936) (lf 140200551866551) (lf 1153045214564942040) (lf 3211543)) (node (lf 127005875364007) (lf 7315628109) (lf 16712016103) (lf 3227987))) (node (node (node (lf 10134610055) (lf 138550679928886) (lf 10134610055) (lf 10134610055)) (lf 106114751766673) (lf 990910679573102740) (lf 9445818464107209818288)) (node (lf 10268876933) (lf 35738222026805) (lf 15101305045) (lf 141304358756543)) (node (lf 120958896783500) (lf 106115691421873) (lf 59930430971941) (lf 3162407)) (node (lf 483375) (lf 5302181903) (lf 13429788193594314358828) (lf 3309923))) (node (node (node (lf 10268844169) (lf 1884262) (lf 10268844169) (lf 10268844169)) (lf 12550840499) (lf 972895731106496662) (lf 137454121795762)) (node (lf 47832446984211) (lf 106115557138605) (lf 12913153249393756520526) (lf 141304358772929)) (node (lf 53330676293649) (lf 125908377247941) (lf 57731273252903) (lf 3162419)) (node (lf 15906250925) (lf 1712209) (lf 1135039063399170220) (lf 3309947)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 1080987069898653840) (lf 132507191861423)) (node (node (lf 13892706439) (lf 131956428636256) (lf 13892706439) (lf 13892706439)) (lf 34638307581975) (lf 8255152219) (lf 16846119099)) (node (lf 118209782145159) (lf 11732696719620923932718) (lf 1843297) (lf 3252619)) (node (lf 30239724199943) (lf 745551) (lf 1908841) (lf 3195211))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 11215908654132681342992) (lf 50583239802948) (lf 508967238280806448)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 4228341811) (lf 12839366271999406669900) (lf 1139548160517701820)) (node (lf 1269907) (lf 17114325175) (lf 1859683) (lf 3326231)) (node (lf 15637733541) (lf 15906513101) (lf 16712081641) (lf 3178845))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 16174817457) (lf 51682885648454) (lf 1007699)) (node (lf 117108257235077) (lf 68723839311925) (lf 139103053717709) (lf 1153061709118423230)) (node (lf 12819062927) (lf 1153027620231151792) (lf 486445941139456036) (lf 3309863)) (node (lf 12483674284) (lf 4058707078566841466894) (lf 139104396091621) (lf 3244397))) (node (node (node (lf 9731940485) (lf 2080894) (lf 9731940485) (lf 9731940485)) (lf 12550824083) (lf 136903762043093) (lf 17181909224)) (node (lf 10256777044238822162438) (lf 139101174472877) (lf 140202833862875) (lf 141304224686305)) (node (lf 29140078338053) (lf 116561924366468) (lf 61029808136231) (lf 3277117)) (node (lf 12684992653) (lf 62128917192781) (lf 62129856897103) (lf 100065222246416)))) (node (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 5704933395) (lf 140203773255855)) (node (node (lf 2951695233922430500872) (lf 126459138850916) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 34088551759894) (lf 14967087323) (lf 68727731888189)) (node (lf 17593863946248) (lf 140200686117051) (lf 53332555735073) (lf 3326211)) (node (lf 1324114368627269638) (lf 1794255) (lf 66528037642341) (lf 3342667))) (node (node (node (lf 4764852231) (lf 1490998) (lf 4764852231) (lf 4764852231)) (lf 11879702673) (lf 117112149942421) (lf 132507192074417)) (node (lf 12013756563) (lf 12685107355) (lf 12839492374438441812044) (lf 69827243532351)) (node (lf 14698111123) (lf 35738356260913) (lf 15436906723) (lf 3211553)) (node (lf 15637717129) (lf 15906611405) (lf 62129722662989) (lf 3342685))) (node (node (node (lf 13745036271621) (lf 131954281152576) (lf 13745036271621) (lf 13745036271621)) (lf 3691421747) (lf 119311441748167) (lf 679987)) (node (lf 14295670933) (lf 11658900736126696767532) (lf 1826911) (lf 141304359002353)) (node (lf 122056126677134) (lf 140750441906352) (lf 130307497435301) (lf 3244331)) (node (lf 7315267629) (lf 14027448463) (lf 139104396091565) (lf 3244399))) (node (node (node (lf 11610988677) (lf 126458065109076) (lf 11610988677) (lf 11610988677)) (lf 32988906012708) (lf 136903762043033) (lf 2056315)) (node (lf 10268893319) (lf 16980091061) (lf 15101321431) (lf 141303956250817)) (node (lf 1315106069726666756) (lf 56630151012359) (lf 495453140528185382) (lf 3277119)) (node (lf 1433647) (lf 12396716473473078771788) (lf 69826438291535) (lf 117657408552976))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (lf 3154436111) (lf 123709085573265) (lf 13503584177088541343790)) (node (node (lf 9731956871) (lf 123159664394326) (lf 9731956871) (lf 9731956871)) (lf 103366241173652) (lf 1117015867454570708) (lf 8523833403)) (node (lf 118209782161559) (lf 69823350956091) (lf 14967070935) (lf 9482770506746634698944)) (node (lf 15369412773) (lf 118211393151111) (lf 127008828350631) (lf 3227973))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14698586323) (lf 62129856946257)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617260679318) (lf 53332555817045) (lf 68726725247036)) (node (lf 972861642219094152) (lf 140200686117039) (lf 141302345490649) (lf 3326217)) (node (lf 12282290311) (lf 7315529805) (lf 15638257893) (lf 3293521))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 12953460909) (lf 990910679573217428) (lf 9445818464107210014928)) (node (lf 12147925139) (lf 16845856923) (lf 14832853205) (lf 69826371108926)) (node (lf 103364428988556) (lf 35738289143840) (lf 59930162520101) (lf 3227941)) (node (lf 127555161342088) (lf 7449747535) (lf 68726792429645) (lf 3342687))) (node (node (node (lf 84122371432581) (lf 1753174) (lf 84122371432581) (lf 84122371432581)) (lf 3959840787) (lf 122609976533143) (lf 1859795)) (node (lf 30238247673863) (lf 12685107381) (lf 69825498701903) (lf 141304358969537)) (node (lf 35736342700049) (lf 55531042021381) (lf 1062977070777794724) (lf 3211569)) (node (lf 11879686309) (lf 14966972559) (lf 139104127393965) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 4058562945784431820814) (lf 132505178579089) (lf 132507192058031)) (node (node (lf 13892722831) (lf 139652339056726) (lf 13892722831) (lf 13892722831)) (lf 1499191) (lf 1117015867454554264) (lf 16980598971)) (node (lf 12282159239) (lf 69823216705591) (lf 17114587351) (lf 3187075)) (node (lf 125906229436549) (lf 126457663250566) (lf 1044962122311188646) (lf 3293511))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 14698569875) (lf 62129722499121)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 4094124083) (lf 68725987057749) (lf 1153060609606910172)) (node (lf 118757524668552) (lf 17114325179) (lf 1153045214564942032) (lf 3227927)) (node (lf 127005338427527) (lf 3984911095072614285324) (lf 136905372803301) (lf 3277139))) (node (node (node (lf 11208351879) (lf 139650191573046) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 1761367) (lf 9445818464106941382832)) (node (lf 12147957909) (lf 68723839311931) (lf 139103322218701) (lf 140204578824383)) (node (lf 120958896734348) (lf 141300197744817) (lf 57731139018789) (lf 3211559)) (node (lf 163831125229612) (lf 7449862223) (lf 13429734148748914294828) (lf 3342691))) (node (node (node (lf 684626317392527492) (lf 1966192) (lf 684626317392527492) (lf 684626317392527492)) (lf 12148170899) (lf 999917878962077846) (lf 2039929)) (node (lf 47832446984199) (lf 12953559221) (lf 12913288357932669026382) (lf 141304224751857)) (node (lf 1297089473536073752) (lf 117111747289221) (lf 61029808365639) (lf 3227955)) (node (lf 12684992677) (lf 62128917192783) (lf 1135037413527748780) (lf 3342715)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 1728595) (lf 140203773452495)) (node (node (lf 13892968591) (lf 136354475212896) (lf 13892968591) (lf 13892968591)) (lf 34088551858214) (lf 6376087635) (lf 1144052860663316666)) (node (lf 1253401) (lf 11732696719070832541742) (lf 53332690051153) (lf 3260675)) (node (lf 56628540203047) (lf 181425459019852) (lf 62129454243941) (lf 3244363))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 11216124835161333678124) (lf 6174711890) (lf 508967238012370992)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (lf 4228341787) (lf 12839492374438441861204) (lf 1153060608667254972)) (node (lf 1532059) (lf 17114325167) (lf 6913040483) (lf 3162395)) (node (lf 11879637129) (lf 14832738501) (lf 1117024664621465828) (lf 3244381))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 51682885648406) (lf 1007667)) (node (lf 117110136316053) (lf 68723839311917) (lf 14832804045) (lf 1153061708313116862)) (node (lf 14966841499) (lf 140750441922748) (lf 468429893160960036) (lf 3326247)) (node (lf 1417261) (lf 14027448519) (lf 132507057823949) (lf 3309933))) (node (node (node (lf 95117487743109) (lf 117661971955796) (lf 95117487743109) (lf 95117487743109)) (lf 837769598330101906) (lf 119311441764505) (lf 17181909208)) (node (lf 10268893331) (lf 16980123837) (lf 15101321435) (lf 141304224686273)) (node (lf 55528894341157) (lf 125358017388676) (lf 495453140528414790) (lf 3309885)) (node (lf 15906349229) (lf 53331750395921) (lf 62129856897071) (lf 105562780467216)))) (node (node (node (node (lf 4630814725) (lf 136349643374616) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 6107619411) (lf 1144046262788341934)) (node (node (lf 792713258540826760) (lf 131956697071716) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617327796375) (lf 14967070875) (lf 68726792364093)) (node (lf 2147688456) (lf 106115691372719) (lf 53332622934096) (lf 3350935)) (node (lf 1324114369164140550) (lf 14631420108) (lf 1621357445551800420) (lf 3178833))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 16174686383) (lf 121510599237829) (lf 141303419363505)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 123709890978005) (lf 69826438225983)) (node (lf 10403094669) (lf 35738356260897) (lf 1876069) (lf 3293473)) (node (lf 96768164659336) (lf 15906480269) (lf 62129722662957) (lf 3211615))) (node (node (node (lf 1188959098322862084) (lf 136352327729216) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3959857203) (lf 119311441748119) (lf 67076786634802)) (node (lf 117110136283269) (lf 11658900734477227950124) (lf 53332690034775) (lf 141304359002337)) (node (lf 122058542629014) (lf 1613893) (lf 1062977070778040516) (lf 3260715)) (node (lf 4094009381) (lf 14966972615) (lf 132507057627309) (lf 3285391))) (node (node (node (lf 13758472325) (lf 131955623329876) (lf 13758472325) (lf 13758472325)) (lf 4026966066) (lf 136904298930389) (lf 8523849851)) (node (lf 12282175639) (lf 16980091053) (lf 140202833862863) (lf 141303956119745)) (node (lf 12148121765) (lf 56630687883271) (lf 131407277777095) (lf 3309887)) (node (lf 3288719399) (lf 12396644407632502292496) (lf 69826438291503) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 139647641436176) (lf 155655) (lf 155655)) (lf 7449468967) (lf 132505178595473) (lf 13503584176538181550126)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 99517749035156) (lf 1008925627905638552) (lf 13946306041455445753914)) (node (lf 12282159251) (lf 35738356211759) (lf 17114587355) (lf 9482770504547611443392)) (node (lf 15369281669) (lf 127007486173319) (lf 131407143297191) (lf 3293509))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 35737416622097) (lf 14295916691) (lf 62129856946225)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 104465886920854) (lf 68725987057755) (lf 141304224768189)) (node (lf 118757524684948) (lf 17114341567) (lf 141302345441489) (lf 3195149)) (node (lf 15503646887) (lf 6241755205) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 11879686289) (lf 972894631594852500) (lf 9445818464107210014896)) (node (lf 14295408787) (lf 9224227824150620029082) (lf 16980353243) (lf 141304358887647)) (node (lf 120956615032972) (lf 35738289045536) (lf 55531981545509) (lf 3309861)) (node (lf 127555161325704) (lf 6375989319) (lf 68726792429613) (lf 3195235))) (node (node (node (lf 9731907717) (lf 1835104) (lf 9731907717) (lf 9731907717)) (lf 11289668611578937106450) (lf 999917878962176198) (lf 1859763)) (node (lf 47830433718279) (lf 139100906021045) (lf 69825364451415) (lf 141304358904033)) (node (lf 53328528744465) (lf 1459212463857246212) (lf 1892455) (lf 3260721)) (node (lf 12685025453) (lf 16040714383) (lf 1135039063399366860) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1245208) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 1080987069898670284) (lf 140203907735759)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 34638307680295) (lf 6376104027) (lf 17114816731)) (node (lf 14429642887) (lf 69823216672815) (lf 17114587343) (lf 3195139)) (node (lf 1026919682631049348) (lf 647245) (lf 1071984270166769830) (lf 3342663))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 981902380739747986) (lf 508967238281003088)) (node (node (lf 369322658980085779) (lf 138554572243056) (lf 369322658980085779) (lf 369322658980085779)) (lf 4094124059) (lf 68725987057741) (lf 1153060609606910140)) (node (lf 155035032051730) (lf 12819292335) (lf 1153045214564909264) (lf 3277079)) (node (lf 127005875298439) (lf 14027432133) (lf 16175145189) (lf 3293523))) (node (node (node (lf 13355835527) (lf 1572928) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 52232641470535) (lf 9445818463007429755056)) (node (lf 14295441557) (lf 68723570860085) (lf 15101305037) (lf 1153061709118554334)) (node (lf 10403111055) (lf 141300197728433) (lf 59930162274341) (lf 3227943)) (node (lf 1433773) (lf 6375989263) (lf 13429788193594314162220) (lf 3228009))) (node (node (node (lf 1155085) (lf 2031736) (lf 1155085) (lf 1155085)) (lf 12550856883) (lf 999917328870719638) (lf 141303956185305)) (node (lf 10256632912558071889926) (lf 139101174472885) (lf 12913288357382577635406) (lf 141304224751841)) (node (lf 1297089473536073744) (lf 125907840311429) (lf 61029808365607) (lf 3309875)) (node (lf 11611185293) (lf 53331750412305) (lf 1957999) (lf 83572547584016)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 5839167571) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 34088551858198) (lf 6376087579) (lf 2072701)) (node (lf 2147688470) (lf 106115691405495) (lf 53332690051105) (lf 3293443)) (node (lf 56628540137479) (lf 1695949) (lf 66527500755045) (lf 3260747))) (node (node (node (lf 2617319431) (lf 139650057355316) (lf 2617319431) (lf 2617319431)) (lf 11216124826914795126800) (lf 5704925252) (lf 508966138500743216)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 8254906427) (lf 12839492374438441861196) (lf 2089087)) (node (lf 1794203) (lf 9371810785588751548590) (lf 194620404039779) (lf 3293467)) (node (lf 11879620745) (lf 15906480325) (lf 1941613) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 125357211287616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607889) (lf 47834259308566) (lf 811091)) (node (lf 12147925125) (lf 68723570810925) (lf 16980353237) (lf 1148555359906676926)) (node (lf 12819030159) (lf 1153027620231151792) (lf 486445941139210276) (lf 3162411)) (node (lf 3288703013) (lf 14966989007) (lf 132507057823917) (lf 3342701))) (node (node (node (lf 11611021453) (lf 123159530176596) (lf 11611021453) (lf 11611021453)) (lf 1482805) (lf 136904298930391) (lf 16712007896)) (node (lf 100615582834835) (lf 12685058221) (lf 123710025162959) (lf 141304224555201)) (node (lf 55528894275589) (lf 1630279) (lf 495453140528414758) (lf 3326269)) (node (lf 15906218125) (lf 62127843418129) (lf 69826572574799) (lf 1179664)))) (node (node (node (node (lf 9463472261) (lf 138548666662936) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 5839151123) (lf 1080995317645164718)) (node (node (lf 936828446616682632) (lf 136354743648356) (lf 936828446616682632) (lf 936828446616682632)) (lf 105015642742935) (lf 16846119067) (lf 68727664902236)) (node (lf 119307280507029) (lf 12953575607) (lf 53332622934048) (lf 3178761)) (node (lf 12282355879) (lf 1679437) (lf 1621361844068098150) (lf 3211601))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 121510599237781) (lf 132507191877809)) (node (lf 10268876947) (lf 12819325083) (lf 139103322218715) (lf 69827176546398)) (node (lf 12684845205) (lf 35738356162593) (lf 57731139264581) (lf 3326241)) (node (lf 127555161342116) (lf 1695823) (lf 68727060930637) (lf 3244383))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 122610110881991) (lf 2056419)) (node (lf 1237015) (lf 106115557187765) (lf 69825498701915) (lf 141304359002305)) (node (lf 122058542629006) (lf 55531042086981) (lf 1062977070778040484) (lf 3309867)) (node (lf 7315234853) (lf 16040714439) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 13758734477) (lf 136353669906516) (lf 13758734477) (lf 13758734477)) (lf 3557179428) (lf 123709622493337) (lf 8389615707)) (node (lf 14429659287) (lf 9298023808194401697964) (lf 15101321423) (lf 141303419248833)) (node (lf 11611185285) (lf 1468220762757849094) (lf 128108608413863) (lf 3326271)) (node (lf 4228259887) (lf 12396716465226540220432) (lf 61029808201775) (lf 125353990062096))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 4228243471) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 846776247694688404) (lf 1117012018962530456) (lf 17114833147)) (node (lf 14429642899) (lf 69823350956087) (lf 140202699579599) (lf 9482761497348356702400)) (node (lf 99517413499013) (lf 127008023044231) (lf 1071984270166999238) (lf 3211591))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 14698602707) (lf 62129856716849)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 68725718605909) (lf 139105067180221)) (node (lf 972861642219094152) (lf 12819325111) (lf 1013431976714764496) (lf 3293455)) (node (lf 15503515783) (lf 7315497029) (lf 16175145191) (lf 3162451))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 16174686381) (lf 990909030104334484) (lf 8892402629997261095088)) (node (lf 117110136283283) (lf 1548349) (lf 139103322218709) (lf 141304358887615)) (node (lf 120958896783508) (lf 35738154827808) (lf 59930430971973) (lf 3326245)) (node (lf 385069) (lf 7449731143) (lf 13429788193594314358860) (lf 3228003))) (node (node (node (lf 10268778629) (lf 1867876) (lf 10268778629) (lf 10268778629)) (lf 12282405043) (lf 999917878962176150) (lf 1728691)) (node (lf 47832447000599) (lf 16980091067) (lf 69825364418639) (lf 141304358904001)) (node (lf 53330676293657) (lf 1459221259950268420) (lf 61029942616135) (lf 3309873)) (node (lf 11879686285) (lf 8781650092566125265038) (lf 1080994217999302828) (lf 3277179)))) (node (node (node (node (lf 9798992004) (lf 116558433779736) (lf 9798992004) (lf 9798992004)) (lf 12819243183) (lf 1080987069898670224) (lf 140203907735727)) (node (node (lf 11745222791) (lf 126458870415456) (lf 11745222791) (lf 11745222791)) (lf 34638307680279) (lf 6241869907) (lf 17114816699)) (node (lf 14429905047) (lf 11732417495893935570990) (lf 9371954918371161194702) (lf 3227907)) (node (lf 1368103) (lf 745549) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 1744981) (lf 508967238281003056)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 8254890043) (lf 68725718556749) (lf 1153060609606779068)) (node (lf 155037179789339) (lf 140200551833775) (lf 1153045214430691536) (lf 3293463)) (node (lf 1035927981531652230) (lf 14832771277) (lf 16712016101) (lf 3342675))) (node (node (node (lf 11208417415) (lf 116561118134336) (lf 11208417415) (lf 11208417415)) (lf 12953460881) (lf 52232641372183) (lf 1007715)) (node (lf 99516071190661) (lf 35738221977645) (lf 16980386013) (lf 1153061709118554302)) (node (lf 14966546583) (lf 106115624304816) (lf 486445941139456068) (lf 3260711)) (node (lf 1532079) (lf 7449731087) (lf 13429788191944442740780) (lf 3178861))) (node (node (node (lf 1206988890464952324) (lf 2064508) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12282388627) (lf 123709622509781) (lf 140754200363224)) (node (lf 10256777027746147745798) (lf 12953559213) (lf 123710025195735) (lf 141304224751809)) (node (lf 1351717) (lf 125908377182341) (lf 56631493189671) (lf 3178813)) (node (lf 15906218149) (lf 62127843434513) (lf 69826572574823) (lf 98965710602256)))) (node (node (node (node (lf 2483134469) (lf 126454038577176) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 6107603027) (lf 131407143362735)) (node (node (lf 2951623176328392572936) (lf 139653010145376) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 30239925518358) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 1677901832) (lf 12953575611) (lf 53332689952801) (lf 3318163)) (node (lf 1324087980348203014) (lf 1794253) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 12953460911) (lf 6174711876) (lf 141303419363565)) (node (lf 14161207443) (lf 12819341499) (lf 12839492372788973043788) (lf 69827243663423)) (node (lf 12550627475) (lf 1581121) (lf 15504023779) (lf 3326235)) (node (lf 15637815461) (lf 13758931085) (lf 68727060930661) (lf 3293533))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 51682885550102) (lf 811059)) (node (lf 14295408773) (lf 11658630518499585720364) (lf 16980353229) (lf 141304359002361)) (node (lf 104463940632718) (lf 140750441922736) (lf 128108474179749) (lf 3195179)) (node (lf 4094042157) (lf 16040730831) (lf 139104396091597) (lf 3211631))) (node (node (node (lf 13758505101) (lf 125358553464916) (lf 13758505101) (lf 13758505101)) (lf 33538661834789) (lf 123709622509721) (lf 140754200363224)) (node (lf 118207768879251) (lf 139100905971885) (lf 140202833862871) (lf 141303956250849)) (node (lf 1315079681447600132) (lf 56630687948871) (lf 468430992672604198) (lf 3211583)) (node (lf 8707709976289488437388) (lf 62128917192721) (lf 69826572574767) (lf 116557896908816)))) (node (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 12470404365078758055954) (lf 1144046262788145326)) (node (node (lf 936845489248256140) (lf 138553766936676) (lf 936845489248256140) (lf 936845489248256140)) (lf 104465887019174) (lf 9224371956933029675162) (lf 68727664902204)) (node (lf 119307280507017) (lf 140200686117047) (lf 53332622835744) (lf 3227913)) (node (lf 11745419399) (lf 5436448837) (lf 132506789404901) (lf 3244369))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 119311307415701) (lf 141303419347121)) (node (lf 99516071190675) (lf 16845889723) (lf 15101305051) (lf 69827176546366)) (node (lf 12684845197) (lf 35738221944865) (lf 57731139264549) (lf 3178789)) (node (lf 1044931881714614408) (lf 5436465223) (lf 68727060930605) (lf 3293535))) (node (node (node (lf 9731907719) (lf 139650862661696) (lf 9731907719) (lf 9731907719)) (lf 3959873587) (lf 122610110881943) (lf 2056403)) (node (lf 30238247673875) (lf 12953559227) (lf 53332690001999) (lf 141304358969585)) (node (lf 122058542596238) (lf 46734412128261) (lf 1044961022799544484) (lf 3326251)) (node (lf 7315365933) (lf 13893165199) (lf 139104127590573) (lf 3342703))) (node (node (node (lf 918828891648401540) (lf 138552693194836) (lf 918828891648401540) (lf 918828891648401540)) (lf 4026966052) (lf 136903762026649) (lf 8389615675)) (node (lf 100615582834823) (lf 1564735) (lf 17114603743) (lf 9482770506747171700960)) (node (lf 15369347237) (lf 1468229558850871302) (lf 131407143526599) (lf 3350935)) (node (lf 7449485359) (lf 12396716473473078771728) (lf 69826438094895) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de1bb84df08a1 0x22e642185971089 0x3540c382f50511 0x22ee13382a0830f) (w 0x22f606a81810511 0x114a45fc67b0d81 0x7b40a148c1882a 0x194421848c383d6)) (q (w 0xc8c0e848c58d3a 0x194436048c78632 0x232e12c827a9193 0x5e2466c50708c9) (w 0x87c04a48cf8e7e 0x234e332858891a3 0x1afa46ac0e70229 0x5ec2f348d78bde))) (q (q (w 0x10e41da82870306 0xac1b948d98cce 0x1aac22084430ba2 0xa5246dc4230d12) (w 0x13cc1cd48dd8ca6 0x196422948df89fa 0x238e062800e91c3 0x239622084430056)) (q (w 0x1aaa473c2590529 0x9bc19a48e98d0e 0x105421948eb84e2 0x23be07e846691db) (w 0x23c605f80cf001d 0x3cc479c0f9001d 0x1d3a47bc07111eb 0x1b5c474474f8fb6)))) (q (q (q (w 0xc5c19081d091f3 0xc862998572862f 0x2034436847f10c1 0x21b4240886491f7) (w 0x1b7435748fd901a 0x34c22148ff8d0e 0x1b8c36b885c9203 0x22d4377885e9207)) (q (w 0x174447449039206 0x241e3f28790920b 0x23fa484c6870d5d 0xccc0e8490b85da) (w 0x219423e8860921b 0x219423b8862921f 0x244e32a84509223 0x2456192831d1095))) (q (q (w 0xa8248bc3310549 0x217c41b89198662 0x247633d86bc9237 0x114448fc6510d79) (w 0x248e20a84349243 0x1ab2492c67b0d7d 0x99c48c49278d0e 0x24ae0bd81d09253)) (q (w 0x19ec496c3070d81 0x24c60d38054925f 0xb12499c6db1211 0x165444649358d16) (w 0x24e612181d0926f 0xa4a49dc25904f9 0xd62101c2070406 0x16d4358493d84a2))))) (q (q (q (q (w 0x1b5c438493f8942 0x20924a1c86f1283 0x251e430894581a6 0x1cba4a4c5d10d65) (w 0x1984356472f8e2e 0x1d743e087969297 0xa8a4a6c1cb0726 0x9ac141494f8346)) (q (w 0x3a4a9c0c712a3 0xf3c4904955818e 0x9441a843c98792 0x255e17686ae9243) (w 0x1aba4acc32506ad 0x1d7a4adc4a1058e 0x110a3afc1cb0e36 0x68c152495d8842))) (q (q (w 0xa824b0c31d12bf 0x68c02a496384de 0x259e17c86ae92cb 0x23ba4b4c68b03a1) (w 0x1f8439548ef8a16 0x25ae2f786c28e57 0xe6a4b6c4d50885 0x1cc24b7c4c309a6)) (q (w 0x78c0e847318e36 0x135c2eb86b292e3 0x25d623c886292e7 0x25de40c85991029) (w 0x9bc4bcc1310175 0x16324bec0c512f7 0xbe4141497f834a 0x260e0ce82a49303)))) (q (q (q (w 0x111a194c32903a1 0x19c24c2c2870cce 0x12ac40e49878dae 0x262e18e82a09313) (w 0x263612886f306b1 0x1b024c7c4f908d5 0x199c15149918d02 0x2656344849e9327)) (q (w 0x10d24cbc4c50735 0x1d740e549998cb2 0x1c5e0e987170ebb 0x5624cdc4cf12cd) (w 0xecc1cd499d826a 0x10ac09c849e933f 0x90c0bd81c48273 0x268612883568857))) (q (q (w 0x268e2ec82470c99 0x3a4d2c8c908a5 0x70a4d3c10101ee 0x99c4c049a9846e) (w 0x3fc07a800e9303 0x26b617983589357 0x23924d7c38110c5 0x142c43848e592de)) (q (w 0x26ce06d89549363 0x30400749b5904a 0x1a824dcc0d1136f 0xc1c14949bb8cf6) (w 0x854106834e937b 0x270605e800e937f 0x32409549c38192 0x271e1da85e8938b)))))) (q (q (q (q (q (w 0x55c1ed849b0a1d 0x1a44334449b82be 0x1a4632c827a8a1f 0x27261c989070fad) (w 0x273618489cb8c02 0x14c1c4842111c9 0x273e329892c91cb 0x274e27089d1937a)) (q (w 0x1c3a4eac6870d99 0x7bc2f449d78fc2 0x7124ecc55b0abe 0x17a44edc1e903de) (w 0xb9417b81d093bb 0x1c4eb879293bf 0x24ac14249d78726 0x278e12c827893c3))) (q (q (w 0x15424f2c7e10f25 0x99c14249e78c9e 0x27ae270845093d3 0x27b609a84c5093d) (w 0x15724f7c3070689 0x1a2c33449f18bba 0x27d632b829293e7 0x7424fbc2590525)) (q (w 0x265a4fcc2e705f6 0xaf419a499789ae 0x1c6219ac15f02b2 0x18fc4e347198e36) (w 0x15740e2855f03d2 0x19542a7463f8306 0x7ac0e8471b8862 0x22ec1428283064e)))) (q (q (q (w 0x30c00749fb84ce 0x9b433449fd81aa 0x2546061895093ff 0x2602500c8bd001e) (w 0x9b40e84a038186 0x281e06a8980940b 0x1a72504c41508a1 0xc1c4fb4a0b8cf6)) (q (w 0x283e3448668941b 0x1b32508c31506a5 0x59c28e4a138a16 0x285e1ed8388942b) (w 0x286642085b71089 0x19141e985db0735 0x15f433845db8c96 0x192c0f486429437))) (q (q (w 0x287e22e86cc943b 0x17aa510c1a51075 0x742511c643143a 0x39c22b4a258d1e) (w 0x16fc34f4a2789c2 0x28ae312869e9453 0xc5a516c9d31071 0x28be1ac835705de)) (q (w 0x1482518c3f70a3d 0x16d434e4a3387d2 0x72a51bc55d146b 0x1c3c38887598eb2) (w 0x1c3c0034a39800e 0x1964219470f8e22 0x4cc0ad471184fa 0x219c2db886a9477))))) (q (q (q (q (w 0x143e213850e947b 0x1f7a51fc2d10d41 0x37408a4a418ebe 0x29161d3869c9487) (w 0x1964523c4ab0865 0x20e2524c18f0526 0x6944104a4b834a 0x29265248a4a949b)) (q (w 0x6a4527ca050541 0x22ec230867494a3 0xbfc18388251072 0x19ec2be8a3f1492) (w 0x99c1404a498956 0x22f4135800e94a7 0x6840e84a558506 0x296617f86be94af))) (q (q (w 0x296e1118625069e 0x156a52ec1330291 0x297e255867b146a 0x29861ad84ab086d) (w 0xd8c4334a5f94be 0x29962db869c94c7 0x299e33d886710d6 0x299a534c24f069d)) (q (w 0x299e42684ab0df2 0x29242c1857d14be 0x6245294a5f9436 0x29b61da837094d7) (w 0x15742af8a6f8046 0x29c634a81830c7e 0xb44539c65304f5 0xb444654a3f947e)))) (q (q (q (w 0x213453bc83914eb 0x21c253dc82514f3 0x69453d8a7d8dc6 0x160c2be8a5f14e2) (w 0x213252fca1b085e 0x194434e4a718dc6 0x194c34e4a7b8866 0x2a062558a7a94ff)) (q (w 0x2a0e43588670b6e 0x21c2542c64f0a9d 0xe4a543ca830dbe 0xb740e847938f26) (w 0x2a1c5248a669513 0x742524ca5f1436 0x295452fc2f505c6 0x198415d89e094cf))) (q (q (w 0x2a1e0d08a6693c3 0x10c4545c6510d41 0x1a1c50f866e951b 0x127a50fc87110de) (w 0x1a342828a8f826a 0x16142be8a1e9523 0x17842ae49439286 0x287e0f582828bc3)) (q (w 0x5ec13589f303a1 0x20e449d882493e7 0x14c00789f31527 0x6840d2816f0b06) (w 0x27cc0c08a9293e7 0x5bc33a8459034a 0x1bac33849f38afa 0x2a56375886a9527))))))) (q (q (q (q (q (q (w 0x19a254bc6ef0ce1 0x20e2352c2810d4a 0x95c426818f137a 0x2e413946a58d4a) (w 0x26f412c88248173 0x1164352884d1072 0x6942c1818f0cea 0x16a22cc57d152e)) (q (w 0x1c384870b0e3a 0x1c761fb87f48d4b 0x116254bc5030735 0x19c4524894313e6) (w 0x1c40a544598afa 0x27ce09982c49287 0x10d254cc5df0ab9 0x194c3604a9b86b6))) (q (q (w 0x1c2c3848006953b 0x1c2e098815a8e13 0x21ba54fc31d069d 0x115222cca4908b2) (w 0x13845044a4981ce 0x2a8e06e84569543 0x23b2552c67b14c9 0x12ac28e4aa78956)) (q (w 0x2aae24286749553 0x1164217857d0a22 0x280617c8a0088b3 0xe6a556ca0d1079) (w 0x274c5264aaf826a 0x1a1c36749d3906a 0x18041818a40949b 0x2ac635e86c10412)))) (q (q (q (w 0x2182559c259052d 0x2ab44144ab588b2 0x2ade270818f10a2 0xecc55cc4c10735) (w 0x2ae255dc4450886 0xac2208abd89a2 0x119c55d80af001e 0x14c1c084710842)) (q (w 0x69426c86ef156e 0x2adc4e88838956f 0x2ad4377884d031e 0x286c4a08a1b034a) (w 0x6844ef8a5493a3 0x274402989b3156f 0x109400749d1956a 0x14c4d98a869577))) (q (q (w 0x115432c82969367 0x2afe1b7855e950f 0x2182560c65908a9 0x1b5222cc4591366) (w 0x136423349b38662 0x2b1623886749587 0xe22563cab50afa 0x37424d4ac980a6)) (q (w 0x2b2e149829705fe 0x2b22566c131028d 0x20345638a27135e 0xf7c1c44ac786ea) (w 0x2b1e5638838959f 0x1a82568c075013d 0x1cca569c27b0ca6 0x11c447247338fc6))))) (q (q (q (q (w 0x1c5c51248e59592 0x12941c981a10f2e 0x1b5433c86a1095a 0x27dc17f83050602) (w 0xef41688585031e 0x39c543471787b6 0x23941c087171116 0x2b1c55a818f06ea)) (q (w 0x2744437880d1072 0x1c5e5638a7d109a 0x19a2126c24d013d 0x25e2472c42504de) (w 0x10944be49d1818a 0x29f619586d492fb 0x11640d287171049 0x1dc20644599436))) (q (q (w 0x208a38bc09b0142 0x20a437786d713a6 0x19d423c818f1066 0x2ada4e9c4590afa) (w 0x21bc22c805311e2 0x274e2be867113a6 0x19d255ac0630139 0x11e433a4ab788fe)) (q (w 0x2b2622c857d158f 0x63c556818f1459 0x28b656481a513a6 0x19c4556c6ef1099) (w 0x2b2a516c57d145a 0x14440c7884b04b2 0xf7c36b81a513a6 0x28b433880530712)))) (q (q (q (w 0x51a4e9c57d1592 0x274c4374a2d826a 0x4ac03388f493a7 0x1be44574acb824a) (w 0x29043004ad590be 0x2b66210846695af 0xb0e16182c10cd1 0x1a7a56dc463142d)) (q (w 0x1eea56ec5bf05aa 0x13b4483c393120e 0x2ad60388ab495bf 0x29f217ec2b905f9) (w 0x19c0074a7d8d1e 0x484571c13115c3 0x115406e815915cb 0x2b9e02989c306ea))) (q (q (w 0x2b9a574c0dd08a9 0x14c1c483db07be 0x252573c863082a 0x4c40ac4aeb842e) (w 0xf7c55a800f11ea 0x116255ac3db07a6 0xfdc2904ae795ce 0x2b964e18ae495db)) (q (w 0x2a1a567c053159d 0x27dc17f815f01ba 0x2a1e5678375031e 0x11642be8ab71441) (w 0x21ca510cae7150e 0x11642be8a21156e 0x2b1c0298a1715ce 0x1482439c4590afa)))))) (q (q (q (q (q (w 0xe2250bc3f702d2 0x14c0b487ef156a 0x7140f6809a9443 0x2bb43f7824500d2) (w 0x136453e81d1159e 0x20c40d08a211552 0xdd455088350dbe 0x209c4e984ab0b0a)) (q (w 0x20a42be8459156e 0x20d2510c8731592 0x288441186e313d6 0xdd44148827082a) (w 0x116455b8ac910e6 0x26fc53348298afa 0x1884381887385d6 0x14c47886950a22))) (q (q (w 0x26fc4f58ad4937f 0x21ca4dfc375082a 0x2a22439c05311e2 0x21cc4284a2185d2) (w 0x2b2422c8829137e 0x9ac57049bf93a6 0x2a1e14281c514cf 0x213a4dfca71137d)) (q (w 0x20a455b89bf10e6 0x2182439c4590afa 0x15f422c89bf956e 0x2a264ba867494e3) (w 0x1b7c5448aa110e1 0x7ac0f28a869513 0x1c0c36a82b703a2 0x29c40d089e11512)))) (q (q (q (w 0xf6c439833714aa 0x2b2441488f10712 0x16142be805306ea 0x274c34a84590a22) (w 0xf7c55741eb9436 0x116646f815f02b6 0x286c43886e110c9 0x3ec150457d83d6)) (q (w 0x21ce32b85509053 0x23c632583b10c89 0x15ca4e9c3810909 0x19ca4f0c4550caa) (w 0x78c1404a1b88ea 0x29560f486ad0cc2 0x282538c09302b9 0x17bc35e4a878112))) (q (q (w 0x2ad623d86729513 0x1694564c6f70ce1 0x2b5603a814a959f 0x286a573c61503a1) (w 0x13d42324a1b8df6 0x109c277846495df 0x2bce084800e95e3 0x2bd616f82ef03a1)) (q (w 0x158257bc4ff0da1 0x14cc2ba4af986b6 0x246e06e891a95f7 0x2bf602880530545) (w 0x187a57fc16f0511 0x17ec4a64b0187ba 0x14dc2c44b038bf2 0x2c1e2f78afa960b))))) (q (q (q (q (w 0x33c09580210509 0xd6418d8af49613 0x2bd45084b0b86ae 0x2c2c125823f03a2) (w 0x2c3632785729423 0x14b2587c4f90a59 0x1a7a27ac40109ea 0xdd42c74b118b6e)) (q (w 0x49258ac5ed1627 0x19d258bc129003e 0x169433b4b198b42 0x2c7606582889637) (w 0xd4c1ac8249062d 0x2c860448220963f 0xc5418d824b03a1 0xa7a591c35306b2))) (q (q (w 0xc7c14f4b258352 0x2b662378ad8964f 0x1ab2594c133028d 0x83c4b84b2b8ba2) (w 0x2cb6023858a92e3 0xa0c144826912e1 0x34c2224b2f86b2 0x2cce32e86ce9663)) (q (w 0x19941404b358b1e 0x2ce63328284966f 0x14ba598c4211661 0x1c640034b3b8762) (w 0xb1c17f83528e33 0x2cfe11f8a20967b 0xd641ab831b1441 0x2d0e044815e9683)))) (q (q (q (w 0xa12194c32f0651 0xfa42964b458316 0x22ec10a82a28a5b 0x287c1424b4784ce) (w 0x2d2627b8466943f 0x2d2e0c782ff0549 0x2bfa5a6c5ef0c5d 0x17b436a4aff858e)) (q (w 0xa9410b815e969f 0x8341524b51865a 0x2d56299857696a7 0x1b3a4fdcb4713f5) (w 0xc5c1ab4b57944a 0x13e027829e96b3 0x28925adc4c70885 0xb840e84b5d8426))) (q (q (w 0x84c5264b5f85e2 0x14dc2c34b6196be 0xc6c5a9835696c7 0x2d9618e82a496a7) (w 0x1b4c368860f1449 0xe4c4f2878296cf 0x16dc2de89e586ce 0x99c07d891896d3)) (q (w 0x2db64868b6696d7 0x2c8e5a08b3f1645 0x2cfe174824b06b1 0x28940e8832b0da1) (w 0xbb459783529683 0x23461f288d0965f 0x2e2025c04b15d5 0x11cc59840b98582)))))))) (q (q (q (q (q (q (q (w 0x258608589608583 0x246a52ac2f714a9 0x164c583491b81ce 0xf2627383c895d7) (w 0x1a1a6c34d16c1 0x1c3400347158e2a 0x1e38980068e1b 0x72a389c7550395)) (q (w 0x1d6c0e547558eae 0x1d5e3b582648397 0x9923adc76d04c9 0x1e3c1c942658ed2) (w 0x1dae3c883928ed3 0xe4a3b6c7950725 0x1e641c9478f8f2e 0x1e463d6841e8727))) (q (q (w 0x107a3cac7a9083d 0x1ebc20f47978f56 0x107e3d3841e8f33 0x14d23d3c7c70a69) (w 0x1f1429a47a98f96 0x14d63e485348f57 0x1a123d6c7e70d09 0x1fa434247af8fd6)) (q (w 0x1d263f187488d0b 0x992389c7e30e25 0x1f8c3b442658fc6 0x107e3f1841e8ed3) (w 0x1d02392c7e50e49 0x1f9438647418fca 0x1d563f287548e1b 0x1eaa3b5c7e50ed5)))) (q (q (q (w 0x1f8438f47ab8fca 0x1d0e3f087428e3f 0x1e0a3a6c7e10e99 0x1f843c447838fc2) (w 0x1f163f087cc8f13 0x1e523abc7e10ead 0x1f843d347958fc2 0x1d963ed87648f4f)) (q (w 0x1a3d0c7db0f41 0x1f6c0e540078fb6 0x1db63ed876c8397 0x1c9a390c7c10e41) (w 0x1f0439a47278f82 0x1cee3e0873a8e6b 0x1e2a3c2c7c10f09 0x1f043d1478b8f82))) (q (q (w 0x1ede3e087b68f47 0x1c523dfc7c10f7d 0x1f043c747158f82 0x1e463e087908f1f) (w 0x1d1a3bec77f0ef9 0x1dfc39b47478efe 0x1d4e3bf87528e6f 0x1dd2391c77f0e45)) (q (w 0x1dfc39e47758efe 0x1dfe52882a48e7b 0xd323e0c39711b5 0x16bc31f43498692) (w 0x18fe32b827c869b 0x1f1e12e825b1471 0x1aba3e4c1a50b15 0x1f362f387cb83e6))))) (q (q (q (q (w 0x1f6e0c1826b0509 0x19123f0c3290541 0xd123f1c5a70c0e 0x60414247e5845e) (w 0x20b23f4c2670fcf 0x21123f5c8310b32 0x219a46dc8410b32 0x166443d4a518b32)) (q (w 0x16644514b0790ee 0x68c0074b318b2a 0x1f363e686aa96c3 0x2d725b7c441076a) (w 0xd4c36886d303ca 0x142c5aec32506ae 0xd24191835696e3 0xc6c1ab432396be))) (q (q (w 0xc8e19183528693 0x19e42c785ed0d7d 0x86c04d4b738cba 0xa41404b75841e) (w 0xd963c0836496ef 0x2de62a8864f0d39 0x2dee20c841713ad 0x9ea5bec4d908d9)) (q (w 0x7a44b44b7f9332 0x19ca4b4c6b30d5e 0x1a1c3684b8188e2 0x92411e81d09707) (w 0x2e1606f870e8493 0x163a5c3c2ff069d 0x13744c84b898c3e 0xfac1f883929323)))) (q (q (q (w 0x2e362dc83929717 0x11a25c7c5b90c59 0x24fc31a4b918cbe 0x9a44f9493f8a42) (w 0x140c21389ec9727 0x41c05d49ed8d12 0x30c098826b0852 0x3c4003872c972b)) (q (w 0x1e3c3e985ce972f 0x2e6e1d384369733 0x37c5cec2610529 0x262e087898a973f) (w 0x2e8625184dd0a39 0x179a5d1c01b086d 0x14041cd4ba58772 0x2ea632c8294974f))) (q (q (w 0x1aba5d5c5410cb5 0x72c3b84bad8d16 0x57a16dc2db0ee3 0xc945c14baf8106) (w 0x110a5d8c6dd0a16 0xee43574bb381b2 0x2a5e2848a96976b 0x2ede29985ef0ae5)) (q (w 0xa4a5dcc54d0c69 0x1b745c14bbb8ca6 0x2efe2da862c977b 0xc3a5e0c32506a9) (w 0x2eba5e1c77d0d06 0x1d404d4baf821a 0x14825e3c083178b 0xf2c3164bc987e2)))))) (q (q (q (q (q (w 0x2e160718b849797 0x14825e6c5ef0c59 0x19ec5884bcf8956 0x1c4c3b782d697a3) (w 0x16dc2558b7885af 0xc440e5877897a7 0xdca5ebc2a917ab 0x111c1db8bd9804e)) (q (w 0x2f7606c814b17b7 0x1b525efc67f0d41 0x4340074be1864a 0x4445794be3820e) (w 0x7f40ff86be95e7 0x7f40ff86c297cb 0x1da43e785cc97cf 0x2fae0ec83a317d3))) (q (q (w 0x2f925f4c1d917d1 0x2eee0fe81fb1776 0x1e6a5e0c6e71781 0x17325f6c3fd0ed2) (w 0x99c14145cd83b2 0x2c861968b2097df 0x2e0a5f8c6d913a9 0x1b645c14bf38662)) (q (w 0xac43ab875897eb 0x2fde299865a8eaf 0x1c6a5fcc1d70d45 0x2f7a5fdc5c306ba) (w 0x142c42f4bfd8596 0x300601e857697ff 0x300e0ff81fb15f5 0x2dea602c5330aa1)))) (q (q (q (w 0x301e219843706ba 0x30261e283cb0ae5 0x3002605c2ed17dd 0x142c3684c018076) (w 0x22d2606c6870662 0x181c3254c0f8a16 0x304e299854e9823 0xff260ac2ed14a5)) (q (w 0xd4260bc391071e 0x1bcc4224c19863e 0x155260dc849106e 0x1afa60ec3a50752) (w 0x19843574c1f861e 0xea45f44c21850e 0x308e3af87d497d3 0x1a0c36045cd8b9a))) (q (q (w 0x1b7442c4c258606 0x1bcc4574c278db2 0x22d2614cc2710be 0x30a4456885d0dce) (w 0x30ae2998c009853 0x1aaa616c421088d 0xf0c35e4c2f8b6a 0xd0a618c4e30a3e)) (q (w 0x150c32d4c338606 0x30de016800e986b 0x2fe261cc0ab0865 0x181c3834bf983b2) (w 0x111a61dc6d10daa 0x1b0261ec42101b2 0x43c1534c3f85fe 0x310e26c846a9883))))) (q (q (q (q (w 0x1c6a622c66708cd 0x310a38dc39f0746 0x138c3604c4386ea 0x312634186be988f) (w 0x249a625c60d13a9 0x313e17b8c4d8bb2 0xf9a52cc5ed14b1 0x22c20286090702)) (q (w 0x13544014c518a12 0x315636c890898a7 0x315e1cf83a31189 0xc945b3824b06a9) (w 0x1f4c2e54c598dce 0x17640fb4c5b8f1e 0xb2c6194c5d80ea 0x317e18483449867))) (q (q (w 0x318630581a90b11 0x11b2631c7790625 0x30944a64c658842 0x31a634586b098cf) (w 0x2d5a4e7c9cf0529 0x1b9c125823f118e 0x31ae19286d296af 0xd52636c6890735)) (q (w 0x17b435e425584aa 0x31c63c6837c98df 0xdca639c37508d5 0x31d622184450766) (w 0x1472005c00b018e 0x8745a04c778782 0x313e6278b8313aa 0x7444ef85d90d59)))) (q (q (q (w 0x110c4cf844498f3 0x31ee1998b66933f 0x31f627184dd0f1d 0x31fe27184dd0f25) (w 0x11b2276c48d09d9 0x142c4404c818cc6 0x108423884429907 0x321e0878918990b)) (q (w 0x1472644c6d7124d 0xf4c2064c8b8942 0x323e1f98520991b 0x92e125823f03a1) (w 0x162a648c6610509 0x2122649c46d0cc6 0xbac1444c958956 0x32661cf854e992f))) (q (q (w 0x273a64dc67d0d39 0x2ddc14149cf860e 0x327610e861c96ef 0x322264fcb8313aa) (w 0x10a40074ca1976a 0x288e3068a229947 0x23a2652c0770295 0x27a653c5d709a2)) (q (w 0x1b3a654c2410112 0x2c92655c60f0666 0x297c1414b25865a 0x20c04d4cad81b2) (w 0x32c61eb861e995f 0x196a659cc030689 0x8ec0e84cb58926 0xed41b94cb7848e))))))) (q (q (q (q (q (q (w 0x3026604851e9973 0x1f4a65dc03f06f9 0x32f62e583670f0a 0x32fe2e1835d1189) (w 0x6fa63bcc770a41 0x64c1494cc180ae 0x65414b4cc3860a 0x1d6438a8b85198b)) (q (w 0xefc2b94cc78eba 0x30266048cc98786 0x3a665c071001d 0x333e02f8ccd80ca) (w 0xa7a668c22b068d 0x16d43514cd3833a 0x335e280846499ab 0x162266cc363086d))) (q (q (w 0x15f635a85870afa 0xe2a66dc2d10d3d 0x12ec1cd4cdd87ba 0x2b6e0288ada99bf) (w 0x3b2670c4790ce5 0x662671c0070e5a 0x32c1414ce581d6 0x56410d809499cf)) (q (w 0x17bc48e4ce982b6 0x33b630e86ce99d7 0x19ca677c6ed0ce5 0x16dc3174cf18dc2) (w 0x33d637a8b2e99e7 0x112267bc4d908a1 0x17443554cf9898e 0xc8e18f832299f7)))) (q (q (q (w 0xe2a5abc60716ad 0x1145964cfd808e 0x33fe2408cf0965b 0x2932191c6dd0645) (w 0x18c0954d018dba 0x341637786729a07 0x11a423383db0715 0x3e40944d078852)) (q (w 0x10c0954d0980ba 0x2b6c59a4d0b824a 0x2cd659c855e95b7 0x3436384878106cd) (w 0x1ac2468c8d10da9 0x2540af4d0f8bbe 0x234633088d09a23 0x1572689c2ef069d))) (q (q (w 0x162268ac5d50312 0x157268bc58703d6 0x16ac3384d198a6e 0x18c0904d1b8dbe) (w 0x10842344d1d8192 0x99c02788ba9a3f 0xb7c1248a2e809f 0xbcc26a88fe9a43)) (q (w 0x168429b8d169a47 0x349e3778b809a4b 0xf42694c5f50d79 0x348458f43c98792) (w 0x2c7e237895c87a3 0x2d12535c2f514d5 0x164c2a84d2181aa 0x53c0a24d2b8a66))))) (q (q (q (q (w 0x129426d851c829f 0xb4c5fc83469a5b 0x1234249843297f3 0x34c629b86689a5f) (w 0x34ce220802b0885 0x30da69ac0671389 0x34de144828304d6 0x111a69cc1670229)) (q (w 0x3641758d379a6e 0x28ae51586be9a77 0x57a69ec60f0da5 0x35063698d3f843e) (w 0x1eb2480c47d1201 0x60c14447ad8396 0x351630386cc9a87 0x23be210847311dd))) (q (q (w 0x1aca6a3c3e90a4d 0x9444d64d4985e6 0x1b9c1288958935b 0x35362ac84469a97) (w 0x353e306850d0da5 0x1ab26a8c4d50d61 0x354e2ef868705e2 0x266a6aac74302f1)) (q (w 0x17743584d578d0e 0x52c00e81229ab3 0x1a1c6554d5b8192 0x3576376899a9957) (w 0xf6e23383db08d1 0x4826afc47108cd 0x1b5c5c14d6180d2 0x110c1d984449ac7)))) (q (q (q (w 0x23361c088cc8767 0x19da6b2c2d10685 0x119a6b3c4810df6 0x11aa6b4c46500a2) (w 0x35b60868d6b8706 0x35be21084711ad1 0x161c0d583e10c3d 0x4342364d718b16)) (q (w 0x35d637b866e9ae7 0x17442ae4d7788ea 0x1b3464e86d09af3 0x35ee270892e993b) (w 0x28c26bec0610385 0xe0c2364d7f82ca 0x360e066896c9b03 0x1aba6c2c317069d))) (q (q (w 0x16d46a84d878cbe 0x362e32f8d689b13 0x4826c6c2590cb5 0x17bc4924d8f81f2) (w 0x364e128864c9b23 0x19226cac4250885 0x4046b54d97841e 0x36660fa85e89ad7)) (q (w 0xd026cdc5370abd 0x1a3424f4d9d860e 0xf5c3694d9f89e2 0x197c3554da187aa) (w 0xeb41d884411b47 0x28a61698a289b4b 0x369e12c83070529 0x19ec32d4da981ce)))))) (q (q (q (q (q (w 0x36b60f985e89b57 0x19d26d7c4271ad1 0x1dc0514db18b52 0xbe44a44db38816) (w 0x36de1eb86449b6b 0x313a655c6d91955 0x18443224c4f8db2 0x36e61c584648c23)) (q (w 0x2576069847312b9 0x140e213850308cd 0x18d26ddc1a50381 0x36fe3588dbd8b6a) (w 0x1a1c2e886d90d55 0x180e10286029b83 0x11026e1c6d70ce5 0x1b6c4744dc5898e))) (q (q (w 0x6941514dc7898e 0x372e2d28a929b93 0xa126e6c4a10d61 0x312a6e7c183017e) (w 0x1d3c0cb4c4b89f6 0x374e0c189e89ba3 0x288a6eac43f0abd 0x288e37283950802)) (q (w 0x2e4a6ebc8e1052d 0xe1c6514b938656 0x24c2651c46b08ce 0x3a498c3870106) (w 0x84c30f4dd98192 0x60c13482809bb7 0x24e611b89389bbb 0x377e0d0823b0385)))) (q (q (q (w 0xe4a6f0c41508a9 0x25326f1c3a9091a 0x19ba6f2c30b061a 0x8140cb4de788f6) (w 0x1f226f4c5730aee 0x1ba45b84deb8a6e 0x7444fc8c6896e3 0x37b62558a8c98d3)) (q (w 0xc9c4ef8d0f03a1 0xca45264def865a 0x39c47082949be3 0x37d615b81d09be7) (w 0x37de35786ab03e6 0x6ea6fcc0fb0549 0x6ea00ec025003a 0x9ea012c029003e))) (q (q (w 0x109c66b47c78f8e 0x37ee07c812299af 0x338a6fec4830249 0x9fc12c825d0036) (w 0x9140df4dff84f6 0x37aa700c06502fa 0x27cc49c4deb8b46 0x35566aa87589c07)) (q (w 0x1872702c1dd0d45 0x9e2703c21f07ca 0x1152702c2d51c0a 0x38260758297007e) (w 0x2692705c3bf06fd 0x1a12706c30709c2 0xbfc41446858f1e 0x383e06d87e69053))))) (q (q (q (q (w 0xa92708c111129d 0x114a709c19d065a 0x2c1270ac6d509b2 0x1e243ec4b058352) (w 0x247e48f84529c2f 0x1ab270cc6670509 0x2a6270dc4cb0bce 0x181c5264e1d8312)) (q (w 0x16d416386b09c3f 0x148431a83470942 0x388611783f702d2 0x146a498c05f1261) (w 0x5ec0de4e238942 0x389e00483729c4b 0x38a62d886df0ce1 0x38ae36a865f08d9))) (q (q (w 0x19c2716c47519e1 0x138435e4e2f8dc2 0x172c34f4e318cf6 0x38d616e8ddc9c67) (w 0xe224d0c31f1341 0x48271bc58907ba 0x70a71cc0ff00c2 0x38dc3e44e3b8b4e)) (q (w 0x15f271fcb2d1c7b 0x9b414f457d8c0e 0xeec0fa85e69c83 0x2f262548bc89c87) (w 0x391602d87231715 0x2d7a723c65f088d 0x8e45434e498c1e 0x14ba725c069150f)))) (q (q (q (w 0xe8425b4e4d87aa 0x39462708a149c9f 0x27aa729c10b02bd 0x395661883bf0ca2) (w 0x147a4f9c26d13e5 0x2c5448f4e5787d2 0xa7c06e866508ae 0x19c258ac4e1054a)) (q (w 0x15f272cc6df0b4a 0x19c095457d8b4a 0x397601683709cb7 0x397e2eb84070c99) (w 0x3662730c2f312e5 0x10846af4d998776 0x354e36e8d529abf 0x398270fc6d91c3d))) (q (q (w 0x16545aa4e618de6 0x398e2ca8c2a96ab 0x24c26d2c3af1b49 0x169c6ef4931821a) (w 0x1f0626087c09bbf 0x30125dbc593176d 0x18ac5f54c058b2a 0x2fae2578cbe8c57)) (q (w 0x328265fc00d1a0d 0xe542074ca18d0e 0x9ac6e7440f8822 0x2e212800a8823) (w 0x2fea650c6d71941 0xe8438d4bfb895e 0x315e2578c568e37 0xe4a683c17b1829))))))))) (q (q (q (q (q (q (q (q (w 0x36d26e7c4a30952 0x197c6a64db5899e 0x135435786b31842 0x32e26a6c0d905f2) (w 0x1acc32f8447005a 0x36417c89671842 0x43c41b4e6589aa 0x39a6721814a9ccf)) (q (w 0x5d413e4e6b8d66 0x39be36d89d49cdb 0x2a4a738c4a10865 0x1e8c3e94a938b62) (w 0x39ce2d886708fa7 0x1d7273ac4870a51 0x96c35e87150bee 0x153413e865304ba))) (q (q (w 0xaac1494e778b76 0x27d42ba4e798552 0xdca4fac1ff03fa 0xb61d9802d0aae) (w 0x45a2abc061001d 0x84c6584e7b81ce 0x176417b86b29cfb 0x12f4265839a9cff)) (q (w 0x3a0e07084529d03 0x3a1603081a30381 0x384743c37713ad 0x13aa744c8c108a2) (w 0x153a275c76b0f76 0x109c23647bb8b72 0x3a413082969d17 0x12bc52284309d1b)))) (q (q (q (w 0x3a4610286049d1f 0x4aa681c0cf1a05 0x24e41ab4e9388fa 0x3a5e282839a9d2b) (w 0x29444354e998a1a 0x3a76079800e9d37 0x1a8a74fc6150b19 0x185436a4ea1947a)) (q (w 0x5ec11b8d849d47 0x74406982eb0512 0xa240bd828304d2 0x163a752c0d305d6) (w 0xfdc4354ae795ce 0x393672685289d4f 0x1ac2754c6d713a9 0x13dc2364eab899e))) (q (q (w 0x101c266852a9d5b 0x7ec10286329d5f 0x34a63288d289d63 0x2c9a759c32515ed) (w 0x7645cc4b27834a 0x1e5a75ac62d0c66 0xb4c35044938926 0x3ae60b18cd09d6f)) (q (w 0x37d2538c33314e1 0x5140a3821b03e2 0x3ba0f8c15b02b2 0x86e14a82930076) (w 0x37d606387db0015 0x3aee021804708d5 0x15441d385bb1299 0x139435e4ebd8aa6))))) (q (q (q (q (w 0x237435f4ebf8d02 0x3b0e3c6837e9d83 0x3b1627284e71299 0xe6a763c25b04f5) (w 0x2fca204c4090806 0x198c2234ec98db6 0x147c1d0851c9d97 0x3b3e375866e9d9b)) (q (w 0x19d2768c2d11375 0x68c0e14ed38b5e 0x1d440cc4ed580c2 0x16544214ed78e2a) (w 0x1db43da4ed99082 0x65a76ece4f1db7 0x253276fc7150ea2 0xa8a115cbed0456))) (q (q (w 0x168c2c44ee191a6 0x6ea771c537034a 0x6740e84ee580d2 0x3b9e330868b0546) (w 0x65a774c0690251 0x1b0a775c7590e9a 0x11d46774eed89ce 0x301c24886849ddf)) (q (w 0x138436146858cb6 0x3bce03081289de3 0x26ae4d58ef5801e 0x3bde0c9830d13ed) (w 0x6f2680ce491a01 0x1aaa724c1c30042 0x7cc0a54ef98cc2 0x295c2c64efb83ea)))) (q (q (q (w 0x40475d81229dfb 0x1da43d884b09d77 0x328c1c5846a9dff 0x249410289f69e03) (w 0x12bc2538de5129a 0x18b2781c2d5059a 0x3c162fa86bd0782 0x3c1e0d383870b15)) (q (w 0x3c2626f84db0f25 0x2812785c1ff0c01 0xa941508f0d833a 0xa9478687e09e1f) (w 0x3c4619486d48fc3 0x3c4e12c80e70529 0x157278ac0470711 0x14c2c34f178b46))) (q (q (w 0x1e241bf4f198b12 0xe1c6b94f1b8f26 0x3c761c4858e9ae7 0x15e2679c5ef19e5) (w 0x16fc4a64c7398e6 0x3a4e0688e929e3f 0x3b0a790c3750b19 0xdd45514ec38e32)) (q (w 0x3c8e2c78aa3854e 0x3c9614b86591491 0x482793c41d0cb5 0x2c40074f298192) (w 0x138407389ce9e57 0x3cbe54e82929e5b 0x2ea60738ba91491 0x3cc626384211a65)))))) (q (q (q (q (q (w 0x4a2799c99308cd 0x99c14f4f3581f6 0x76c0ef85509e6f 0x3cee07e81209e73) (w 0x1d7a79ec10f0549 0x33ca79fc2c9059e 0x12ac51f4cf38b26 0x3d0e0b383449e83)) (q (w 0x3d1633e84a70d39 0x3d1e087899308d9 0x1a7a7a4c5f31299 0xc1c6c84f4b8cf6) (w 0x3d3e2528b029e9b 0x3cf27a8c16f04fd 0x138428d4f53863a 0x16ec2dc894c9eab))) (q (q (w 0x3f458b8ca29eaf 0x3d6e20984329eb3 0x1af27aec04d0715 0x149a7afc4e30bf2) (w 0x149e26484f908de 0x1094137810513a1 0x3d861818c4893a3 0x1a727b1c2050ebd)) (q (w 0x2e2a7b2c67d091a 0x3d9e28e851f094a 0x3da607080e50e31 0x3dae33f82cd0d3d) (w 0x25327b6c3a30b9d 0x1441c44f6f83ae 0x3dce11683409ee3 0x35927bac35b1245)))) (q (q (q (w 0xd47924d6582ce 0x4ba792c0e7006e 0x1d543a542b38566 0x3de61d086349eef) (w 0x18b27bdc2ff0685 0xe862de869d0742 0x66256cc10f15b1 0xc0c3ae4f779eee)) (q (w 0x2c3446b4f7d8612 0x398c6f04b0d8bde 0x3a3e20a8e8e9eff 0xa627c0c3c70725) (w 0x9c0a54f83831e 0x3e1e0658dfc9f0b 0x2a247c4c64f0ae9 0x19c7944f8b8bde))) (q (q (w 0x3e3626d894c9e53 0x15d2647c4ad191d 0xdc27c7c2010412 0x19c0904f918046) (w 0x3e560ef86349f27 0x18ca7cbc4831bf5 0x1f927ccc3cb0782 0x13fc7644f9b82c6)) (q (w 0x1c641bd84549d93 0xf1c48e4f9d9ed2 0x3e8627384511f3f 0x16a7bfc37b1efd) (w 0x1ed425a4fa382c6 0x1ee425a47b58eda 0x11447b48d2f1f4b 0x10cc21a83a508aa))))) (q (q (q (q (w 0xe4425a4fa7882a 0x3eae1988e1e9f53 0x3eb6253867d0d41 0x14741df84a30f25) (w 0x105428f84511d9a 0x373c38d85209f5f 0x1c3c7d784df1e12 0x1c6e0b380e51ed2)) (q (w 0x1d6a7d8c5c50d3d 0xc7445d4fb38562 0xe6a7dac84910ba 0x1da27dbc4bf099a) (w 0x12d47d387b1078a 0x10cc21a83a51a5e 0x3da46e74fa7882a 0x145426f81151f73))) (q (q (w 0x2b27ddc4150866 0x1c645cf82610566 0xd8c79283930e6e 0x10d473d8d2f074a) (w 0x105452483c50866 0x39d2130c0e71182 0x12d27dec6f5099e 0x1bc46da4fbf8f62)) (q (w 0x1f3c33f8e329f83 0x129c3b4894d1c67 0x19fe33f869e9f87 0x21227e2c2ed153d) (w 0x15b432d4fc796ca 0x1da47e18fbe9f93 0x20dc5f9885e9f7f 0x3f2e18386be9f87)))) (q (q (q (w 0x34327e6c2f91265 0x544f24fcf802a 0x3f4622a8117078a 0x14547e9c0150235) (w 0x105421a84331f76 0x23046978fd09f77 0x10542198435074a 0x3b042b882989fab)) (q (w 0x3f6634d827e9faf 0x1d6a3b8c77105b1 0xbbc5b3475b8e2a 0x3a3c1c94c5998b2) (w 0x3f6e27284e70cf6 0x3f76167817304fd 0x1b0436184911f01 0x3f747b487151efa))) (q (q (w 0x39407083a506c6 0x3e8e01b8fa29f03 0x3da422a8117022a 0x36ac7d34fdf8e46) (w 0x1c641bf825d0a66 0x1e2422a8117006e 0x139c1c987931ed2 0xd8c6978433074a)) (q (w 0x39d26d5c415086a 0x1df41874fe18dd2 0x3ec27f1c2090726 0x2fdc1bf4fb185a6) (w 0x1e4c38c87890152 0x247433d83c70726 0x1b6c6ab4bf7807a 0x201c409881f103a))))))) (q (q (q (q (q (q (w 0x3f9676488089aaf 0x21c27f3c6e51ce9 0x20e27f4c8391d92 0x15ac32d4b6b96d6) (w 0x124475f837f1fd7 0x13c41cd4fed8722 0x3fc606589809fdf 0x129c4a682cb1f7d)) (q (w 0x3fce165867e9f7f 0x3fd617686f506b1 0x3c6a7fbc2af0cb5 0x2d2c4b54ff9878e) (w 0x6b42c54b4b9f16 0x19e461f82a09ff7 0xc5418d81d09ffb 0x266a800c2a11fff))) (q (q (w 0x266e343883f0db6 0x259a801c3331685 0x401634388190db2 0x401e1df83c70c59) (w 0xf1c804c6810725 0x1ed2805c6c30d82 0x1b043618681078e 0x403e18e8352a01b)) (q (w 0x1582808c5f70d85 0x20c02a50138bbe 0x3ecc1e3878ea02b 0x3ece3298a9d0d7a) (w 0x405e34182a90d81 0x228280cc3bf0a3d 0x406e420888d1d92 0x1e4a80ec78f0a69)))) (q (q (q (w 0xa9a80fc4af094e 0x133c43250218652 0x3ea61c68fa8a047 0x10cc21a83a51a19) (w 0x124415787aea04b 0x2061038080a04f 0x21142ef83291705 0x81e3438cfb0d56)) (q (w 0x81c36d86d91121 0x226c36c8bf2a053 0x27e46ac502b9082 0xf9470386150736) (w 0x56c0af86d5026a 0x81c36c88450662 0x21126acc6872056 0x81c36c881901f6))) (q (q (w 0x20fa103d02b1ab2 0xe9c31a4d5997e6 0x1ed41d48f78a057 0x35666ac88969ef3) (w 0x3de67cc848d1ef1 0x40ae5c5902b0725 0x2154816c31f1779 0x1bd444b502f9082)) (q (w 0x1b7436d8852a063 0x40cc818885ea067 0x40ce5f98836a063 0x1b3a81ac0e90159) (w 0xc7c36850378c0e 0x40ee73a8812a073 0x20fc4298c151055 0x40c46ac4c15912a))))) (q (q (q (q (w 0x136426f84e7112a 0xd9c3c28744a063 0x208c34390388e8b 0x156a3c2c8351042) (w 0x1b743c250398cba 0x39ba3c2c8351046 0x3a45ce503d8c2a 0x3fde12f8ff6973b)) (q (w 0x492146c28d0cb5 0x1bf4591503f9d3a 0x4106111834e9647 0x1d72821c10b0549) (w 0x2bfc3515045860a 0x2eaa5bccb7915ff 0xbac1a946978d2e 0x2064372903a9757))) (q (q (w 0x1e144195047903e 0x3f967f2881e8f0b 0x4126120860b1641 0xc945d5504b8352) (w 0xcc414f4bab8dd2 0x207c5d58812a09b 0x8dc57a504f9016 0x1ba41ab835320a3)) (q (w 0x16dc5bc5053863e 0x415612c8e0896f3 0x3d9427583c11795 0x2cfc5ac4bcb8b6e) (w 0x2ba259fc6fd04a2 0x16b459a4ae986ea 0x1b9c62c4b358306 0x90c4634c59864a)))) (q (q (q (w 0x157282bc35306b2 0x41662d6817f0baa 0x16b40bf85d50ac5 0x417619887e0a0b7) (w 0x1984368505f81f6 0x418607d83311232 0x24646b088d102bd 0x234671c80fb0662)) (q (w 0x3ef62178fbd1055 0xc5c831c939069d 0xa24141817b04d2 0x419e1348938a0cb) (w 0x256482b82e11271 0x231c74a49598dba 0x36140bf81c49d2b 0x38d43458e1aa0d3))) (q (q (w 0x8dc52a893912d2 0x24f61768ff5127a 0xb845af89390691 0xccc69e4349a01e) (w 0x3fda70dc9df1a7b 0x30046f44ff58ada 0x41b62a68178a0d7 0x9e2837c2d10d45)) (q (w 0x292440650718ca6 0x48403487f4a0e7 0x41de2d18d9aa0eb 0x1d7283cc56f0331) (w 0x3a83dc2c9059e 0x41fe085907d820a 0x1534840d0710d41 0x3c52f88bca107)))))) (q (q (q (q (q (w 0xa7c0858105033a 0x421613383311232 0x421e2d685d10ac5 0x57a844c5dd0735) (w 0xccc6a0508b9c0e 0x6741968df89a83 0x179a846c28313be 0x52c358807500ee)) (q (w 0x3a8e1998ea2a11f 0x744848c079001d 0x52c0a381330262 0x4c47cb800ea127) (w 0x3e5e0a5814700e2 0x242284acd411681 0xb3c4a6509793f2 0x426e098800ea133))) (q (q (w 0x3ec0908ae303e1 0x440074ae39c72 0x427e7dd881ca13b 0xa4a850cfbb1015) (w 0xc0430283431fea 0x16d43af862d04be 0x24fc3588227045a 0x3eec404900505f2)) (q (w 0x427c343890b2142 0x144c25584a1082a 0x1e3c3ee8dcf0a2a 0x23b4254848d09be) (w 0x844025801c8fbb 0x1c41998a7102ba 0x22f40178a5f027e 0x3e400780670302)))) (q (q (q (w 0x760658dfd01e6 0x4fe36c8e1b18a9 0x10d41ad801d0fb9 0x19ac20a844b085e) (w 0xa7a00ec51109b2 0x5ec194800f0346 0xbe45018a0714a6 0x421400e421184ce)) (q (w 0x20fc5d58836803b 0x280e20a8a488fbb 0x3e623eed04f0fba 0x22442287f1045e) (w 0xccc6a0815f0dca 0x2cdc2b04a7189b2 0x18b442085b50306 0x297c7f388451796))) (q (q (w 0x1364335883f14e2 0xd6c83983cb0782 0x1f746f080dd086a 0x112c21784eb078a) (w 0x12bc24684a1082a 0xe9421a47dd91da 0x280c1e287b514e3 0x1f74424881d1407)) (q (w 0x1f76476848d082a 0x280c6ab499b9336 0x74476848d082a 0x743ee899b0d2a) (w 0x266e53884ea8fbb 0x74476848d082a 0x3c0988ce8803b 0x484033806900c2))))) (q (q (q (q (w 0x378406e83bd0196 0x1f7400e84d9078a 0x1f761658342803b 0x41da501c5b70aa9) (w 0x3746f04a718306 0x76842801c9757 0x415c16f82ef1d29 0x23ca177c6e905bf)) (q (w 0x20925e5c0c9017a 0x8e404d401d803a 0x52c0a689f919d3 0x26a6abc071028a) (w 0x1b6c84b4e1b8112 0x3fd60d28e069d2b 0x3a4afc0ff12bd 0x12ac4324f939f26))) (q (q (w 0x3eec404500591da 0x2e741599034a09f 0x9f421a801b0e1e 0x1cdc20a905504b2) (w 0x9f412d8ebc8567 0x18cc2a68541044e 0x202c40c8eb50c5a 0x1b5436e86d90bda)) (q (w 0x20743438bf30662 0x136420a84351f76 0x373c159904f09be 0x137c28984a91e12) (w 0x150600e88ed091a 0x98613080e71fa9 0x9fc814833f1ef1 0x6c818888d0236)))) (q (q (q (w 0x3e9c3da8363002a 0x225424684a109b2 0x98420a8435074a 0x7447685411026) (w 0x35144214541a00a 0x81c4228f7f0db2 0x27e484947378d0e 0x388480187f09d7b)) (q (w 0x210c1bd845501ba 0x20dc39b8ebd1d46 0x1054424868712b2 0xc4a39bc0310226) (w 0xd1c31982a90412 0x1a12784c22f0fca 0x9ec29986858592 0x1c3c6a2825d1086))) (q (q (w 0x81c42283630db2 0x81e4248687086a 0x1c3c12e868504f5 0x1a1621a83630a66) (w 0xd0c13d825b0625 0x3ad42f98f97058e 0x1054225842f0d0a 0x12343c984a10cd6)) (q (w 0x74275ac06911da 0x51c03a8f7f8266 0x3a8c7cbc9f90296 0x1fc43438eb51086) (w 0x136425082071e12 0x21244ac8837082a 0x144c28a877d200a 0x373c25487930566)))))))) (q (q (q (q (q (q (q (w 0x742a0811309be 0x26a75ac8ed091a 0xccc0e88fbb848a 0x5640af81330276) (w 0x32400780f90106 0x1fc40348eb5017a 0x136420a82071e12 0x1df428a85130942)) (q (w 0x40144248959106e 0x373c25487930566 0x12342a0811309be 0x1cda103c01d11da) (w 0x136410380311386 0x1e4c15990050942 0x150426f8dcf0952 0x81e476848d003a))) (q (q (w 0x217439bc961001d 0x257c1378dd89d6b 0x3ec198891911a2 0x57c7fa86d491a3) (w 0x3ec19886d9122e 0x3c263438bf31bb3 0x13642a088d1040d 0x1a1c6ec8d58840f)) (q (w 0x22542a084d9107e 0x266a2a0d005040e 0xacc3d9499b891a 0x12344cd8fa90f72) (w 0x81c2a082b3882a 0x81e00e88ed200a 0x24622a0cfe1106d 0x18b434d827b04ae)))) (q (q (q (w 0xf2c1e0905310b2 0x3f9c288848d09d6 0x1364335844b085e 0x12bc103801d0942) (w 0x115406e854111da 0x19ac20a844b085e 0x13ac1e284a109b2 0x1444476848d095e)) (q (w 0x10240514541840e 0x3c1cd807d00ca 0x4d4041808903a2 0x88c3f681330262) (w 0x3e64117815f02b6 0x144426c90470662 0x7744674d59877a 0x6c34f87090a9a))) (q (q (w 0x2dfc13d827f0ca6 0x2022467c0e501c2 0x378406e88cf1ab2 0x13ac1e2854105a2) (w 0x1284335844b085e 0x81c288801d091a 0xb622a0c8ed095e 0x5b412d809903ae)) (q (w 0x9f413f87750e7a 0x6c00c87b90236 0xf041e68fa9002a 0x10547d3899b086a) (w 0x81c288801d11da 0x266e7f2881c8e7b 0x1d24389819b0415 0x15cc19f833b059e))))) (q (q (q (q (w 0xf341e587b104b6 0x9f431f827f078a 0x43da84b50236 0x3e9c1d280150036) (w 0x15044cd84350e7a 0x74476848d082a 0x20e20cdc2070a22 0x66e0cd84d911a2)) (q (w 0x150641b89591091 0x81c39ec2ef1099 0x234600e819b14ea 0xaca4cdd0790cb5) (w 0x81c28888ed11a2 0x294a00ec01d0336 0xc9c0e8419b8306 0xace5358207865a))) (q (q (w 0x418a00ec01d10e1 0x421442448d18266 0x356606e88c094d7 0x29ac4858211106d) (w 0x23fa535c4ab0942 0x208c4198dd985e6 0x23b425584a114d6 0x846108880894d7)) (q (w 0x10547b48fd30869 0x201c108881c9f4f 0x147c1df8dce8423 0x8440b38fe19f4e) (w 0x12ac53588c108a2 0x84600e841511da 0x1f863f082431a25 0x202440583231039)))) (q (q (q (w 0x1f8648a87e08647 0x9f442b801b1d11 0x246c48b8257034a 0x39421a85410fc2) (w 0x105419188c101ba 0x23b425484ab0946 0x10ca108c01d0422 0x114440681671fc2)) (q (w 0x7420a82111182 0xc8e07388c08423 0x741088541901a 0x1f861fb87f28423) (w 0x23b4255895910dd 0x5ec529491b909a 0x14443358f8694d7 0x7446080dd104a))) (q (q (w 0x344e217844b0422 0x3a260cf808f00a9 0x33b27f0ce99027d 0x418433081a50a1a) (w 0x33b61988919122e 0x3f9647684ab10dd 0x3c6a7f3c1691461 0x147c7d783bf0d0a)) (q (w 0x24143fa886702d2 0x120c4358ee90db2 0x1444335844b085e 0x1054228803d01ba) (w 0x12a425584a30942 0x246c4768d131182 0x1a167f28211003a 0x10bc2418ee90fe9)))))) (q (q (q (q (q (w 0x374288866b0896 0x1a147f382111182 0x7c2108c01d1236 0x277c35746858262) (w 0x3744948838920b 0x1504412801d1182 0x10bc7c3491b803a 0x1a12494c66b0896)) (q (w 0x19c06e800f09fe 0x128406e812100c2 0x230406e89290196 0x9bc007492991da) (w 0x246c49488249a27 0xb44467491b803a 0x3ebe00d90249253 0x3fd64478deb1119))) (q (q (w 0x37f2108c21110c9 0x153481250039386 0x194c12e801b0d3e 0x105413d827f086a) (w 0x9e2802c03d05a2 0x3a52814c2cf02e6 0x84274ac4cf1a82 0x9bc6e450318e7a)) (q (w 0x1b6c27f8e94a06b 0x3a4418289f69d2b 0x3a544374e918c0a 0x105422880dd200a) (w 0x7481888c10422 0x2d7a00ec8711236 0x373a108d00f16a6 0x246e0b3851d1f4e)))) (q (q (q (w 0xd125a9c2671b91 0x74274ac305044e 0x1f22594c9f91652 0x6627d3cdc90cca) (w 0x3a345ce90058402 0x21bc4c08838a063 0x281c0618736a08f 0x411c426886f1072)) (q (w 0x13842a08825154e 0x69414f4541803a 0x413e4688146940f 0x5ec82bc31711a1) (w 0x41861758289028e 0x418e20a84330942 0xc5c0ae804902b5 0x3c540dd4049a0ae))) (q (q (w 0x17b40d3858f070a 0x364435f884320e7 0x90c59b834f05fe 0x2cfc422804902f6) (w 0x1364225883f001e 0x35439b82eb0cf6 0x3a83cc01d0186 0x41e48315085815e)) (q (w 0x41cc40b50638a82 0x379459b8d910d7e 0x1240e9817b0486 0x22f483080c3001e) (w 0x204c59f82eb1032 0x1504225906304c2 0x3a3c27384e509b2 0x105421984a10cf6))))) (q (q (q (q (w 0x42c5a34049803a 0x4cc09881d1001e 0xa2445e814702f6 0x215c1318f9c967f) (w 0x2c9434b85c51d8a 0xb1c52f869f03f2 0x374c42a8363167e 0x99c250867b082a)) (q (w 0x68c08582a284c7 0x30c06a800f167f 0x98441b826704c6 0x10cc7ed80491016) (w 0x19ec7478415086a 0x4192024c825003a 0x1bd449e426385d6 0x2d1e409881d127b))) (q (q (w 0x302e41f8c0b1129 0x99c80081051d69 0x5ec0c08cf51092 0x1f9c75a4cf58512) (w 0x6741338fc7020a 0x33d41768a211092 0x1f9e5a382611816 0x3c49c80b11269)) (q (w 0x99c7e282ed0302 0x225460a8961063a 0x24f44244935907e 0x23b41118f789817) (w 0x24f459188ad153e 0x940578eb49647 0x288449c819d1f8e 0x302c49e8b2305ba)))) (q (q (q (w 0x150402487e7126a 0x15040248b4704c2 0x302e83f82a49647 0x213260ac1a32085) (w 0x3ef44194b239646 0x19ac2258b231046 0x12602484d90a82 0xa5c35c830d1335)) (q (w 0xc8c5a3499b852a 0x196c2b585349647 0x405c33f82b10d2e 0x3c6a33fc67b0d7a) (w 0x3f8a34bc65b0ad6 0x105422886bd078e 0x2d1c1478696968f 0xf41e3878f0cfe))) (q (q (w 0x129c21a84510d7a 0x22fc47688c1095e 0xa3e00e84150cf6 0x24f446080dd1f69) (w 0xa3c2a087e7126a 0x15041478b230092 0xb140e845418092 0xa94007819d0162)) (q (w 0x5ec1038ee7182a 0x26041338a5316ee 0x277c10389828163 0x230406e80b105ee) (w 0xc8c41b828f10ba 0x12602485411016 0x2092058c6f50691 0x23d409040498092))))))) (q (q (q (q (q (q (w 0x6040bd8d85036a 0x6d606582eb0512 0x1846c740498092 0xb160798684851f) (w 0x12641280491099 0xd4c1ac8243062d 0xb8449c8b588a83 0x1bd4170c54105e2)) (q (w 0x1d443c5837e8d0b 0x81401f86978332 0x115476082990ae2 0x81434b47e7882a) (w 0x1b0c79783c70ae2 0x1054228803d060e 0x3a49ac01d1182 0xd8c7ef49818216))) (q (q (w 0x3f6c2728fd1082a 0x7433d8e8f082a 0x3a5a3c0491647 0x42c08287e98fd2) (w 0x253c3f44b599072 0xd8c1bd8719014a 0x374c1338815102e 0x3f6c21a8b4716a6)) (q (w 0x2d6400e841508aa 0x41f44c140a59072 0x29482347e9982a 0x253e1d287b4814b) (w 0x51c14481331255 0x12845a3cb5114be 0x29406e84d911da 0x139c3f340a59072)))) (q (q (q (w 0x3efa3f3c01d060e 0xa1a5accd910bf6 0x39c4064b7794be 0x29605280490fce) (w 0x20244fe8267167d 0x10545918434967f 0x14c46f488689647 0xb1c34f85b50ac2)) (q (w 0x372453181830336 0x39441c8f6904ce 0x2cfc59180dd089e 0x1d441c9835b0cf6) (w 0x139447683a50f1e 0x7420a843509ce 0x23b41d284e10f6a 0x105421a84e709ca))) (q (q (w 0x9844064561803a 0x29602480a50ac2 0x2d1a2b0c5f70d7d 0x23b4250883901f6) (w 0x37e2591c0a509b2 0x99c8464b3f840e 0x66a5a3c86f1072 0x33d644c88a713be)) (q (w 0x277c529817b040d 0x2940658b229b1f 0x37e61478f929647 0x104475ac28f001d) (w 0x1c64008836310ce 0x23b421a83a50726 0x3ac1838b9d082a 0x29459180490fce))))) (q (q (q (q (w 0x32c00e84e509ce 0x374c41c40a5814a 0x2fda591c8670fcf 0x2c8c1b18b47094e) (w 0x10d41d2841508a2 0x294460841511da 0x3eca591c0cb003a 0x3c6c2b5865b0152)) (q (w 0x3a3c1e388ed094e 0x114401e867b123a 0x2d1e00e88c1082a 0x260a5cec1831b35) (w 0x22644538cf51bde 0xbe40cd4bf796a6 0x33d61b1881d102a 0x1d5c3e785c703c1))) (q (q (w 0x2a242b5865b04ca 0xcec19e86811d7e 0x46c80687b50612 0x645fb837719ea) (w 0x105400a83630036 0x3ff41d284a1184a 0x3fb425a401984ce 0x1c643ad878d0f72)) (q (w 0x1054228803d184a 0x114400c883883c3 0x78459180dd082a 0x23045a388ed074a) (w 0x248c00e8049014a 0x2a2434087b48033 0x38440641e186ee 0x29459188c10032)))) (q (q (q (w 0x409438d8ce28033 0x59c08d4265882a 0x3841328015101a 0x2c8c4918019101a) (w 0x230420a8451007a 0x29449a8049014a 0x3b8a00cc8250092 0x4062024cdeb1602)) (q (w 0x1054228891b02ce 0x6840d38ebc814b 0x171e0ee827884cb 0x3df435f86250681) (w 0x19ec168869f15ba 0x1d5e7be89248e37 0x1d6e35f8f0b0681 0x1bc448dc4010a55))) (q (q (w 0x2c8e37e8a10926b 0x196c12b8dc910ae 0x28ec0e84b478a6a 0x23440ad4bf7840e) (w 0x33d618e8ce395ea 0x2172468caf511a1 0x2d626cdc6fd0de2 0x1d6c34f827f0a9a)) (q (w 0x74c168871b0d7e 0x68c59f884d05fe 0x2f4007896112be 0x128433d8ae30192) (w 0x136400c87b5074a 0x1dac3eb878f09c2 0x139449184e7074a 0x2f941a04ae3803a)))))) (q (q (q (q (q (w 0x2b8e57188ec967f 0x138427384e5129d 0x944517494f803a 0x2b8c41c4b598dfa) (w 0x338e5a88ce295c7 0x742708dab0031 0x42741b34dd3901a 0x1e0408581051ba6)) (q (w 0x139c33d8e8f0ed2 0x41b26e9c01d09ca 0x1a7c13f81dd0036 0x33d44054def85a2) (w 0x17dc3174cf596a2 0x2f945a388a31d7b 0x195c7628dc91bd2 0xb54166869b04ae))) (q (q (w 0x6c22788cf04fa 0x36ac1b38fd50002 0x138426c8dd319ea 0x1e043a9878f082a) (w 0x13942738e8f0ed2 0x19ec7ed87471bde 0x7400c892315c6 0x3f5406e8ce28f03)) (q (w 0x214c409831d1b56 0x138426c8def0f02 0x1d1c00c867b15c6 0x23b4491801d1fb6) (w 0x1d1c4a789228e8f 0xcb469f474791da 0x1e063e485891602 0x3af442286fd1ce9)))) (q (q (q (w 0xb3434d875d17ca 0x24a4467883705aa 0x1ed43c7867b1faa 0x10cc6d584a1074a) (w 0x2b8c3a3883f1012 0x19ac20a844b085e 0x139427084d90032 0x1d1e491801d09ce)) (q (w 0x1ddc33f8def061d 0x407c3b5878f0e86 0x82433d8e8f094e 0x114448e83c7086a) (w 0x105445f8433082a 0x19fe3a38019003a 0x69442b80b1114d 0x24a62d38fa6919f))) (q (q (w 0x84643782111099 0x1e3c076825d1fd9 0x3df41bb872f0f16 0x37fc0d282cf10d2) (w 0xe9480682ff054a 0xf406e81130a22 0x21324a7c41508a2 0x253c43782110dea)) (q (w 0x6400e88c101ba 0x846491867f0e8e 0x33ec2d685d12071 0x6c19d827e929f) (w 0x3847e790250236 0xf41d284151f02 0x40ec4b988de95c7 0x20646ff86f1058e))))) (q (q (q (q (w 0x10bc8068ae3103a 0xe94250866b0896 0xdfa40cc03d0a22 0x1e2c3db8f8b1f52) (w 0x37fc1678f7d1dd6 0x403440c830915c6 0xe9400c801d184a 0x1054228803d0a22)) (q (w 0x284240cc7471182 0x213405888ad1b36 0x39dc8038ec291bf 0x215c6f5885506c6) (w 0x6400e880b01c2 0x1054228803d06ea 0x74c3af4a119182 0x402c0e885f70d06))) (q (q (w 0xc5418d86c30d82 0x233c50882a505fe 0xe9400e88df03c2 0x114446080dd0a22) (w 0x8045e141e1882a 0xddc7c58a890726 0xe9400e8a1112d6 0x1d1c20a84511246)) (q (w 0x237e3bb830e919f 0x20640f04a118eaa 0x844491867f0e8e 0x39240c681bc83c3) (w 0x20660bc827c8423 0x1b0a5a3c51f111d 0x37fa5e1cf7d1606 0xe943c78bc3059e)))) (q (q (q (w 0xbfc4af90029787 0x112c21784a3201a 0xddc5e14ce38cd6 0x6945a34bc3807a) (w 0xbfc13d82a50676 0xf1c35e86c30ca6 0x338c5e18f1b077e 0x37408983a5184a)) (q (w 0x1bcc4d64b47807a 0x21bc671c86b135b 0xc9c4b84cf5909a 0x4a413785569b37) (w 0x21a41798dc91ab6 0x10bc241884d10de 0x2d1c67a8b4b0942 0x112c46080dd08a2))) (q (q (w 0x6400e866b082a 0x784491867f0e8e 0x204c571900c968f 0xcec6ff4ae3874a) (w 0xefc1e3851f0d86 0x128c0528bc31e36 0xf41d28c2515c6 0x296460841508a2)) (q (w 0x33d2571c9ad1099 0x2d1c00c8923014a 0x743a3867f03c2 0xd3c5af86fe9787) (w 0xbfc111898306ae 0xefc1e386c30c66 0x18844678b4b1e36 0x29443284a31786)))))))))) (q (q (q (q (q (q (w 0xe9433f86b50cd6 0x1054228803d01ba 0x7845a380191182 0x29600e87471246) (w 0x7860cb874d0f25 0x29647680a51071 0xdfa1abc1db02f1 0x1ae43c5865b0ade)) (q (w 0x266c14b82950ea2 0x9ea33fc4e7089e 0x275a3a3c2591e06 0x10d413e83a50036) (w 0x139c33f845501d2 0x105482a825909ca 0x19fe0528019003a 0x1c3c3ac830d2015))) (q (q (w 0x405c00d81db0e32 0xe946ff827d119f 0x282446080e91246 0x415412c867f0646) (w 0x29400c801d082a 0x7627088648033 0x9f413d83a5119d 0x2960748259086a)) (q (w 0x19fe426868510dd 0x6620a80190865 0x2c2a125c24b06a9 0x492467d00f20a2) (w 0x81c669499b81f6 0x99c1418a1f14be 0x16a471b858a93af 0x2c2e58085889413)))) (q (q (q (w 0x38ba5a3c4810249 0xcbc6fb4bc38b5e 0x158c6cc802e99eb 0x366600c886c9ab7) (w 0x233a6d5c0e50e29 0x77c16b4dd38df6 0x81c52f8a6a9bdf 0x13645a74a6b865a)) (q (w 0x30c06a8980969f 0x29ac45d49d793ae 0x24224ebc82513ae 0x3c540e149098dae) (w 0xf740e8824714d7 0x234c3e4821d1602 0x9b433282a50b52 0x16a43384dff8546))) (q (q (w 0x39de0bf8a989c6f 0x1622773c4e11181 0x28945c94f818c16 0xf145244b9383a2) (w 0xd743da44eb89d6 0x13f627e89348f6b 0x1aac7c9c3b10a55 0x1a1c36d84ff0f9a)) (q (w 0x2f1e02f8bc69f3b 0x15727d3c6f119f5 0x2c727d4c5d10b5a 0x177c0e84b1d85f2) (w 0x3ed6107815e9f67 0x377459b8a9903a1 0x7040e2820d13be 0x2d1c1478e9c9533))))) (q (q (q (q (w 0x2d1e2408d350196 0x36626bac5b11ae9 0x2a145324ddd968e 0x1fd40b4851c950b) (w 0x6d406e884d1ac2 0x219425584e11dce 0x3a820dac0cb1bba 0x21c44328e290956)) (q (w 0x32c29d8289058e 0x297c5c94e9d9b32 0x279c2558a649727 0x2194714886b147a) (w 0x6d474e816f10e2 0x6d66ee853b1b32 0xa141478a670241 0x299e16386a293cf))) (q (q (w 0x339a6eec0670aad 0x3a7652f81d104d2 0x19c20dac1b510dd 0x2ce40078067069a) (w 0x16bc0c18411051e 0x279a7dec0cb111a 0x3b9c43380dd0306 0x15724f3c0cb1f7a)) (q (w 0xbd42af89c7938e 0x60c6a18d1b1672 0x279c43388710b5e 0x6d46cc80cb168e) (w 0x279e536855c836b 0x2d1e0658a5f0511 0x25aa677c48119dd 0x21ac4348d43860e)))) (q (q (q (w 0x20e443284e1109a 0x1f3459d86aa9f7b 0x3efe0d3800e9677 0x162450482131af9) (w 0x3a7467381a10cca 0x179c644421385f2 0x21c417c8c899942 0x33bc58e817b1f7a)) (q (w 0x1bbc5974ce79526 0x275c6cc81b519ce 0x16a40bd8212965f 0x2c742258b2f0427) (w 0x1c62597cd99036a 0x32c5974ce786f6 0x2a660c18a98965f 0x35f62088cef9bba))) (q (q (w 0x6d46cc8b2f0b5e 0x2cbe77287f4836b 0x213274ec5ef1f95 0x21bc4358ee59e9a) (w 0x1bec41c8fbd90d2 0x419c1404fc58dee 0x20e47de82eb145e 0x275c7e286710b62)) (q (w 0x8e40de4fbd9b32 0x2f444354fc58342 0x3f1e14482c710de 0x235402f81630fe9) (w 0x35400781a70382 0x3f1c406884d0186 0x2b3c0da89d71072 0x3ef42d486710df6)))))) (q (q (q (q (w 0x2b227dec8671b32 0x3d942754ac98b62 0x39c28884151182 0x28f420a843506ba) (w 0x20e4564880d10de 0x3f1e717887089d7 0x275c7de84eb10cd 0x3b9a275c1b51b32)) (q (w 0x291c4324fbd81ce 0x13ae275841510de 0x29227e8cbe51d79 0x39c08a81171f46) (w 0x407c38f843506c6 0x213449784e70d3a 0x21a42d486710df6 0x3e8e20a867b1a56))) (q (q (w 0x38bc2d48d2b10d1 0x21ac51e8fa310e2 0x275c41c880d10de 0x13ac0b781b51b32) (w 0x3e8e6cc8ac910ce 0x21c47148bd310d5 0x21bc43280e71dce 0x36644eb8839101a)) (q (w 0x6d47d184eb02de 0x16c476744eb90ce 0x3e8e0b78d2a9d9f 0x198435982810b6a) (w 0x14448118d5d05f2 0x1bb471b88690dda 0x21c26aeca9310d6 0x12144328dc31dce)))) (q (q (w 0x20e440680e71aba 0x36644eb844b085e 0x13ae43384eb036a 0x38dc1a68a6f0ab9) (w 0x60c2d78537173a 0x15740158a6c869b 0x3d34438402b8abe 0x21ac426883910de)) (q (w 0x2b2433886fb10d2 0x10bc1a685af1786 0x19d433884850dda 0x112c21784eb0b5e) (w 0x6d60da8d9913ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(12,66527433515093),(14,123153825914967),(18,96768164536453),(21,8560320698774942154901),(22,70427898945374174525563028),(36,9372026980363983577262),(37,113260906021007),(39,104465887043719),(64,1216014784571498502),(82,172879062711266732600041178527995361681414),(88,139103321989303),(92,100067639189659),(156,1126021967399051411),(159,9408979020803647176885),(167,1004423673317326988),(195,12148121733),(205,125906699346101),(218,815208712997871668),(229,220455974060076),(240,27203708975707916702375942),(245,1121523314164293729),(248,999920073891299476),(257,30239925592079),(259,12819292332),(264,8560316169884131492006),(265,76473745609623176471683225),(269,84023517582450822507331602),(277,2271852729299684337512623165022254),(292,106115355779217),(293,9445818439365111021754),(294,8892267487367984693388),(298,9445818439365111021713),(304,47834460512281),(305,12953493652),(306,1139537714083061908),(326,4501446951832817950759),(327,10268868743),(345,125906900672693),(352,968391031027835033),(353,124258908332187),(354,999920073824174227),(363,2361457992901419450412),(365,4575067281746565644332),(367,17181958337),(368,17181941953),(375,17114603713),(382,9298023808193998979227),(395,12953575596),(400,495453140528439366),(401,423386199433338905),(404,140200551833772),(410,76774980764688875326193806),(420,140754468479159),(427,1315106070867517444),(434,1747442840008957956),(457,224306412503116),(464,4612235519711716900941),(473,972894631594926228),(484,38387453479846891496267846),(488,17181450385),(493,972895731106570390),(516,123709689569425),(519,131956429430928),(520,125906229338259),(527,14351972260597132320786),(533,1044941228570157192),(556,1013422079700615318),(585,14757823148216879308818),(589,76775054650753708889129102),(630,12913288357382778961998),(634,9445818456959042117839),(638,1139543211977179343),(641,120411020517526),(647,1017933926738911410),(659,123709488275664),(662,1153045214564909137),(666,222108194734179),(672,17181450428),(683,84122438541444),(688,572024230469156911),(702,1148554810352263394),(739,490925348289396781),(742,307042983687456031321362907180),(749,633898146676441616215547707565),(752,8560320698774472466596),(769,13503584177088541343783),(776,77380144848956864486310063),(789,4575283472122811891761),(799,6644211748),(831,15100510272),(834,16980385985),(840,5570527285),(843,3763487110843433541638),(850,81073589989720068),(900,213856219611140),(901,122058542596243),(902,216055242866692),(903,218254266122244),(904,50583239565348),(905,213858904293420),(906,222652312633348),(907,72543814246061062355009672),(908,224851335888900),(909,14905541237437054328885),(910,79172421296209),(911,3252489),(912,3318025),(913,3350793),(914,3219725),(915,3318031),(917,3252503),(919,3318039),(920,3350807),(921,3186971),(922,3318043),(923,106115154198660),(925,3318049),(926,17114603584),(928,3219749),(929,3252517),(930,1319609671501783044),(931,38388006877664403509403701),(932,3186983),(934,3252519),(935,3285287),(937,3350823),(938,216057927548972),(939,14905541237436853002284),(940,217707194990636),(941,7423676388582859890083266424193084),(942,222105241501740),(943,224854020571180),(946,3285297),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,4575080794195117850668),(954,3350845),(958,3350847),(959,1040435979809554582),(960,5152326320672602221560673210777750),(961,3252549),(962,67102024384000181699788852),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,15052948535398095282194),(976,3285329),(977,3318097),(979,218259904036963),(980,224307217989731),(981,216060880781411),(982,38085738664383335054557228),(983,15053110685878018850874),(986,307039658661913323962951647301),(987,3318109),(989,4169432590551519699012),(991,3318111),(992,9445872508950864920789),(994,3252585),(995,2213848004917117108228),(996,1044962122311188663),(997,9445872513899875238061),(998,77380587633869427754893516),(1001,2990417),(1005,125906229297299),(1006,562985691710447648),(1008,7084198304779726364736),(1009,9445881516151260635312),(1010,508942496181780497),(1011,125906229297206),(1012,104465886994564),(1013,8855464075059792781364),(1036,10773348928149529133060),(1044,100617260572735),(1081,486445941139071012),(1115,463924093772251215),(1116,8855473083358559150134),(1117,104465887043734),(1118,12617949317),(1119,69827377741886),(1120,51682885672982),(1121,95118830026900),(1122,563009333223923780),(1123,140200686117036),(1124,69825297276990),(1125,4026982453),(1126,9408879927867479834831),(1127,17181450423),(1128,106115624190107),(1129,1071984270166614182),(1130,47832447057945),(1131,572024230469492798),(1132,72544293892951421138469045),(1133,8855464076159304409142),(1134,67624126308374),(1135,14462535618802949210158),(1136,51682885394454),(1137,117107988676740),(1138,1126024165952250003),(1139,34088551882774),(1140,1153061709319864540),(1141,9371810785588281720979),(1142,6174728277),(1143,140202162692249),(1144,9445818464106941358256),(1145,84122774159492),(1146,10268893316),(1147,84122774151309),(1148,1148557009912430812),(1149,119305065365528),(1150,119305065463832),(1151,1148557007965921468),(1152,8302025742199402438809),(1153,1157562001888608320),(1154,9445872513898734067886),(1155,192970331111500),(1156,1148557009912299708),(1157,1148557007965921461),(1158,140200551858348),(1159,119307280056404),(1160,119307280056406),(1161,54432134520902),(1162,106115690905654),(1163,140200014823574),(1164,140200014921878),(1165,9445818456959444811983),(1166,69827377872990),(1167,572017632124526614),(1168,1153054008711561404),(1169,5839167556),(1170,69827377872958),(1171,1153061709319864508),(1172,1085494517078352022),(1173,102266729513125),(1174,572024229194113079),(1175,572025878461554743),(1176,127008022601863),(1177,1148557008301686972),(1178,9335137992517187502287),(1179,8412724170455587283040),(1180,12953534641),(1181,3691421732),(1182,139103321989301),(1183,5132068656567198261872026636910624),(1184,141304224751742),(1185,990895282047819909),(1186,117108257234996),(1187,84122639433780),(1188,9445872508951536042172),(1189,1153060608666992819),(1190,3320765255823988736044),(1191,9445872508951536042180),(1192,12617949331),(1193,117110606307475),(1194,959366236432547972),(1195,9445872513898734166197),(1196,17114833089),(1197,1153060609605738557),(1198,990910129817165977),(1199,104465886814343),(1200,12953510023),(1201,104465886789779),(1202,7305734894393693896839),(1203,1153060609606779061),(1204,9445872497403912134830),(1205,572019281996005438),(1206,1139529467276443796),(1207,14832804046),(1208,105015844151461),(1209,1153060609002676412),(1210,136903761535062),(1211,8855464059666629992472),(1212,945853788350218387),(1213,945856537129287827),(1214,117110270509203),(1215,1071984270166769847),(1216,100615448576132),(1217,104465886994582),(1218,66498779274588898083504276),(1219,140204713124072),(1220,9297843613625530097688),(1221,118210453495986),(1222,139104395731132),(1223,1013428677844189334),(1224,69825498669118),(1225,116010759012502),(1226,9335052421375286984858),(1227,16980353230),(1228,5704810547),(1229,118759537975444),(1230,122060488753294),(1231,8043753310768959438996),(1232,1153061708514205879),(1233,9445872508951737270445),(1234,572008835561537558),(1235,118207768879236),(1236,1044941228167446664),(1237,972878135094820996),(1238,16980517057),(1239,127007486173270),(1240,14967038078),(1241,1148555359906676919),(1242,117107988676660),(1243,959350843269759108),(1244,117108257235078),(1245,69827377725500),(1246,571992890495352870),(1247,136904768168020),(1248,84122639843460),(1249,10268876934),(1250,118757524570245),(1251,623994323909329235073576566948),(1252,201766424133708),(1253,33854018585810625662386222),(1254,2576143351784017104486727181410367),(1255,572008834085085206),(1256,14295687315),(1257,69823731201487537983512728),(1258,1153061709319880926),(1259,1499188),(1260,76171182117838041390874820),(1261,130307698565256),(1262,9298240007367881752712),(1263,139100905971886),(1264,4058752127208035762198),(1265,32989040255012),(1266,3689754181594427990020),(1267,70126147164364328347664516),(1268,100617461989524),(1269,572010484829143110),(1270,16980336855),(1271,571992890495336480),(1272,9335097462319832735908),(1273,1126004373065261239),(1274,3837386668333064380454),(1275,34088551882790),(1276,16980091054),(1277,100617461874836),(1278,12147925126),(1279,1126024165750956215),(1280,16980025478),(1281,4612194982366663966756),(1282,100617327853740),(1283,127006345191602),(1284,9187519004480455884934),(1285,69827377856604),(1286,571992890495377446),(1287,1139534965237235890),(1288,2361467000100808409132),(1289,1153061709118554327),(1290,436900847075991577),(1291,508960090381361169),(1292,8855464076159572877366),(1293,136904298913985),(1294,9445818464106941382829),(1295,99517749108884),(1296,106115557138606),(1297,77078319244940828349309135),(1298,140204578291884),(1299,4685909891719534927897),(1300,563017031214440493),(1301,38388007008284184792236081),(1302,120960977436820),(1303,17181450416),(1304,508960090515308561),(1305,114905475416096),(1306,130300517498972),(1307,70126147164337935236415580),(1308,2140029502323630850052),(1309,122058542899350),(1310,131956697178221),(1311,68725651284021),(1312,201764276387884),(1313,10133700633),(1314,563017029805252677),(1315,68725986992210),(1316,391858252256043033),(1317,15503515702),(1318,1153061709319880894),(1319,855784546192687254),(1320,125352446664809),(1321,103366375415972),(1322,1153060604975915181),(1323,127006076666023),(1324,131404458352762),(1325,58337607344201802940522545),(1326,120958897053836),(1327,12685058222),(1328,108310284738645),(1329,125350030385157),(1330,563017031214735452),(1331,103912238317660),(1332,106115624304785),(1333,8560253133784543002790),(1336,127008962543797),(1337,8254881845),(1338,68723839262773),(1339,100063947268149),(1340,105565331103797),(1341,68726725247061),(1342,140203706269883),(1343,68726725247027),(1344,68726725288021),(1345,1080989263283888213),(1346,37783101313563761207640132),(1347,114360954527880),(1348,572024230469492830),(1349,68725651431484),(1350,563000536661000252),(1351,1126021967399051474),(1352,140202498285778),(1353,16980582641),(1354,141304224751728),(1355,14967038156),(1356,1139538264442970248),(1357,13221142610),(1358,69825297104947),(1359,106115490046128),(1360,572010484829167686),(1361,60151070112832410555760727),(1362,572025879736918108),(1363,68725987008597),(1364,563003286044188704),(1365,9187523506980572004504),(1366,141304224751680),(1367,13826097307),(1368,314473646348514927369418973228),(1369,30240126844950),(1370,140754200305877),(1371,136904768659609),(1372,1139532216055480524),(1373,117112149426308),(1374,139103053717710),(1375,8560320698775009263749),(1376,47833453846550),(1377,972895731106103391),(1378,136904768676053),(1379,136904768675993),(1380,16712081633),(1381,14496768148),(1382,120958896734355),(1383,136905372786913),(1384,936845491127328910),(1385,68725651243061),(1386,990895283725566097),(1387,33854018585804027250196524),(1388,1013431976379195575),(1389,633902377916805766566206816407),(1390,563017031214342189),(1391,4649007398023202455628),(1392,84122438541446),(1393,16980516928),(1394,85222420037766),(1395,77077544414117043620905126),(1396,109411541114962),(1397,572019281996062758),(1398,508960090381090833),(1399,8302007728900404797638),(1400,1013430327178879174),(1401,118209782145156),(1402,12953559214),(1403,1153061709118447806),(1404,1062975421308764229),(1405,495453140528439334),(1406,109413689344135),(1407,6678387956154433765413),(1408,1144046262788087982),(1409,38387490413869084560539692),(1410,8781695141208258961583),(1411,8855464092651978825812),(1412,972877037260972165),(1413,628946084066479763372562038950),(1414,4685981958661636407358),(1415,1153045214162247888),(1416,563017031214735420),(1417,1071983720075149383),(1418,69822476669742844266422359),(1419,118757524684933),(1420,136904701681880),(1421,1153058409979633880),(1422,139100368961689),(1423,1013430876867567764),(1424,8781474434586324025489),(1425,132506252222647),(1426,127005875388591),(1427,1148544911525994674),(1428,1139531663682142356),(1429,9445872513900143747260),(1430,1044962122310688903),(1431,792724804889419792),(1432,1080990362527146085),(1433,1153061708313157822),(1434,1085493417432490132),(1435,124807187701924),(1436,124806717800596),(1437,633901773896658352168423358680),(1438,140750440882237),(1439,4686022469615054454831),(1440,1153061707238981804),(1441,999903582626168977),(1442,1031423832416747653),(1443,99517480599705),(1444,9408852906269715611798),(1445,55313890842610679671480414),(1446,4685981960860727042096),(1447,1148555356684542047),(1448,122058073038998),(1449,127005875413142),(1450,544992186539229222),(1451,1148550411634352305),(1452,16175079617),(1453,9335065929974743187604),(1454,140754602934465),(1455,139101174472878),(1456,100616522317956),(1457,1071984270167023814),(1458,106115154362518),(1459,9445881516150320775340),(1460,37783101318059662709923844),(1461,140199880499254),(1462,9445881516150320742572),(1463,42540427933789595742189732397735125202),(1464,140202833797313),(1465,9261305965378909757502),(1466,860283745827127432),(1467,815249400767217812),(1468,54709354136819870991163484),(1469,3136320334185749331972),(1470,968389381894357087),(1471,46733808074805),(1472,140754200223957),(1473,1153061709319749822),(1474,1787959290313760772),(1475,106115489988671),(1476,628946084029563746231822696614),(1477,1837530776884428881),(1478,15053052130835049431118),(1479,4169459613798752714829),(1480,1130522268155822230),(1481,140199880671404),(1482,14429888659),(1483,3173083187703512612868),(1484,37480722248671019093557292),(1485,59929558425677),(1487,34088551653395),(1488,572010485097603104),(1489,50583239434245),(1490,1080994217999442092),(1491,1148540514956067020),(1492,391851654649405465),(1493,83018967064646),(1494,1153060607593251003),(1495,999917327528108167),(1496,140204712845505),(1497,990910679573217461),(1498,9445872513899875115196),(1499,572019281996062790),(1500,34155991781788153232621605),(1501,69822679752751),(1502,1148557008100139198),(1503,1067415241476603984),(1504,1148550409084174512),(1506,792728651904958600),(1507,96768634265735),(1508,508960089911697440),(1509,10268893333),(1510,4685981960860727042128),(1511,563003285440167968),(1512,572025879736918076),(1513,37783101295547713162223652),(1514,4648867771589467684908),(1515,4648867771589669011500),(1516,125358017388685),(1517,8412706206641659478157),(1518,8412706206641659805877),(1519,68725651243067),(1520,1148555359906676929),(1521,14429642884),(1522,69827176046639),(1523,69825296998447),(1524,37480832969669508069965873),(1525,68726255427661),(1526,4132476041012858945552),(1527,103366375415956),(1528,1148557009375576286),(1529,1153061709319749815),(1530,1148557009375445182),(1531,999899734268543126),(1532,563000535318634528),(1533,563007134804648013),(1534,68725651284027),(1535,1004420927289540672),(1536,468430992672219143),(1537,468430992873758767),(1538,544994935452770340),(1539,3726656680789526233092),(1540,3837386691975785865248),(1541,104465886920836),(1542,1153061709319692471),(1543,1135029716073300092),(1544,77380661380308928101482672),(1545,486445941273698372),(1546,12752183431),(1547,1513271053555212304),(1548,9445881489759759950000),(1549,9482446177196128600118),(1550,468429892825489444),(1551,787368252881775604444546121774),(1552,77380587498732848476881044),(1553,200664764760108),(1554,69825297129531),(1555,1157565308946219072),(1556,1157494381789184064),(1557,468430992873545735),(1558,990910129817288852),(1559,1153060609606778989),(1560,572024229395554336),(1561,572025876515348512),(1562,4501496501875354517541),(1563,108312969494662),(1564,50583239319571),(1565,5172638446277990141194655717916862),(1566,990910129817288885),(1567,105011884277854),(1568,968378385771675814),(1569,972895727079120967),(1570,999917878961922198),(1571,572024229395554366),(1572,69826370846779),(1573,9445881522748665897167),(1574,9445881522748665594029),(1575,1148557009375445173),(1576,1085494518219399313),(1577,995412625301930000),(1578,1148557009375428796),(1579,68725181653069),(1580,140203907596481),(1581,33853944789827131569438764),(1582,76473450268042321884119185),(1583,571992890025566240),(1584,8892375605650314944687),(1585,14757962747159199006766),(1586,999917329072046230),(1587,314465183056012789434441646124),(1588,1139540462862188716),(1589,1153061708313116865),(1590,139105066926284),(1591,131400163344478),(1592,1837515932202229766),(1593,549710667369743584149977751590),(1594,8412688192243149996164),(1595,53332488609824),(1596,77380587633869974691815598),(1597,9445881516150320652460),(1598,1824027674583752780),(1599,1783495277937418316),(1600,1022439175633813654),(1601,1004420928631717972),(1602,1121517267924459668),(1603,140202162446514),(1604,77078356174462170833584300),(1605,121502545199136),(1606,1080987069898653895),(1607,563003284902903825),(1608,138000857333908),(1609,70126220933327874010955926),(1610,9297978721614351212598),(1611,106115020128404),(1612,3984965149814424215629),(1613,68726725247067),(1614,77380661420845722727334094),(1615,77380661434356521609445582),(1616,1148557009912176828),(1617,8523395679932774531204),(1618,990904630581035153),(1619,9445881522748665798861),(1620,1085481871150817420),(1621,140204713058479),(1622,117110136520878),(1623,792713258406576263),(1624,1144046262788169902),(1625,31435871794158843363450912),(1626,549493036985049138),(1627,16174760113),(1628,130307430326404),(1629,1468220762757849127),(1630,33853944789819434383802372),(1631,1035946675980648595),(1632,1044931881714614281),(1633,463906499438460975),(1634,463901001544548359),(1635,2089231806845254059076751080964100),(1636,468430992672694351),(1637,80274080768134),(1638,80274080735366),(1639,9799082121),(1640,292766964148076561),(1641,104465887019183),(1642,130300517253180),(1643,1148538315999994054),(1644,55531511914501),(1645,563017030878896181),(1646,131407076188294),(1647,1013431426489106636),(1648,140754200223897),(1649,16980123760),(1650,88859811269309688327757847),(1651,15089900570889553068036),(1652,788209658913456264),(1653,572025879736934494),(1654,77380661375778386613575830),(1655,9335097462316812411026),(1656,140204444491992),(1657,4686036006804967432240),(1658,77380661434362018496241847),(1659,122601385640006),(1660,9335065929974743072916),(1661,9445872513900143747292),(1662,126457663250569),(1663,140204444491929),(1664,9408979020801700774077),(1665,972877035583185029),(1666,139104932790465),(1667,1139516820879220909),(1668,118757524643975),(1669,118757524668551),(1670,3689691126247949647876),(1671,9335178527112722612397),(1672,67102983902949884310978694),(1673,100617327526020),(1674,8892375604550803300525),(1675,9187550532977523703905),(1676,1062977070912282788),(1677,140204444623077),(1678,84122707042437),(1679,972895731307823254),(1680,125906229543045),(1681,140204712829121),(1682,1121527164602982497),(1683,1139547609352544449),(1684,572019281391935567),(1685,508966138433806372),(1686,563003285842878496),(1687,6376087637),(1688,1126026915805282482),(1689,990910679573217413),(1690,14496768133),(1691,66498779337639292866560134),(1692,53330676228118),(1693,8117526774614507036806),(1694,1153061708514443439),(1695,1076482369484349590),(1696,1153061707238989974),(1697,4685981958111276572727),(1698,9445881521099398504670),(1699,1013431976714764369),(1700,1153060608667254977),(1701,17114734785),(1702,1153060608197435573),(1703,1153061708514320574),(1704,1139548160517644476),(1705,1148557008569901229),(1706,3689610048812018343940),(1707,76472675338142644828176517),(1708,83019436843093),(1709,5111761501465224958596606862622853),(1711,1121518367436087446),(1712,84122707067025),(1713,1148557009912316094),(1714,4612122903329531928601),(1715,1121523865665151129),(1716,999917878962176135),(1717,8191327264457945718919),(1718,999917878962151559),(1719,1121518367436087431),(1720,628946084066479763374172848263),(1721,1040453574143393927),(1722,136905372737752),(1723,1121528813937500375),(1724,9335137996365948010660),(1725,4686035998007800373303),(1726,1139538264442970265),(1727,508960090515251217),(1728,8191322758109539254407),(1729,1139529467276443801),(1730,106115489988780),(1731,1153060607593439420),(1732,1139548158973935725),(1733,1130525566757953671),(1734,549493036112338997),(1735,1139515721367593134),(1736,572025879736934462),(1737,9445818463007429755073),(1738,990910679572709523),(1739,77380144857966262831538351),(1740,136346421878869),(1741,105015642824869),(1742,571992890830938160),(1743,9408852908469007302810),(1744,1153061706366836926),(1745,1153060608667254995),(1746,9445872495206566863053),(1747,571992890495377430),(1748,4685864843627626668057),(1749,14942254526617757040644),(1750,1135039063399170237),(1751,999919528296767623),(1752,16711999704),(1753,1085480221950484616),(1754,9445872508951536083125),(1755,77380144848956864620781744),(1756,69521425955105635693084806),(1757,1044962119425228936),(1758,1067415241073754160),(1759,626473225859542464713911304240),(1760,1148557009375502556),(1761,140204713124056),(1762,9335065929974743187652),(1763,1148557009039925461),(1764,127005875388566),(1765,139104932995303),(1766,1139548160517439581),(1767,1837521980522930254),(1768,1805973140476846086),(1769,136904298733751),(1770,70126147164367078200475797),(1771,423386197419933718),(1772,140204712886465),(1773,1144046262788145329),(1774,10268852361),(1775,132506654728328),(1776,47834460635158),(1777,1837528577726980174),(1778,38386715538020300621275180),(1779,1153058409375604949),(1780,88859885128367218314625030),(1781,127008962560183),(1782,563003285440069692),(1783,4021678471983831351342),(1784,9445881522748464226476),(1785,423386197889835033),(1786,118761551470739),(1787,9445872513898734149806),(1788,84122707067026),(1789,972861642084778119),(1790,74961665921338909469622420),(1791,76775977064526833899585686),(1792,1044930232447017093),(1793,9224241336049080877233),(1794,563000534513369133),(1795,131957436235919),(1796,391858251249369095),(1797,1468229559052197894),(1798,4685909891719199383574),(1799,117110136520837),(1800,118209782366343),(1801,12282355862),(1802,77078245444430635421286422),(1803,3006791),(1804,116010624778388),(1805,792729751416569992),(1806,9335097462319832539309),(1807,1148557009375518910),(1808,76473781971626089083576337),(1809,121502545199184),(1810,1044934631164846246),(1811,125358017388679),(1812,17114800369),(1813,77077802650529023699435670),(1814,140204444491991),(1815,140204444549345),(1816,572025879535558743),(1817,960679253549839124742575448108),(1818,125907034923189),(1819,17181909223),(1820,100615582810247),(1821,1085494515601817736),(1822,70126220951341721757991046),(1823,70126220951341721757991049),(1824,104466155495590),(1825,131957302001805),(1826,279803768650400330518922051588),(1827,1130524467044843668),(1828,127555161342085),(1829,114360954593425),(1830,1153045214430691535),(1831,12839492372788973043793),(1832,4685909894469454929945),(1833,999903583162974343),(1834,4685909891720273322016),(1835,114905475432480),(1836,140204444623079),(1837,118757524668549),(1838,116561924366501),(1839,77380587593332632860598448),(1840,139104395829441),(1841,544992186538844167),(1842,1153060608130326709),(1843,968379483134885942),(1844,8855504633851362640020),(1845,77380587588826833874288788),(1846,55528894382085),(1847,1148557009174143198),(1848,14831755346),(1849,17181909233),(1850,633900261816965561004399952024),(1851,1139538264443338925),(1852,33539064520742),(1853,47832447000584),(1854,1144046262788169905),(1855,9445872508950931742893),(1856,139103322218702),(1857,423386199231766547),(1858,1044935729871003783),(1859,255042852133805447216663412740),(1860,891808943554232455),(1861,999919528229519510),(1862,47832447107091),(1863,563017029469773901),(1864,906210194015852816455990435893),(1865,1013427024415490181),(1866,508942495712141344),(1867,140202699505868),(1868,17114587340),(1869,131956697145449),(1870,4686022496006085025847),(1871,9408884439712303276198),(1872,1080989263283847228),(1873,1148555359436914863),(1874,117110941851801),(1875,131947905556497),(1876,1148557009912447198),(1877,1139548160517742780),(1878,9408852905719624155286),(1879,1153054010859307213),(1880,508963937866604583),(1881,1153061709118447809),(1882,84122572832900),(1883,563017029805154349),(1884,292766964148019217),(1885,8191327264454321799303),(1886,4685981960860726591535),(1887,69826371084375),(1888,572017629976780822),(1889,3763487110841554223108),(1890,38386900045993434027507756),(1891,4027015221),(1892,140204712927415),(1893,1022438075987951764),(1894,53332622811168),(1895,139104932995288),(1896,572025878327337013),(1897,16711983320),(1898,1044935730676310151),(1899,3763342978061292322820),(1900,8486529194685113376822),(1901,191870819483724),(1902,37480131907821365780660300),(1903,1992455546985175367684),(1904,8781695141205171814550),(1905,130857387729079),(1906,7084121750184204754999),(1907,572010484829167638),(1908,118757524684945),(1909,2140065532221906542598),(1910,572017631654699070),(1911,139104932864215),(1912,572017632325853246),(1913,118757524684935),(1914,972861642219077764),(1915,572013781216305199),(1916,1153060608667254963),(1917,130306893258900),(1918,8781695141206178611372),(1919,3542193746401240399948),(1920,67103352950438941372235908),(1921,314474552341826793549437788213),(1922,4686022496006420889679),(1923,1044962122311327879),(1924,1148557008100057241),(1925,13503521126143398363185),(1926,100617327837351),(1927,104465886970006),(1928,9408965508355497320620),(1929,391847256133115929),(1930,117661570228361),(1931,1062976521022226596),(1932,1071984270166999175),(1933,3763541157889266212870),(1934,71939609680763667063554182),(1935,309519165997544756920166334510),(1936,1071984270166507591),(1937,4827785482278566801817606686490711),(1938,391843405828792327),(1939,549493036447842323),(1940,10268885125),(1941,85222151471236),(1942,4685909891719199383577),(1943,572008833883758630),(1944,9335065929974877429893),(1945,8191327264456335212694),(1946,118759537975432),(1947,104465887043750),(1948,468429893160902701),(1949,118207768854664),(1950,118210252169382),(1951,1842007985816510510),(1952,563003285440045109),(1953,436884902143983641),(1954,68726725238869),(1955,999917328065290406),(1956,279808000370424894123485380652),(1957,69827377856572),(1958,4686036006804967137335),(1959,2576175538225075449395465706487852),(1960,11073454133),(1961,118210453495974),(1962,572010485164728400),(1963,34156176249234388490338350),(1964,1040453574210543769),(1965,14160724053),(1966,126457663250575),(1967,572024229798355023),(1968,69826370871355),(1969,1842033274382549031),(1970,68726725271643),(1971,15053106176229332729888),(1972,1842020078028251140),(1973,68726724976693),(1974,13429788191944442781740),(1975,27203708975711765798461486),(1976,117661570228375),(1977,508942496182009901),(1978,13221158997),(1979,3763397025106856566790),(1980,37480869840641306955325488),(1981,105007723020320),(1982,1819524072808636460),(1983,11678351515),(1984,8892375605650314879142),(1985,91813382119446),(1986,990900232534524037),(1987,74961665921338911348695190),(1988,554003234286264358),(1989,4685981958661636603942),(1990,240189082819664412155060797484),(1991,468430992672546863),(1992,116561924366473),(1993,9445800442560935329997),(1994,4169432579004164341805),(1995,1139531663681945745),(1996,508963938873499696),(1997,508942496181723153),(1998,9408979020254294057180),(1999,572025878461669447),(2000,572025877991931983),(2001,743156068171702373),(2002,15053101663283588055116),(2003,9335178533710396661980),(2004,1139543212245663908),(2005,1148557009375518903),(2006,68725584339004),(2007,30226281806191365070143494),(2008,563017030409134125),(2009,1139541013222080686),(2010,999896435800588430),(2011,15101305038),(2012,240188478356786131135161884676),(2013,779202459658715272),(2014,4685909891720541560857),(2015,127004801384580),(2016,1139543212245655733),(2017,77380587507742243063070774),(2018,1044962118888358033),(2019,136904768757886),(2020,4501505510174120886311),(2021,572024230267854903),(2022,1148557008301686965),(2023,3689691126247949672454),(2024,4686022496006420889647),(2025,37935298846725),(2027,4685936904520669257750),(2028,563009883046584356),(2030,55529699713069),(2032,9408979020803512828085),(2034,138544975372373),(2035,508960090515578897),(2036,139103321440310),(2037,4501505510174121058354),(2039,1148541615004565708),(2040,139100503318681),(2041,68726725025851),(2042,8265033158360258347104),(2043,441397847553171511),(2044,4095636601008636354566),(2045,8560329705973257527431),(2046,9261089781600605954142),(2047,106115691372716),(2048,869295345343234198),(2050,1324114369768120326),(2052,1837538475210555468),(2056,572019281391763503),(2057,9335083949869669654692),(2058,7305658333200229924999),(2059,69825297096763),(2061,9335079391288017813558),(2062,3763586205431351590988),(2063,1783494178157273166),(2064,9408663734191759081622),(2065,16980353120),(2066,3689731665791421562884),(2067,15053110685878018875453),(2068,454899300049502253),(2069,1010193228048634083570570797104),(2070,1148557008100139191),(2071,77078356079876674463203382),(2072,10847144930335655092230),(2073,77380661434346623453364278),(2074,127005875159187),(2075,9445881521099398504638),(2076,1130533264413204676),(2078,9408979015306290380975),(2079,972861642084761732),(2080,106115624304689),(2082,14905261980171605827628),(2084,8892371075658985816209),(2085,1085494516071653521),(2086,140200014921894),(2087,990898033645813908),(2088,12953559217),(2089,140202833617079),(2090,391858251249393671),(2091,106115489955995),(2092,132506520928429),(2093,132506520682669),(2094,140200014872726),(2095,140200014872729),(2100,8560320680631389782152),(2101,88859885128367218314625047),(2103,563009333223759925),(2104,67623992074276),(2106,84122707066896),(2107,127008962543780),(2109,1819489987679658030),(2110,100615448477828),(2111,12282159236),(2112,563000534983155748),(2113,37782953708079374922121269),(2114,83023128215684),(2115,1139543212245418148),(2116,1139541013222342862),(2117,8855513642150263242902),(2119,626473226597592430476897976465),(2120,95117554851974),(2122,1153061707238965398),(2124,222852783929048801469377454126),(2125,10402971780),(2126,9798991877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716915,get4 s2716915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c14482691255 0x2f1a275ca5f069b 0xddc22b492b848a 0x15d2537c4df14db) (w 0x3c7a5cec5f30326 0x6d44124bc38b7a 0x35761798822836b 0x18ba78fc2050d7d)) (q (w 0x1b527eac6350786 0xdc44ec4fdb8c32 0x2d0663d8b4093b3 0x19c2240c4811ae9) (w 0x16b46774c7b8b5e 0x184c7374cef8822 0x1ab42ec83169cdf 0x32dc535435186a2))) (q (q (w 0x24a413688d307ba 0x2cfa535c1a51b92 0x29cc66d4b3f8612 0x3f8e0da8fdf85a2) (w 0x21c275ec2271d79 0x1bdc4354fed8cf6 0x6d41688b10a007 0x21bc37090031fda)) (q (w 0x17b42c64fed9b32 0x401e0d28dfea007 0x3bd2536c4e714d9 0xbfc6c8500b817a) (w 0x3fb67f68866a01b 0x1b52807c6130711 0x282280cc15f1c0e 0x40ee29b8a09834a)))) (q (q (q (w 0x63c1c98ce70af1 0x95c12e829f14da 0x21a42f7900d04f6 0x42c007903b0022) (w 0xb44225886b020a 0x28fc25384af01ba 0x369c41c4a6d836a 0x21c406e81b514da)) (q (w 0x339e54d855e94db 0x3c3a81dc01b16fd 0x19946734f0f840e 0x2fdc806817f0542) (w 0x1244348b51082a 0x21c42d7886b16a2 0x1bdc37086750a46 0x29dc0da4ce78b5e))) (q (q (w 0x402e064900aa087 0x3fb45368ce72085 0x21bc6cc86f70dc2 0x339e2558ed094db) (w 0x372415286c711a5 0x28fc0da4ed1834a 0x29b653688650956 0x21ba7f6cafd001d)) (q (w 0x16a47684a6d94da 0x70410681aea087 0x63c14b5047838a 0x418e2fa894ca0c3) (w 0x419625784a71299 0x29b46cc86fb1099 0x151421a4a6d90ca 0x105432d893b20cf))))) (q (q (q (q (w 0x2e1a836c67b04b2 0x8045eb4b87858e 0x41ce7898bd7852e 0x21c283ccc230b95) (w 0x2a9c536508d89c2 0x5945764a6d90de 0x24e41a58e40954f 0x28ee1958a3a95db)) (q (w 0x124720c32d054d 0x100478a5093834a 0x28260858a08a12f 0x427e6cc8a6d1ce5) (w 0x238267bc37519ed 0x16a433b50a189b2 0x427c51e8fe2a147 0x21345368d9918f6))) (q (q (w 0x427e27f85289fc7 0x21ba852c1350289 0x260c6764fe39fc6 0x33b6438833101f6) (w 0x219a853cf4110c9 0x23f433950a998f6 0x21a2856c0192157 0x17bc71850af9c6e)) (q (w 0x42ce724818ca163 0x20e483682ef10e1 0x3f8c0da88651ba6 0x374e20a8a471b32) (w 0x19da68dcd1b10e1 0x29b48544fe38b5e 0x29b64378dd31b32 0x400a6e9c37b1d0d)))) (q (q (q (w 0xfdc3194e8786ea 0x409400d8434a007 0xd2c76a506d84fa 0x5a43f250b592be) (w 0x4bc399873e8fcb 0xb3c16481790946 0x10cc00180e9015a 0x964836827b04fa)) (q (w 0xb3c0bc40e9882a 0x10ca097c27b04fa 0x742399c4350f6a 0x42de12287b58472) (w 0x29b434a84150e65 0x42ee38a8f7ca173 0x10d421983631f71 0x3da47d24fb9882a))) (q (q (w 0x105421a843306c6 0x1a544608733071a 0x1b02399c41514da 0xd8c38a8fdd1efa) (w 0x3940708415086a 0x3df48084fa58d02 0x3e9439950bd8eba 0x147a399c1b51182)) (q (w 0x59c7dc8fa587d6 0x43061278a9ea17f 0x2932822c3012089 0x25a2861c6150666) (w 0x1647b450c5846e 0x432602c811aa18f 0x59c27090bf0229 0x9b47c081d0a17f)))))) (q (q (q (q (q (w 0x432e10382a70cca 0x1004866c4070735 0x2dfc7d7827ea19f 0x43460ed87709f5f) (w 0x1bb443250d38552 0x435e5368d9921ab 0x435c53684e11281 0x2a546cc49419b32)) (q (w 0x401c4344a9594da 0x23d40648d56a1b3 0x250446050db80d2 0x3b540f18e84a1bb) (w 0x3a1603081290cda 0x29b436b844b21b1 0x20a43614ed59b32 0x3ca471c800f04de))) (q (q (w 0x2f4742800e9053 0x17bc7878f291052 0x20346cc89411daa 0x3664375886b1072) (w 0x21c486e80dd14da 0x20a66cc8a6d0dae 0x8e40c68b011a49 0x70c0e08055048a)) (q (w 0x3c4348083034e 0x3ba43368d431e52 0x41d43fa80bd00d2 0x1b5c13a8a950fca) (w 0x25045368d990dd6 0x6d486b90dd01ba 0x21344068829060e 0x21c46cc8a6d0dde)))) (q (q (q (w 0x19b66cc8a6d0dae 0x42fc21a8fd32049 0x3840728a95082a 0x435c3368167022a) (w 0x366453686d710e2 0x19b45568a6c8cdb 0x2a4c435466d9b32 0x219a414ca6d1b32)) (q (w 0x19b46cc8c7b2172 0x3baa4a0c4e509ce 0x1ccc4334a95845a 0x25043368d9918f6) (w 0x19b46cc80192156 0x3c04189648e67 0xdd483a8f29017a 0x3f9c3fa8aa100d2))) (q (q (w 0x19cc24288c101ba 0x3664225842f1072 0x138428888290cda 0x350c85749418e66) (w 0x20a44a0873309c2 0x1212399c66d1b32 0x2a4c339851119da 0x112c21788392156)) (q (w 0x19b45368d990032 0x3fa424248298e66 0x44c225842f0ce6 0x25964fc86ae9283) (w 0x366433687331281 0x42ba414c82914da 0x21c24a0cd990cda 0x256c13d4aa18e66))))) (q (q (q (q (w 0x7bc50b8b2e92b7 0x1ab464484a103d2 0x1a1c4fc81af0d5e 0x2ab6714886b18f6) (w 0xeec0a2814f15c9 0x53e14786ab0f9a 0x14340a784d70735 0x2ab41998d630a0a)) (q (w 0x31ec7148687051e 0x2f1c50b87f4829f 0x1ab464484a103d2 0x2ab643586870d5e) (w 0x4f4199808f02ad 0x2f40078aad13f2 0x31ec0a7811d0192 0x2a844068e291b86))) (q (q (w 0x29b485689410aca 0x20a4145866d1b32 0x2e0c17f8f12829f 0x53c19184d910e2) (w 0x29b40da87331052 0xb84426414f8cda 0xdc2414c66d0e67 0x83c4b449418012)) (q (w 0x114c06e8b4a94db 0x2ab66a988c69543 0x1a1c36783e11705 0x2cbe10c82a495cb) (w 0x1cce42686ef0e65 0x18542c44bc790da 0x24e452b81bc99db 0x14dc71a81831cee)))) (q (q (q (w 0x230405288ec9aa7 0x105412c8e0913d6 0x35646fe40a589c2 0x3566225842f017a) (w 0x356441c90b5001d 0x21942708d35014a 0x1ccc225842f0906 0x21c441286f50b22)) (q (w 0x354c74d40a58dba 0x1bcc5e3880d014a 0x21a4414859105c2 0x642cb8ce2814b) (w 0x162a052c0a5178e 0x3ffc14f48299616 0x2c2e13381a51a0e 0x2a22683c5e70d61))) (q (q (w 0x3fe435e4d358c9e 0x194c4f5835f0946 0x248c83690250866 0xc5c125435f882a) (w 0x356686283548497 0x164445c8d5311b5 0x24ec1ab88ca9ac7 0x24ec2a5892286af)) (q (w 0x2c526fec0191b33 0x98460d831d034a 0x642cc8b311122 0xd7c7fa883e962b) (w 0x41b432986bd0ace 0x114407280e106ea 0x7400c84151182 0x1a5458a8261104a))))))) (q (q (q (q (q (q (w 0x1bd43798bc7014a 0xc8c60d401d85c2 0x2cc44488b0b09c2 0x6405286950b32) (w 0xb8437a86f3178e 0x165c44c435f803a 0x66c5858b159136 0x741af82611ac6)) (q (w 0x1bcc5e38019014a 0x1b7443840a585c2 0xbb405242e185c2 0x33b200ec2e1003a) (w 0x2132052c1d114ae 0x1284218401d803a 0xd7e26286ae85c3 0x1acc218c5d903a1))) (q (q (w 0x1abc32e868b18c2 0x27ce4f981d0898b 0x27e417d860f1be1 0x2f1e0c78e869617) (w 0x57a486c32b1219 0x167c68c4c1b840e 0x34660fa814299db 0x2fca6b1c61d1499)) (q (w 0x81c3bf4e0989b2 0x38e638a907a9c6b 0x3eca742c5f720c5 0x81c4f94ed58d16) (w 0x1aaa4f9c6b10bbe 0x2e62774c5dd09ae 0x38438a4fb38746 0x3fd612d894c9fa7)))) (q (q (q (w 0x1aca3e6c3b10f99 0x3b564fc86af1daa 0x3fba6b1cae51ac5 0x1f343554fef95ca) (w 0x7442f186b28f9b 0x6a47204ff993f2 0x409635d86329c83 0x2c12831c22720f5)) (q (w 0x17c47a4506d8c2a 0x3ec84589b29e93 0x5a41a3508b8662 0x250e0648942a157) (w 0x3c72856c3850b15 0x23e049808f043e 0x383a049c5011d15 0x11bc798421f84ce))) (q (q (w 0x1a6634c90269c1f 0x3aca625c6db1895 0x1bc472f4e8b8dd2 0x313e2858c4e9cbf) (w 0x2d322e6c1d90b99 0x1b9c4d04b4d8b2e 0x2c2e36c8b0a9343 0x354a759c4f91eb1)) (q (w 0x85c0474d538b46 0x85e0c989f4811f 0x40c24fac6611ff9 0xc2c6244f1d800a) (w 0x29ae2d38a6a9e63 0x32e27acc2f912a1 0x111c2ac8d370012 0xa0c33086b10cce))))) (q (q (q (q (w 0xbe406c828909aa 0x34de3768ab48ab3 0x3f3a6a6cd4d1cc9 0x11dc7594e65806e) (w 0xb1605e82c49d67 0x2de24f9c9f913e5 0x40f46fb4b798b32 0xcac63c4fcf9706)) (q (w 0x409e34383331ffb 0x21c27d9cfb30c65 0x164c3365031930e 0x42be2c8814ea07b) (w 0x10c2818c01d2062 0x27e435786b30d16 0x112c2178aaa8863 0x42d600e8113215e))) (q (q (w 0x19743458e7703a1 0x1bb433849f393e6 0x7485790b52173 0x42fe1b88562a16b) (w 0x27cc0bf85df09ae 0x21a40e6859310ce 0x3ec79490071e1e 0x20340a78a9310d6)) (q (w 0x1ad4857844b085e 0x40c441c801d216a 0x746d488249e1f 0x53c6cc80e89e53) (w 0x3a600e8ee701d6 0x3a447e90d50ced 0x3c3c794801d215e 0x2032074c8252062)))) (q (q (q (w 0x3a485a88391fe2 0x3b9c85c88648cef 0x366600e90af01ce 0x2a4c434859310d5) (w 0x112c4338b1d0426 0x20346be8275036a 0x40c46cc801d215e 0x2cea074c0e90cee)) (q (w 0x1e020dac689097a 0x19841534213834a 0x3a6074886c897b 0x35040e889f91899) (w 0x1ac233bc6d91476 0xf747b847818cba 0x31367718deb14d6 0x12841ad90390d61))) (q (q (w 0x36660ef862e9afb 0x2d0e1038b4317ed 0x3e4270bce170c01 0x60c5388a9913e2) (w 0x3ff470f4f0f8a6e 0x3ca636c86872186 0x18125dacbb5124d 0xccc7ed46059482)) (q (w 0x18c0914f718a1a 0xcd67da83349f23 0x41d258dc6eb1635 0x89c3af4fb581ba) (w 0x277c1a64fdb845a 0x248c6be84329ffb 0x3a400c8591082a 0x1b0c19d8a729afb)))))) (q (q (q (q (q (w 0xf1c28f8a738d7a 0x105427089eb077e 0x12a42518f1aa063 0x1054229803d11da) (w 0x105427089eb2062 0x3cbc5e386c2a063 0x1ac281cc4e113d6 0x40e2170c5d105c2)) (q (w 0x19941505075860e 0xdd45d5877ea15f 0x6a4582858b043a 0x2eae29b80190b22) (w 0x176e65b85db0149 0x32dc0e885d90fc5 0x1b6470f8cab0656 0x16544544cab90e2))) (q (q (w 0x165443450b59142 0x431607480192173 0x223a655ccab10ce 0x40c44324937926e) (w 0xbfc36150d78aca 0x163433285ed054e 0x114c1ba80dd0b16 0x20ac86cc4e113d6)) (q (w 0x69400c8591082a 0x37f441f50d7a1ae 0x20aa818c5652062 0x210286ec82120ea) (w 0x4374818888d20ea 0x435c00c8591082a 0x40c6074801d1956 0x128413f82c70989)))) (q (q (q (w 0x105449184330a96 0x1bc407480190b22 0x20e2818d031104a 0x209407490311bfa) (w 0x37f643390c510ce 0xd1c1118a330c99 0x9fc0b790869467 0x35f421a82c706b6)) (q (w 0x11426bec5d1082a 0x35f46fe45678ace 0x2c2c4544d7d904a 0x20542ca88169bfb) (w 0x164420a90d8a063 0x21940d280e90032 0x41d441c50c59956 0x7400c8591082a))) (q (q (w 0x32ac862886501d2 0x39941df8fb8a0eb 0x12a408d89eb0a3e 0x248c08a851d01c2) (w 0x3996270841502ce 0x747328ff12061 0x35f40748019126e 0x3e1a00ed0751956)) (q (w 0x3ef4773903101ba 0x41d449b801d1db2 0x19ac217844b1956 0x766be80e90032) (w 0x19741ad82f905c1 0x740c18fa9210e 0x74200ecd7d082a 0x219a170c9df175a))))) (q (q (q (q (w 0x425c3254937a172 0x8ec3058ddf1dfa 0x39fc305c2e1039e 0x164420a844b1ce2) (w 0x646be801d0de2 0x3a400c893701d2 0x35f400e86f11b6a 0x2c565988b14803b)) (q (w 0x292598c65d0d5d 0xca414f866504da 0x3a6c00c4bad834a 0x122655c01d01d2) (w 0x165c4174d7d843a 0x2eb40244db59062 0x39dc00c85911756 0x3a400c85910a6e))) (q (q (w 0x21aa024ccab003a 0x165c4344bab803a 0x1245d5cbab175b 0x20e2024c0e90032) (w 0x41dc732c16f1276 0x2094655892306b6 0xb2413d40498092 0x2eb65d6886a9ce3)) (q (w 0x21aa773c0dd1b4d 0x1245d64efd8b2e 0x76074801d0032 0x32ac00e8f7514e1) (w 0x7607480191756 0x232435e8c311399 0x21846f388648093 0x412c21840e990da)))) (q (q (q (w 0x42f24e6c7fb09aa 0x25e25d5c2c9059e 0x5d43e34cab884a 0x11427c3cfdd04fe) (w 0x1e2c3c78e0b091e 0x123c07284529c17 0x1aba705c78f1c16 0x1bb40744fa989aa)) (q (w 0xb1c7d440e990ca 0x314212896c9f73 0x352626a8d4892db 0x3ef643d8fab1101) (w 0x1f2e34387cb11d1 0xbcc218823f06a9 0x10c672a851e847f 0x23a637886d9112d))) (q (q (w 0x39561a190630689 0x35c0a54ff19efa 0x102404e504b80e2 0x57a0a6c135029a) (w 0x412c00750638116 0x29b41ac507592fa 0x16a45554a6d86a6 0x74225887d1557)) (q (w 0x6948218dfea10f 0x198406e8dc89bff 0x38dc69c885aa12f 0x63284bc6af212e) (w 0x42f60de8e4903de 0xa7c85e81e9040d 0x197433285370d62 0x112c2d48dff1412)))))))) (q (q (q (q (q (q (q (w 0x72c63150c5834a 0x425c862886c98c7 0xa9a843d08709aa 0x9ec12b8a431ef6) (w 0x425e6ed81be9ef7 0x38dc42d81671ef5 0x83c0e850c5834a 0x199414f82b7041f)) (q (w 0x37fc0de8a0903ca 0xa8a86bc1a50b52 0x6947bd50dd9486 0x14dc78b4f7b82ce) (w 0x435c7bd885a9e2f 0xb1c13f816f218a 0x3a27bdc44b210e 0x747bd88930b52))) (q (q (w 0x89c7c340e9904a 0x3a607488389127 0x2c027bdc6ed1c6d 0x19842c487c91c82) (w 0x421e0d286af1662 0x38f27bdcf7b10d9 0x32c42c44e3d834a 0x1e410384bca18b)) (q (w 0x35c734814b0d62 0x1ac40138e46a1af 0x131c06b8e690296 0x438606b8d56a1bf) (w 0x38da074cf7b01d1 0x30dc0dd4f7b8dde 0x9424484450046 0x41fc333826d1272)))) (q (q (q (w 0xc745b2829f020a 0x21f422581a512c2 0x96342801d1ef6 0x3a40128f7b108d) (w 0x30c41849098804b 0x194420d88c904f6 0x43646128ecd0cb2 0x256c28e40e989c2)) (q (w 0x2fcc15184d904ae 0x37407488810d0e 0x21d44278167022a 0x1312413c01d104e) (w 0x13160d2882709aa 0xd1c08d82231981 0x59c0b189cc92b7 0x69413f816f12b6))) (q (q (w 0x268c52190ca939b 0x59c270851f07d2 0x6944e6882b106a 0x1a4486c49a39f56) (w 0x2736411885310be 0x3eac26282c71346 0x225a262c1a5104e 0x4540b3833b0d7e)) (q (w 0x2c0410e84bd01ba 0x19e42c487c90bda 0x69426a86af1662 0x33063438fa89347) (w 0x268e0d288271346 0x1a1c3e48ae9210d 0x196426a86af1662 0x69441389a304f6))))) (q (q (q (q (w 0x6fc032907e9347 0x1fec4fc82391c82 0x5bc4ad816702c6 0xb1c13d827f04ae) (w 0x421a4d1c1a51346 0x20d472884a11486 0xee474c4ae982ce 0x1a1c4938bf30d5e)) (q (w 0x8b47be4ae995d2 0xd1c1a18e0b1f53 0x394428f8ecd07d6 0x382e0b3856509c2) (w 0x1f2c0e8826d21b9 0x1434282839b09a2 0x382c41a8bf32186 0x20c40b38ae9058e))) (q (q (w 0x69441389a31056 0x388c59849a3898a 0x17dc3af85891716 0x9f435e81db0bda) (w 0x405c32c86510836 0x217c4e684e121b2 0x209c660882310a6 0x1b4406e90a095d3)) (q (w 0x13543e583292042 0x273413d868704ae 0x208c42c8ae9058e 0x69441384c51346) (w 0x3ef40b380e8898b 0x21c2413c01d10ea 0x3a60d2816701d2 0x16224d1cf5112b5)))) (q (q (q (w 0x197433c84bd14b2 0x273686585d90d62 0x58c02b8d570ff5 0x41fc08a811701ae) (w 0x209c26a89cd01ba 0x23a407481a50c42 0x27e2074c6d901d2 0x59c0b187fb2092)) (q (w 0xb1c13f816f12b6 0x122074c1a501d2 0x3b3486c86510836 0x20ac41a816709c2) (w 0x159431086d901d2 0x38843fb4049834a 0x39dc0df8b07048a 0x9b413e80a502de))) (q (q (w 0x3ef415182570cca 0x3a634386b5034a 0x6fc0f48abd0d61 0x9f4052861302de) (w 0x95c332826d11a6 0x6941518687034a 0x209c16389a2904f 0x46c06e805701d2)) (q (w 0x3a60d28167022a 0x46c06e8057104d 0x199459648e9822a 0x694151882720ea) (w 0x1946ab482789aa 0x209c4add07f01ae 0x23a40b187fb104f 0x196467b48e989aa)))))) (q (q (q (q (q (w 0x27e413d8ea31d3e 0x3a443a88e9058e 0x3a634381a5003a 0x23a629b8185157d) (w 0x38044e6c92b001d 0x39dc3f58e210fde 0x1994136826f014a 0x20c40b38a430546)) (q (w 0x1c1434380e91056 0x13140d2866b0092 0x234c5514049804a 0x1af417f85ed0b1a) (w 0x138486c86511192 0x9143f0893e81d3 0x40bc0df85990446 0x294362816f1cee))) (q (q (w 0x199413688d304fa 0x37402b82a304ae 0x1a5461481150236 0x694074885f0d0e) (w 0x1fcc26a88268fc3 0x7442787e102ca 0x1f860d280e910be 0x27e430a82391641)) (q (w 0x95c86e81650fe6 0x217c3f082c704f6 0x124411885301d2 0x1260d28025098a) (w 0x25cc35784fd18d9 0x87458084c5899e 0x2cc425e85890f92 0x13f626781a50d5e)))) (q (q (q (w 0x1ac40a9865d0425 0x7b40f787e18292 0xd1411181bf031a 0xa9c84982ff21be) (w 0xf7484b47eb834a 0x234c13e87c902de 0x1fbe0d282570cca 0x1fbc26787eb10c1)) (q (w 0xb1c27e86f100ae 0x45408d80dd1346 0x38f23f5c1a5003a 0x13f459887c900a2) (w 0x37da27ec4cf0896 0x88c0df8e3f0cba 0xa9c72082ff0682 0x18f473e4827834a))) (q (q (w 0xdd40df852b0b1a 0x238422a805709b2 0x209a31ec659022e 0x95c0b7863d01ba) (w 0x13f4163827b04fe 0x13f60d284cf0896 0x154c2a883a71d89 0x195c13b8a9d0ac2)) (q (w 0x3afc5c6463d8ca6 0x1d642fb8ebd1dda 0x18f47368f690e1e 0x3940708fdd0592) (w 0x18f444983408c7b 0x3cac0a4463d81ca 0x1d4700892b0296 0x209e0d282a7040e))))) (q (q (q (q (w 0x9bc3f78b2d1999 0x209e3fb88270cca 0x435c103897d1399 0x15443fe4893900a) (w 0x3aac49585b51d36 0x1364109865d001e 0x84e32b8277153a 0x1ff440085990c79)) (q (w 0x28c32e90c48c7b 0x6fc0f781ed0d62 0x3a0f6c245034a 0x38040f6805f12fa) (w 0x390431e8207034a 0xa9c849889305fe 0x7b60d2801d104e 0x79e0f481e70fc1))) (q (q (w 0x5bc13f821304f9 0x25f486f81e7037e 0x81c0d2889305fe 0x424c0f6811700ae) (w 0x6942678827054e 0x2cb471e41e7803a 0x79a0f6c6650fde 0x112c0f68e4113f2)) (q (w 0x6fc09987b483cf 0x355c03880290292 0x7b63fb800f1c02 0x42c00788e921bd) (w 0x5f46dd41ef820a 0x42c082800f040e 0x6940f781ec8427 0x7b6082810b099e)))) (q (q (q (w 0x11541e280371d85 0x9ec32c825d11c2 0x3c00881ed058e 0x42c082811700ae) (w 0x159400e81e701ba 0x7b66be8ee283cf 0x58c27e86f103cd 0x79e4128ec90fd6)) (q (w 0x21320f7c08b0735 0x126024802503ce 0x11046998ff906e5 0x39041938df70cbe) (w 0x2dbc77c41e7854e 0x1c140f386610cce 0x1ac20f3c66b09aa 0x13542208d331972))) (q (q (w 0x95c333827b058e 0x79e0f386870546 0x3c3fd84d521c1 0x45c0b3816300ae) (w 0x3740858105022a 0x218441281a503ce 0x19ac00e844b0912 0x536038814c83cf)) (q (w 0x3e1a193c63d1009 0x27c1934455a0f6 0x37140a881170a4a 0x6ec1b9814900ae) (w 0x81c0f485e303ea 0x5463338ec905fe 0x244026808f1711 0x112c0a8815f001e))))))) (q (q (q (q (q (q (w 0x199476485a7034a 0x32e46e2852304de 0x3f4a0a8c6670b46 0x4547f880311cda) (w 0x3c435886710e2 0x1abc86f815102c6 0xb1c167816f0d62 0x1984137827b04fa)) (q (w 0x168c2d38dc904ae 0x3e1a0a8cec9099e 0x13f618483278676 0x3c06b8d570fe9) (w 0x15c0b181050216 0x54406e8115022e 0x7401284cf10c2 0x4540708daa82a3))) (q (q (w 0x148e13d8e6d0676 0x18f61a18fa9068d 0x169c0f381511049 0x9601280490b46) (w 0x139420d8681092d 0x96012884c8093 0x9fc0a8c2c7153d 0xd2457681bb02de)) (q (w 0x2d920f3c11700ae 0x20940d281e701ba 0x542a94025804a 0x1b6c27f8fce83cf) (w 0x71c83d43498d0e 0x20e231ecff10c7a 0x4052012c80d004a 0x9b415347e180be)))) (q (q (q (w 0xcfc6df47eb8652 0x199414f47ef858e 0xdd42f682ff0b1e 0x114c22b891f1192) (w 0x17b458984508fef 0x2ea2413c6c31192 0x39c76085ed1e42 0x3dda449c0e71f06)) (q (w 0x80479281db0552 0x3c4c14b8e7b1196 0x24fe07382591276 0x289c6eb8bc7123d) (w 0x9449f882492fb 0x31456640258aca 0x9fc0ea83469347 0x39c4be49cd859e))) (q (q (w 0x3dfc0ae497d89c2 0xf5c1ea822114b3 0x1dc379840d1547 0x2b3604d80a11ab2) (w 0x40e2012c0251019 0x2832574c4e11192 0x2592583cda719ca 0x185c2c7496589aa)) (q (w 0x16241ee839a9627 0x111c52b83690b16 0x14dc32f868b0d12 0x31bc7914b218b46) (w 0x30fc32e86610cf2 0xda41cd4b6f8cf2 0x3a60d280e89713 0x38d25c6c1a91da9))))) (q (q (q (q (w 0x1fdc35780dd05f6 0x59c1a14bc796de 0x30fe1b98e4697e7 0x13543448423151d) (w 0x31b61798d58951f 0x31be2d48dff0ce1 0x213265cca310fe9 0xd7c1cd4cc19ef6)) (q (w 0x423c03b8c3e86bf 0x30fe26a814b2096 0x25921a4c4c70691 0xe6a666c6872186) (w 0x2c2c4b94ce58272 0x224199822099ef 0x355e30a81a10472 0x14347544d599f2e))) (q (q (w 0x32841af4d7d8c26 0x1a1c8618d7d13f2 0x17b44d9435f8dae 0x9c011809c9afb) (w 0x368c2234dab86e6 0x114a6d1c3ad0762 0x36fe2728dbb8836 0x2c1e3ac874d160d)) (q (w 0x1b0c0c78e8713d5 0xc1c27089bd1192 0x356626a8d589bff 0x272700c0f52069) (w 0x34477a4e0b8106 0x3444794e238182 0x243c77940d18182 0x243a479c9b901f2)))) (q (q (q (w 0x23cc092490f803a 0x3a71ac90f003a 0x38d40798e3f9cb6 0xa3c00e88f3121e) (w 0x23ce012801d11e6 0x14bc72687c12199 0x243e378847d098e 0x1acc34585d90495)) (q (w 0xdcc6e2424b8d5e 0x2be62da8af89b8b 0x38d606684d51cd5 0x13543578b8d16dd) (w 0x295c5e34b6f89c2 0x2f1e17d82e7171b 0x323438b865d1625 0x8e40448da30f9a))) (q (q (w 0x295c0348f97150e 0xb9c17d8bc70fe2 0x3f9c06684d51c6a 0x144419b87051196) (w 0x40a45834b1389c2 0x2e340fc884504b2 0x38d417382fb13f2 0x226c612856509aa)) (q (w 0xcdc38284e11626 0x2f1c5b742e78a22 0x1632583c4d509c2 0x368c2068c8d0c2e) (w 0x9940348f97150e 0x135458387f10b46 0x14444658fe7019a 0xc1c574426589c2)))))) (q (q (q (q (q (w 0x168c0748845160f 0xcdc38282e704ca 0x3ec48b42658a22 0x2c4e691885885cf) (w 0x16b455e860d0c89 0x23fa322cdc10ba2 0x18345af839b0982 0x3a6436948ff8c1e)) (q (w 0x23fe653832511fe 0x3a645b7cd3d12c9 0x21325c6c687194e 0x13541254bc791fe) (w 0x2b941cd424b85e6 0x20c448584c109a2 0xa02485c32511fe 0xc5c3308c8d82f6))) (q (q (w 0xbb4128892106a2 0x242e485883506a3 0x31e41cd832b1a9d 0xbc44638d009243) (w 0x17640f2864885e3 0x1a245c448c787aa 0x27524a7ccfb129e 0x231e3068df1118e)) (q (w 0x253a63cc4f11a89 0x18440e84d01957a 0x19743458e77196e 0x2db2308c5ad0ba2) (w 0x108c2788d9f0572 0xe6c26387cb1266 0x1f6215cc871194e 0x312c438468b8e9a)))) (q (q (q (w 0x131c6998dc48fb3 0x111c5ec814496db 0x1846308894e97b3 0x253e23e84231b05) (w 0x14bc0da8da50735 0x39320dac4c708fa 0xe142c74d8388fa 0xa020d5c6170356)) (q (w 0xbb44ab81830cc2 0x131c6c181b492af 0x369432f8b6c836b 0x39ba5b6c4c70f9a) (w 0xbc460c4d9f89f6 0xc2c3ae42f184a2 0x34f426089209833 0x1a1c4178e99027e))) (q (q (w 0x141409f4921994e 0x409c6a7839b0982 0x368e8148eea827f 0x18844854da58cb2) (w 0x371602e800e9217 0xdfa09fcca7027d 0x15c410283c71c2e 0x1b0c54e829313d6)) (q (w 0x383418380eb1192 0xbe46ae4df189c2 0x38366a688349abb 0x25ac54482b5061d) (w 0x30be33c8c2e9c2f 0x2a8654486511541 0x17bc5a68f6d0c65 0x390606984469c6b))))) (q (q (q (q (w 0x30be5448c2f1699 0x52c6a8865f17b5 0xbcc26a80cd1cd2 0xd0c116904497b7) (w 0x432460b4e4d868e 0x41ec3d187151cb7 0x3844c8830902ce 0x12da735c41b08a6)) (q (w 0x39be60e84b79db6 0x39f626a8e691aa1 0x3a7e2f883770641 0x111a729c0831ca5) (w 0x2846d5805d1576 0x32a4044807700e2 0x13540668f970482 0x10141cd4241900a))) (q (q (w 0x2014120840b1953 0x2f62205c51f02d2 0x102c1cb8423026a 0x10c2205c0cd09aa) (w 0x80470b4bd989c2 0x18026d5cf8b12d6 0x2324300c6bd0412 0xf478d4e178ca2)) (q (w 0x196a754c45108a6 0x1bcc47f4eab8152 0x242e379890a91ff 0x2f6a761c5ef1d7d) (w 0x1a1c4384bdb935a 0x128446582c70d5e 0x3f844124ed58a3a 0x3b544388ca71db7)))) (q (q (q (w 0x21c276ac51d0942 0x3b5676a8eed8db2 0x1abc77ac2c71195 0xfa41204f218d0e) (w 0x90642f81690816 0x2f6c12084d51e41 0x135476d42419daa 0x3bb41208871194e)) (q (w 0x3347258f968483 0x9046f8884c8817 0x19da120c62117b6 0x417c3f88e9921b6) (w 0x329c26a87cb0cef 0x1b643e54e4b8db2 0x3a6642088a120be 0x1ec42998c090ed1))) (q (q (w 0x17346024e4f9c9e 0xd0c1a282771806 0x96c41c82a105fe 0x114c32d80dd04ae) (w 0x14cc727841b0922 0x1474310801d0d2a 0x315213bc51f1d9a 0x173649488a91bfa)) (q (w 0x1f2c33b83ed096d 0x7434a86d9194e 0x147428f88710942 0x173441c46779d9a) (w 0x114c22880dd06ea 0x3a6413b86770836 0x904426851d0942 0x392c438427797b6))))))))) (q (q (q (q (q (q (q (q (w 0x904426827702d2 0x2dac412427797b6 0x90413b88710b9b 0x41ec6688c1684ef) (w 0x1cb439787550f42 0x15ac55846778e52 0x3b405489cd0cb6 0x1144184803d0cee)) (q (w 0x1a044c88ebf08a6 0x213461284b70836 0x147c21886210226 0x2092076cecd0a3a) (w 0x1a5407686778ab2 0x9dc1208bdb003a 0x1fd40668d6081db 0x9de0b4883901f6))) (q (q (w 0x904076872d909a 0x102c3fa40ed97b6 0x102e43583f70483 0x128428f83e901da) (w 0x3ed422947cb8a3a 0xfdc06684b70836 0x9ea5b5c86b07d6 0x232c4124c179fea)) (q (w 0x1fd461f82c705f2 0x2f6c4268169019a 0x1f2c39687cb01da 0x1bcc6c940ed97b6) (w 0x70c0d08b5e8e5b 0x1cb442647cba0d2 0x21c25edc5ad0ba2 0x188461fcdc11be2)))) (q (q (q (w 0x12842058bdb97b6 0x102e28f851d07d2 0x370462982530c89 0x5a46f888711dda) (w 0x1a5431089ad109a 0x415a322c0ed0816 0x52c0a389a32122 0x314e06682f3051e)) (q (w 0x3c07c819f0fc1 0xf541e98071058a 0x22411c87170136 0x9043fa80691f2e) (w 0x314c4268169019a 0x1444205864509aa 0x384c4f943d581da 0x2dac2d6864581f6))) (q (q (w 0x147476684a11072 0x3b400e86950a3e 0x135462940ed87aa 0xf540768277109a) (w 0x1a412787ca81db 0x3a9442643d58b46 0x2a3c1cd47cb904a 0xd0c17f8d4f13e7)) (q (w 0x1b646538c55058e 0x30a45e3885e96d7 0x2f1e31084e10d2a 0x2cac25082c71465) (w 0x17443438dc10db2 0x314e36e8c6a9467 0x136436c88ff2065 0x31ae2d68a3291ff))))) (q (q (q (q (w 0x2dbe34386d916dd 0x8846b0c0dd20c1 0x364e32e858e8443 0x3c726e0c9591099) (w 0x1f5c3ef870d0ea6 0x195429990551d22 0xea4737854f02ea 0x18b443384b7074a)) (q (w 0x2dac43584b70752 0x138426c801d0d2a 0x370407684db09be 0x57a3ebc5210942) (w 0x3e5c04583330442 0x17b411187f50736 0x18b431a80cd151e 0x12dc710839d0752))) (q (q (w 0x12843eb8c6b10d6 0x136400e86950a42 0x1a1c07684db09be 0xe6a110c2591b82) (w 0xd0c17f87d79a9e 0x13047dc86d9194e 0x3b426c86d916d6 0x3932260cdc10d0e)) (q (w 0xfc474a878f20f6 0x137c11084c110d6 0x8866e080ed09b6 0x130607684d916dd) (w 0x1c5c0af8d611545 0x73419980890472 0x1fd41208f9700d2 0x5a426084d5019a)))) (q (q (q (w 0x136428882590442 0x21c433b8dc101da 0x20e2110c0ed09c2 0x3b426c82211e12) (w 0x3b607684e110e2 0x1a546148b8d1625 0xea425b42218d6a 0xaa446542418c5a)) (q (w 0x2132260c77d0622 0x3b44064a8f9a46 0x2c4e0738d389547 0x20325b5ca8f1546) (w 0x9042904b6f82ce 0x3afc7f584508483 0x205c25b841b0922 0x1a5413a8259004a))) (q (q (w 0x3b3428e8431003a 0x3b45b5881f09c2 0xd463798350971b 0x3b45c68559100d) (w 0x30a4125480791aa 0x31ae34a885f171b 0x22ba6a7c571127d 0x353c48f885f171a)) (q (w 0x2e3607384570d2a 0x358634a8c291c19 0x15c470b868b0331 0x2e346b0891f078e) (w 0x39c22b803f08a6 0x18b41d483929ac3 0x22a45c583770a36 0x353c012891f0982)))))) (q (q (q (q (q (w 0x115c229841b04ea 0x39c6eb8df30402 0x20d406c82628983 0x2a2434b4d4f90be) (w 0x35842608d4f1a52 0x114c100803f0ca2 0x3b46f98dd708ae 0x130655180e716d6)) (q (w 0x24ac041818f1599 0x3c14b82ff00be 0x93c82582591e26 0x353c17984d51346) (w 0x1304270885f100a 0x201c55180e702ca 0x21c2260cb6b0a22 0x130455186979e5a))) (q (q (w 0x95c13d44c196d6 0xb1c4fc819d054e 0x68c4aa8ffc900f 0x255610f82a51306) (w 0x87c4aa8c1520f9 0x1954226857292ab 0x1c343d08e5a889b 0x96c18787770ef2)) (q (w 0x15ac07280e10cb6 0x3afc22984510412 0x3b7420d84911322 0x14747668c6b0862) (w 0x2a3c34a801d0a3e 0x3a2b5c4c11546 0x268c82787a181ae 0x21644b0831d05e6)))) (q (q (q (w 0x128426088390ad6 0x3afc3b5456b8a3a 0x2b366d585ef0eee 0x201412782f3069d) (w 0x305642f891516d7 0x15ac1f583f7159a 0x2a3c260851f1d9a 0x94434456b904a)) (q (w 0x20e22b5c56b01da 0x2b9474b4acd8982 0xb1c5f982ff1706 0x2a8c36c8ca718aa) (w 0x106c6048edc9707 0x2e0c4354d4f8caa 0x35862b5851d0942 0x3706228841b1db9))) (q (q (w 0x412c00781a30fc1 0x12243fa896d100e 0xdd419885110cd6 0x388425080ed0896) (w 0x3b346e080dd0d0e 0x147408a8acd07d6 0x1a5400e8aa30a3e 0x201e412856b1ac2)) (q (w 0x219c2d685d10c8d 0x17b41a382231f0e 0x264475f8e6b0612 0x3b7407283e910e2) (w 0xddc28f8ecd022a 0x358628e8695003a 0x79e08d817503cd 0x35864358d611545))))) (q (q (q (q (w 0x3b742488a8910e1 0x353c45b84511ac2 0x147c766801d0d2a 0x15ac40388250a3a) (w 0x1246076802510d2 0x15ae6138e091089 0x3da4009863f20d5 0x18fe08a811b089e)) (q (w 0x201e26d84df096d 0x1a1c4d98c53106d 0x136c26f8240984f 0x18fe3a9863e8483) (w 0x18fc26d8b8b0481 0x15ac61385ed0483 0x130400e869511fe 0x22ba2b5caa309b2))) (q (q (w 0xbcc820463f98d6 0x148440383a90c6a 0x138448a801d0d2a 0x201c1fb8b6a900f) (w 0x15ac42f89150c7e 0x136426086950f0a 0x2e0a2b5c49109c2 0x15ae2b5886b09aa)) (q (w 0x15ae2b5908d0921 0x1a1c26c89b31071 0x12442b582410bda 0x1a5400e84c11546) (w 0x21a44128491211a 0x15e2120c0ed004a 0x1564120449186ea 0x5bc1ad89848483)))) (q (q (q (w 0x1ac42da8c050a9e 0x41fc5a9456b8a66 0x9040b38a8e8f0b 0x430440048079546) (w 0x213447fc2f3131a 0x2a8c120816502ce 0x24545344985959a 0x20161798aa1100a)) (q (w 0x2f9c3bc803b1ba1 0x30bc6d58f8b123e 0x217c38284d50bde 0x201c4c28621100a) (w 0x59c26085110cd6 0x2b34551824102ca 0x23fc6148fc2900b 0x256c80c48078d2a))) (q (q (w 0x40b419884d50fe6 0x201c3108c150d0e 0x4302403c4d909c2 0x201442b87ff05e6) (w 0x13040768025100e 0x2a8c120816502ce 0x3bf2076c559159a 0x205a120c0ed15c6)) (q (w 0xf5465c44c1804a 0x338c5d680ed1d36 0x9044d684c101da 0x9064268959211a) (w 0xf5607685970c7d 0x3b42cb8b8d1bad 0x17b475f463f81ce 0x3b341f484b70c96))))))) (q (q (q (q (q (q (w 0x1384218851f0a3a 0x1a5412886f307aa 0xf560768591003a 0x36d445c84e10c7d) (w 0x3b42cb83d5115e 0x348c1208113004a 0x210c49f882e87ab 0x44c01283d50863)) (q (w 0x88431f43d58482 0x20dc2cb8859178e 0x941ea882310ae 0x88607682410226) (w 0x16445198565126d 0x2eb4120c22101da 0x24da1eac0ed0aca 0x88407685911466))) (q (q (w 0x88c72b864a8c7f 0x351417f84d9068a 0x1b6431f86071c3e 0x1a1c11080ed0b22) (w 0x192e5d680ec8c7f 0x3b474d840b1071 0x201674d80ec8817 0x3a8c06684d51651)) (q (w 0x201429b8e770d0e 0x3b42c8840b09b2 0xf54260863f0c96 0x42d46f88ed887ab) (w 0x20e2205c5970aca 0x14741f484a117b6 0x884205908d0a3e 0x102e0768efd01da)))) (q (q (q (w 0x37fc43844c187aa 0x20e4076859104b2 0xf5407689370c7f 0x37c445448078442) (w 0x399467648179086 0x88440385d1102e 0x201e31084c107aa 0x208441a8b07105d)) (q (w 0x8840768591100e 0x882260c4c107aa 0x130432583d50c7e 0x9042054221904a) (w 0x94218859710d6 0x88607682210226 0x203209fc6d9027d 0x3b42b2893719de))) (q (q (w 0x1a5c1a8884c8483 0x20e4110813f0482 0x9d43e5880c8483 0xd4442b43d58442) (w 0x3b42c8897c8817 0x10c4485885e8863 0x20da205c2750816 0x4fc1ea840b06a2)) (q (w 0x248209fc2410442 0xd4613a8f290db2 0x21c21eac621102d 0xf540768591160e) (w 0x4fc120822106a2 0x354c426413f9072 0x155c54c4241975a 0xd462c8880d0822))))) (q (q (q (q (w 0xb9413488d90cd1 0x21c41eac687014a 0x38742ae835112fa 0x192c538853711d2) (w 0x3b42c888050306 0x4fe110813f1072 0x88642b859510a9 0x3522205c93701d9)) (q (w 0x102c2e8884d0de6 0x188426a8c3e8823 0x10c657180ed126e 0x10c40b382771011) (w 0x333213bc13f15c6 0x9646ff88710db2 0x20e40768591104a 0x9de2ac827715c6))) (q (q (w 0x9dc74d44318c96 0x93c83444c181da 0x35442ee807f00d2 0x3341798b210296) (w 0x9473b884d09aa 0x1304120853711d2 0x9dc07685910862 0x10c66ac87f48483)) (q (w 0x1abc16382651049 0x2c8421888710e0a 0x39dc1a884d5019a 0x19ac74d853711d2) (w 0x5a419b85910a22 0x4fc1208167175a 0xd42132c0ed04ee 0x994012897711d2)))) (q (q (q (w 0x9dc1208167175a 0x4fe0768591027e 0x90620d85671d7d 0x3c72482511099) (w 0x6942c88a6b01fe 0x87c3c240ff9c02 0x3b422580ff004a 0x191207fc13f0822)) (q (w 0x4fc205859109aa 0x231c1cd426581da 0x1b644938ca70f82 0x90443442778ba2) (w 0x147428f8ecd1dba 0x21c45b784e117b2 0x1a54132848904ee 0x1444335801d0896))) (q (q (w 0x102c07f813f01da 0x1644074887081ff 0x4fc07f8fab01da 0x201207fc64b01d3) (w 0xca40f6424181d2 0x1445a9802512be 0x14dc1ee8e770712 0x3fc1208ee31bd6)) (q (w 0x3b42c8813f01d2 0xc1c1a140e98896 0x360c4a7839a81db 0x1a1c36d8b3a81ff) (w 0x3e6c1fd413f898e 0x1e3c3b58f7d0f3a 0x18bc31985bb0b72 0x90632b8f8e83db)))))) (q (q (q (q (q (w 0x2192132c4231521 0x243c406427781d2 0x1bd40da435184ee 0x203413b8351109a) (w 0x3c4c17f8c6c836b 0x20e2205c6f5098e 0x102e20584118162 0x9dc205893d1049)) (q (w 0x3b0435c828c8817 0x6d620581b4851b 0x18b475885b903c1 0x6d60da884c83c3) (w 0x21c2205c44f1d81 0x102c4b54431860e 0x21c443585ef176e 0x6d4487813f0862))) (q (q (w 0x15ca205c27708fa 0x1b0c218c64f089e 0x17bc1838ec10d7e 0x243c09f889b1142) (w 0x6d413b847d0816 0x13062638f9c8817 0x266a205c40b1019 0x11f431fc0fb1c46)) (q (w 0x11f409f884b0c8b 0x20341a8840b04ee 0x2c5c4db8124827f 0x11f441c80fb12be) (w 0x351c0f0464b85fe 0x2bec75f837b09b2 0x17bc5db896b1d3e 0x11f43258645108a)))) (q (q (q (w 0x18fc42041e1898e 0x2d320f0c47d03c2 0xdec7758f57045a 0x2edc74f8afb1d7e) (w 0x191618483030bde 0xd4409f81e11019 0x40c209fc2770816 0x9dc09f8b15121e)) (q (w 0x7867eb8ba8827f 0x368a1a8c0e7060e 0xc8435e837b0ca6 0x102e184830315f6) (w 0x115c2288e631b49 0x3f74775464b8ae2 0x1aec57d832106f6 0x28e234bc3090606))) (q (q (w 0x17ec8148e6301c2 0x1b0c6128a9d134a 0x363a35cca9d1cda 0xae23c2c955065a) (w 0xae613b86f10fb2 0x238420e90292175 0x1c5422a47c188a6 0xdec3e080e10f97)) (q (w 0xd44205864b0aee 0x102e18483030a66 0x102c00084fd03cd 0x102e29983510d2e) (w 0x24d4295840713e5 0x1bc426386b909b2 0x1fa417044fd8816 0x20e41038839043e))))) (q (q (q (q (w 0x131c37888251cfe 0x9dc15c835109fa 0x24dc433813f036a 0x96419d827a8573) (w 0x38470a42e191aa 0xdec76f44fd883a 0x196a325cafb0642 0xc4c20d82b50562)) (q (w 0x1c38787790f26 0x3941bd84568563 0xe6c1ce82b0856b 0x1b14286850509fa) (w 0x3a0a158c89705fe 0x35f43254313883a 0x3e3c44b82b109fb 0x79a158c83f0a66))) (q (q (w 0xc4c1588327864e 0x14cc7c78e9f056a 0x97429142b185c2 0x148c193864a8a47) (w 0xc841bd81970ea2 0xc9e2998f8f15f6 0x293436a84d90561 0x1a1c17083270bda)) (q (w 0x15aa158c2ff112e 0x20ac26a82f901b2 0x225c34382b1064f 0x3c4c19342b181d2) (w 0xc4c3e5432781d2 0x13f627e883e8a47 0x9ec15684950f59 0x97405690290cb6)))) (q (q (q (w 0x136427e841d01c2 0x1a1c29986950a46 0xfec3f740ad912e 0x11547c383610f46) (w 0x2b40ba81e70aa6 0x225c3438e9f0a66 0x35f2056c8911f36 0x415a864b09b2)) (q (w 0x225c34380ad000a 0x362431740ad907e 0x7e411385f313f2 0x1a1c19384d5015a) (w 0x2b60748891112e 0x20fc05687851055 0x225c34382b1064e 0x1302056c0e91122))) (q (q (w 0x2c5405688710572 0x2b609f81b50572 0x24cc16388cb2035 0x3a444684c71142) (w 0xab46a6882c855b 0x2b444688a10db6 0x300c77540ad81d2 0xdec329902903da)) (q (w 0x2edc46b8afb1892 0x139c272886b0bde 0xd44074840b0d72 0xd44322886a855b) (w 0xc9e2ac88308563 0xdec0f68c031529 0x2edc75f8afb1892 0xac419385ef1d3e)))))))) (q (q (q (q (q (q (q (w 0x219c1a880e9055a 0x4fc15c8b15015a 0xdec4f040ad836a 0x18447d3413f81ca) (w 0x3bd449941b5898e 0x1b6c07f41ed898e 0x3fe6e385dd098e 0x1b6c2ee8fef0da1)) (q (w 0x2022156c6871b8e 0x177c0f682ad0652 0x9dc4388dc701fe 0xa442bc40ff815a) (w 0x1a1442641ed93c2 0x1bc40da42ad84ee 0x235c218896a836b 0xc1c6d3886b0bde))) (q (q (w 0xac431f88388563 0x6d415680ff08fa 0x2d3207fc0ad04ee 0x1d2c116876b0b82) (w 0x20320cbc1971dd6 0x6d443240ff81fe 0x386448042ad975a 0x7441289470306)) (q (w 0x131c07482ad01fe 0x255a07fc0ad04ee 0x3fc40642ad8dea 0xac66db8d0081ff) (w 0x21c215cc2e11e25 0x6d443542e1951e 0x15bc226828c864f 0xc9c2f781ed123e)))) (q (q (q (w 0x39c12c8f13052e 0x21320f6c27705c2 0x7b613b81ed0822 0x7b442682ad1049) (w 0x2b407f8277098e 0x2b413b81b5175a 0xa3612d8e7083db 0x9dc0f682b91fd1)) (q (w 0xce471a42b981fe 0xa34389827b0f9e 0xb3c2e38b4c85c3 0x193c46b82e1045a) (w 0xa340cb85750cae 0x3ecc75e42e18bde 0xddc17081c7044e 0x65a0e3c5ef1d7e))) (q (q (w 0x34d446b84e70612 0x71c2bc85730c9e 0x17bc09f8ebf051a 0x1a5415c8da910d6) (w 0x2b413b81b50a76 0x21c209fc0ff03da 0x9dc26388251f9a 0x71e3f38824832f)) (q (w 0x71c15cc0d91049 0x2b409f819706a2 0x6d45d680ff03da 0x2b643480ad04ee) (w 0x3fe73e865f17b9 0x23ca09fc3071125 0x182a074c0ad01d2 0x1bc42638e7f0b4e))))) (q (q (q (q (w 0x3a413b80ad0896 0xbe426380fe832f 0x3fe0cb80e904ee 0x3fa0cbc1a51e6d) (w 0x42b207fc0e901b2 0x108c0078b89034e 0x14dc5ad8cf9084a 0x11f406985a311d2)) (q (w 0x203409f81c681a7 0xab413a884d01a6 0x15741ea8871098e 0x39dc13b81b50306) (w 0x14dc0748a710b46 0x3a406c80ad01fe 0x34e3898760815b 0xbfc14f40e9846a))) (q (q (w 0x1a0c18586c081ff 0x71e1ee861c836b 0x12f423682190b0a 0x7b636886d30cbe) (w 0x9de2d490430ce1 0x196a156c45b1325 0x11bc23242e18f2e 0x136436143278842)) (q (w 0xce61528f3305fe 0x10ca1a8c60916c5 0x16d466d43618d22 0xf561d385ca86f7) (w 0x102e66483c11225 0x18242308afd0711 0x10762c4858b0546 0x252212c19315f5)))) (q (q (q (w 0x56c0ab83e30082 0x2b44304041823e 0x196412e8fae8863 0x14e02982a6889b) (w 0xe6a22ac6630b1d 0x17d4361445b87a6 0x992260c4e3092b 0xe042c342658986)) (q (w 0x3f409244fd8c26 0x247474384508a47 0xb4c1658ec48aa7 0x15ae64783928ab3) (w 0x8943af8df309be 0xd0c1a282d30596 0xcc603458f9a5a 0x170666c81150236))) (q (q (w 0x1acc35886870e09 0x62c59c8abe8b8f 0x17ce25283928bbf 0x10cc019801516f5) (w 0x182e08a811b086e 0x46401a80370aed 0x89c5f646119cc6 0x36458f461d844a)) (q (w 0x20f400e883a8c7f 0x192e00c88508c8b 0x173e3af87d50b9d 0x157a348c3f1171d) (w 0x87477046978b42 0x1ae60e681a90efe 0x1bd67248247040d 0x27723bcc4751ae9)))))) (q (q (q (q (q (w 0xdec2b147858046 0x9fc13d816f0ca6 0x2b443a437b85a2 0xb4413c47ad803a) (w 0xd36510834c84f3 0xd023e0c507174d 0x1b5c6b147cb85a2 0x1f9e2e88cec8fb3)) (q (w 0x2caa3f4c90709d1 0x39a23f7c6870db2 0x135c62a86b10bba 0xf7c1f28e2a900b) (w 0x1064219480782be 0x1dd63ba82d8902f 0x8c2410c3d30715 0x15ca411c7550ec6))) (q (q (w 0x326a415c5751976 0x21cc736482d894a 0x1324224483182ea 0x21ce1d78528906b) (w 0xa8a25dc4bb0a51 0x58c1a34893821e 0x132431f489b845e 0xc1c5158d9c8c7f)) (q (w 0xd408b48b98cf6 0x23660878b42918f 0x238623b80fd131d 0x187a479c50b08d9) (w 0x8662c585870432 0x1e4c47fc7891055 0x241e3718b809203 0x41c2485c0750285)))) (q (q (q (w 0x243e56e82d502e6 0x20d2489c47b19e1 0x13bc6b4483588fa 0x1a3c2ed8586922b) (w 0x181c2d3865d0d1a 0x24722edc6e51a8a 0x32ca490cf990bea 0x427a493c5331f1e)) (q (w 0x12ac45a49338dc2 0x14824a3c01d127b 0xe041a8494f895a 0xb6016844486a3) (w 0xf6605183d90135 0x1502222c5d30ab5 0x2c424aaca2f20a2 0x16dc69549578ca6))) (q (q (w 0x256e724907e92b3 0xe6a4afca052001 0x25de26984c307b2 0xd1a4c2c38115dd) (w 0x162a4c6c1df03b2 0xc04069498f8a6e 0xbf40a540d3846a 0x2f5c14a42fd828a)) (q (w 0x1a5e29b86969327 0x20d24cdc023208d 0xbb46d64835819a 0x26de27c8f00934b) (w 0x4a409280c11bb9 0x110c0118aba93bb 0x132441a8d0b0256 0x27863728c10906b))))) (q (q (q (q (w 0x27ce2558c570a41 0x187c0f58f151351 0xf8436282190e06 0xd64163869e9353) (w 0x19ec2db8cf30446 0x28162fa906486b3 0x1dac63f86811511 0x2402515c7870f12)) (q (w 0x1d62480cbc91812 0x2c0477048ff91fe 0x372235cc4610d72 0x2f8c6514a2f821e) (w 0x28e637d8c7a9467 0x34aa0c6c2430319 0x16ee2dd8b4d03aa 0x1e12526c0fd08d9))) (q (q (w 0x6142ae855f076a 0x2a3e2858c588f0b 0x2a46185830d05ad 0x20aa108c1cd0421) (w 0x138445f4a2b9456 0x19a424e8692952b 0x4cc0a142c38586 0x2ee13880ba893b)) (q (w 0x1a4e66b8daf0715 0x351254cc10f08d9 0xc1c5484aa38dce 0x2b366d0839a9523) (w 0x11922c7c1670b1d 0x3312571c4710842 0x2ab45724aef9802 0xa6c2364aad8dba)))) (q (q (q (w 0x23747e5429b8cce 0xfe01f8eea91bb 0x2fc2480cba11201 0xd4257ec60d0a0e) (w 0x180436043518b3e 0x2c1e0b383468c03 0x6360e1818d0381 0x3b258fc38708d1)) (q (w 0x4241514b2182ce 0x35c4714b2b84de 0x35bc8428d5e91c7 0x2a5e1b48a969677) (w 0x15525a1c10d163d 0xb4c187455583b6 0x24741049017129a 0x1e3c3bd867b0d82))) (q (q (w 0x3a247bf8158969b 0x2d4e08680831256 0x57a5adc4c32149 0x25840d2838b07be) (w 0x27a4b0cb65063a 0x2bd452e4b638106 0x327211ec23d0492 0xdbc61642498d1a)) (q (w 0x2d9636c8ca694bb 0x1b446fb821d13a9 0x2cec6424b6b8d0e 0x2e0e21084711a66) (w 0x36025c6c6d916d5 0x117436a4b8f821a 0x2ea610e861e974f 0x9e01383b706e1))))))) (q (q (q (q (q (w 0xede41280cb1019 0x102a5e3c0fd0251 0x79410743bf877e 0x83e0dd81e5856e) (w 0x102e1ed8cfd08d1 0x2f5e08d80131275 0x115c228865520d5 0x1c4c3e785c897b3)) (q (w 0x12e41c784b28b93 0x2c1410e82a68967 0xadc14144b98352 0x2dc45d47cf84ce) (w 0x22ea059c0b30f9e 0xaec15f8bef015e 0x99c29b80b30cd2 0xa1c063802a8167))) (q (q (w 0x7440c4855d03e6 0x2cc13385370352 0x99c05782a2816f 0x7cc14340af816e) (w 0x12e205bc1890aba 0x2bc05b81d1020a 0x2be13385370166 0x2ce0c5802b1689)) (q (w 0x3fb42c581ad001d 0x2bc13385370166 0x62401580b68167 0xe6a3e7c2670a6e) (w 0x19a42118b89088a 0xe2402882a7057e 0x34540e882670b0a 0x1824059853718c2)))) (q (q (q (w 0x108e55f800e857f 0x108a15fc2bf1bd5 0x6b4211c00f0316 0x2cc05785370b12) (w 0x2dc21c855e888b 0x1b2c19486690312 0x14425c82a71602 0x14dc21181ad0b16)) (q (w 0x111405980af04ce 0x108a059c445057e 0x3fea05bc537015e 0x1a9c2f442bf870e) (w 0x74433481a91f02 0xa1c1cd850f084e 0x157c2ae802b06da 0x99c3e7800f0316))) (q (q (w 0x14dc15f80b7015e 0x2be0598deb0702 0x404a059c427141d 0x168c05740b78312) (w 0x19a436582a6815f 0x6a65c4855a8317 0x41b40bf87eb03a1 0x2e241b6c5a320ee)) (q (w 0x15740bf80a48847 0xdb40c583b504da 0x10b477185a30a6e 0x6b41c380510846) (w 0x12344e5418b8736 0x1afc0ff86250796 0x336c1d483410d82 0x6b616889bb0cf6))))) (q (w 0x25321b6c26d12e1 0xd0c35181fd0746 0x108e5fc8bfd068e 0x2722216c2a91bdd) (w 0x26ec34f875b0752 0x19ec350848d0cf6 0x10e649288bf0796 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(12,66527433515093),(14,16979255381),(18,1139537711398584407),(19,14228693133),(21,8560320698774942154901),(22,8597155632980245651604),(31,2619698896935045136423),(32,65591236260552650184065161),(36,572007736318550042),(37,113260906021007),(39,104465887043719),(41,7342659925882862485639),(64,1216014784571498502),(71,1040455773099253903),(73,1148538315932745878),(82,9408884439714182414508),(86,139102516093015),(87,127008962437301),(88,139103321989303),(89,1139534965237276850),(91,9335083949869669720237),(92,100067639189659),(93,7748474768760792842387),(104,117108257251477),(105,277318216169031397509523931152),(116,4132331908230449299472),(118,571992890830938144),(127,100617260679231),(151,10773348934746800275460),(156,1126021967399051411),(159,70126220505415531740192793),(166,8301732974134400450693),(167,57180443811905),(168,106115154444349),(195,12148121733),(197,5172586446448372684998147017162887),(198,70126110122239798958686340),(203,127006345191605),(205,125906699346101),(212,71335183677961896652873934),(213,1040455772629491847),(214,4686036000755103023157),(218,69825297080375),(227,1080995317645107374),(229,220455974060076),(240,38387195193890916597440534),(242,12819341489),(243,31435797993665150559920133),(245,1121523314164293729),(246,633902377990552206066352316566),(247,119860458823823),(248,999920073891299476),(257,30239925592079),(259,12819292332),(263,860291443818004616),(264,8560316169884131516582),(265,8560329686730797146248),(267,468430989786751023),(268,76775645027646455489872070),(269,84023517582450822507331602),(271,117110270763141),(272,8486529200182671515712),(277,2271852729299684337512623165022254),(286,990898032773046412),(287,9445872508950931841214),(288,468430990323638319),(292,77380661375804228358594766),(293,1153060609002741953),(294,8892267487367984693388),(298,9445818439365111021713),(304,47834460512281),(305,12953493652),(306,17114554581),(315,1148554809680781462),(316,562985691106394148),(326,4362559541),(327,10268868743),(333,8191322751510859112615),(342,977399330800853158),(344,5192923329041194570894815897723056),(345,125906900672693),(346,463922444504342535),(348,14295408692),(351,8560329705974398378119),(352,968391031027835033),(353,9372081020809457844379),(354,122060555886739),(363,2361457992901419450412),(365,4575067281746565644332),(367,17181958337),(368,990388907281769675807300927506),(371,140200014823577),(375,17114603713),(376,9445881522748665634999),(382,76170444067904166254772364),(393,51682885181459),(395,12953575596),(400,495453140528439366),(401,423386199433338905),(403,1013431976379195590),(404,140200551833772),(410,76774980764688875527520398),(412,65289927183391671882604654),(420,1148557008704381141),(422,106115020210324),(424,1085494519158989007),(427,1315106070464995332),(428,77378373470574598805053541),(431,140204713124071),(432,50583239622709),(434,1747442840008957956),(438,860288146155643045),(445,8560320682276428455989),(457,224306412503116),(464,4612235519711716900941),(473,972894631594926228),(475,9999646744),(479,468430991934496847),(484,38387453479846891496267846),(488,17181450385),(490,13429734148748914237484),(492,932341889620869256),(493,972895731106570390),(516,123709689569425),(517,8486475169637499846793),(519,131956429430928),(520,139103321989174),(526,596757225156504635872403407014),(527,14351972260597132320786),(529,309512818435974972918651650080),(530,4058752127208975163439),(533,1044941228570157192),(534,4021678473083544305710),(536,139096341798996),(540,38388006963242141405921340),(550,3689731653699142836230),(554,1071983719068778662),(556,1013422079700615318),(557,119860794851527),(576,136905372737689),(584,896276805966422054),(585,14757823148216879308818),(586,572019281391902782),(589,76775054650753708889129102),(590,103366643581068),(601,1567320846489067604),(603,4575211414528975290444),(605,9445746397715938083029),(606,1130507972356915350),(608,572019281593229374),(610,1153060609002840252),(629,12148129940),(630,12913288357382778961998),(634,9445818456959042117839),(638,9408884439714182652111),(641,120411020517526),(647,1017933926738911410),(657,118761685459092),(659,123709488275664),(662,1153045214564909137),(666,222108194734179),(672,17181450428),(681,574473999819390250738065793106),(682,3984965149812410785837),(683,84122438541444),(684,314474552415622775944287592494),(688,572024230469156911),(691,4095650118955552137298),(693,123315045723609250320875537),(702,1148554810352263394),(711,309514329482496960372060397585),(733,4686017992406457950253),(736,3726656680789526446105),(739,626472622134718654160500687036),(740,37480832969673354212917292),(742,140198000640052),(743,37480722248663321169739820),(749,1148550411634614494),(751,8560320691626036068485),(752,8560320698774472466596),(761,15053106167432971141196),(768,110621398517234025747955790),(769,13503584177088541343783),(770,38085258954455229361668140),(773,3394583758416938008601),(776,299612925378856203508879925255),(782,27203819665191654117482543),(789,4575283472122811891761),(798,14905541230836763238432),(799,123709488275637),(802,1139528367697477686),(805,7896071221203576725568),(822,141294224203861),(827,16980287540),(831,15100510272),(834,16980385985),(837,3006759),(840,4169459613798752854093),(841,77077507502626044578029774),(843,1121523316177797284),(844,1837537925454864445),(850,81073589989720068),(860,5152326320672602181024429347627174),(890,8892375583657196568709),(900,213856219611140),(901,122058542596243),(902,216055242866692),(903,218254266122244),(904,50583239565348),(905,213858904293420),(906,222652312633348),(907,72543814246061062355009672),(908,224851335888900),(909,14905541237437054328885),(910,79172421296209),(911,3252489),(912,3318025),(913,3350793),(914,3219725),(915,3318031),(917,3252503),(918,9335137998565172445377),(919,3318039),(920,3350807),(921,16980582464),(922,3318043),(923,106115154198660),(925,3318049),(926,17114603584),(928,3219749),(929,3252517),(930,1319609671501783044),(931,38388006877664403509403701),(932,3186983),(934,3252519),(935,3285287),(937,3350823),(938,216057927548972),(939,14905541237436853002284),(940,217707194990636),(942,222105241501740),(943,224854020571180),(946,3285297),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,4575080794195117850668),(954,15089995133836673368108),(956,136905372737751),(958,3350847),(959,1040435979809554582),(960,1139540463332327612),(961,3252549),(962,9298240004618901536901),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,15052948535398095282194),(976,117107988775046),(977,3318097),(979,218259904036963),(980,224307217989731),(981,216060880781411),(982,1139533859148005463),(983,15053110685878018850874),(986,102266461061265),(987,3318109),(989,4169432590551519699012),(991,3318111),(992,140202699579596),(994,3252585),(995,2213848004917117108228),(996,1044962122311188663),(997,562985691710398512),(998,77380587633869427754893521),(1001,2990417),(1003,9445881516150052454590),(1004,77078356174462170967818414),(1005,125906229297299),(1006,562985691710447648),(1008,891803995751981191),(1009,9445881516151260635312),(1010,508960088569397265),(1011,1139543212379906212),(1012,3542202753600629358668),(1015,1148557009375502524),(1019,69822218338743175975985174),(1026,9408979025750308389012),(1027,9408839394920540651670),(1035,6174711827),(1036,10773348928149529133060),(1040,126457864577158),(1041,2361444477154332344336),(1043,69823804758733514997424190),(1044,76775645027646455489609894),(1045,98531513050719486512644174),(1046,68726725288027),(1048,486445941139087365),(1050,1013428677709602964),(1081,9445746397715736699085),(1097,118209782366374),(1101,508942496047505425),(1115,463924093772251215),(1116,4686036006802416959543),(1118,12617949317),(1119,69827377741886),(1120,51682885672982),(1121,95118830026900),(1122,563009333223923780),(1123,21442154643463),(1124,69825297276990),(1125,4026982453),(1126,9408879927867479834831),(1127,17181450423),(1128,106115624190107),(1129,1071984270166614182),(1130,47832447057945),(1131,572024230469492798),(1132,999917327058567313),(1133,8855464076159304409142),(1134,4685968426419525967894),(1135,14462535618802949210158),(1136,123709488152729),(1137,14295408774),(1138,1126024165952250003),(1139,34088551882774),(1140,1044962122512638085),(1141,9371810785588281720979),(1142,6174728277),(1143,140202162692249),(1144,9445818464106941358256),(1145,1148536116573946006),(1146,10268893316),(1147,84122774151309),(1148,1148557009912430812),(1149,119305065365528),(1150,119305065463832),(1151,2231322579063310909998977780138028),(1152,21103786617748996635670169237431427104),(1153,1157562001888608320),(1154,9445872513898734067886),(1155,1148554808607285441),(1156,1148557009912299708),(1157,846771848037433489),(1158,17114325164),(1159,563012082606710829),(1160,119307280056406),(1161,140204444491989),(1162,8302021240249378291847),(1163,140200014823574),(1164,140200014921878),(1165,9445818456959444811983),(1166,69827377872990),(1167,572017632124526614),(1168,4686036006805034360880),(1169,5839167556),(1170,69827377872958),(1171,3837386693622905561120),(1172,1085494517078352022),(1173,11611021447),(1174,572024229194113079),(1175,572025878461554743),(1176,127008022601863),(1177,1148554809278431448),(1178,9335137992517187502287),(1179,126459139006569),(1180,12953534641),(1181,3691421732),(1182,9372080965826292457557),(1183,459414994439020569),(1184,116561924366471),(1185,990895282383364229),(1186,117108257234996),(1187,9371513496330056687701),(1188,9445872508951536042172),(1189,1153060608666992819),(1190,3320765255823988736044),(1191,563003285104599072),(1192,12617949331),(1193,117110606307475),(1194,2097345),(1195,563012082606768179),(1196,563012082741321764),(1197,1044935730676416663),(1198,990910129817165977),(1199,869295345074798742),(1200,999908531636723862),(1201,104465886789779),(1202,1153060609606721710),(1203,1153060609606779061),(1204,9445872497403912134830),(1205,572019281996005438),(1206,139102718173331),(1207,14832804046),(1209,1153060609002676412),(1210,136903761535062),(1211,8154420244067006906504),(1212,945853788350218387),(1213,945856537129287827),(1214,70126220505421030774726681),(1215,1071984270166769847),(1216,100615448576132),(1217,104465886994582),(1218,8523409190731657134287),(1219,140204713124072),(1220,9297843613625530097688),(1221,118210453495986),(1222,59927746158624),(1223,1044962122512515238),(1224,69825498669118),(1225,38083524775852071021019158),(1226,9335052421375286984858),(1227,16980353230),(1228,5704810547),(1229,70126183927231591683768453),(1230,122060488753294),(1231,8043753310768959438996),(1232,140203907358903),(1233,120960574783635),(1234,8855504620655411175605),(1235,118207768879236),(1236,2865988804014131118574358824035466391192256609),(1237,972878135094820996),(1238,16980517057),(1239,127007486173270),(1240,14967038078),(1241,1148555359906676919),(1242,117107988676660),(1243,68010047315149913253265540),(1244,117108257235078),(1245,69827377725500),(1246,571992890495352870),(1247,136904768168020),(1248,84122639843460),(1249,10268876934),(1250,118757524570245),(1251,623994323909329235073576566948),(1253,33854018585810625662386222),(1254,35737685041184),(1255,572008834085085206),(1256,14295687315),(1257,69823731201487537983512728),(1258,1153061709319880926),(1259,1499188),(1260,623994323909329235074583462020),(1261,130307698565256),(1262,118761551241366),(1263,139100905971886),(1264,77077913376038260135559344),(1265,32989040255012),(1266,3689754181594427990020),(1267,70126147164364328347664516),(1268,100617461989524),(1269,572010484829143110),(1270,16980336855),(1271,571992890495336480),(1272,9335097462319832735908),(1273,563003285440143392),(1274,1130504121851306078),(1275,34088551882790),(1276,16980091054),(1277,100617461874836),(1278,12147925126),(1279,1126024165750956215),(1280,16980025478),(1281,4612194982366663966756),(1282,2576175538829833489089161882615852),(1283,127006345191602),(1284,9187519004480456024215),(1285,69827377856604),(1286,571992890495377446),(1288,2361467000100808409132),(1289,1153061709118554327),(1290,436900847075991577),(1291,508960090381361169),(1292,8855464076159572877366),(1293,136904298913985),(1294,9445818464106941382829),(1295,99517749108884),(1296,106115557138606),(1297,77078319244940828349309135),(1298,140204578291884),(1299,4685909891719534927897),(1300,563017031214440493),(1301,21103786617748996635670169237431369804),(1302,120960977436820),(1303,127008022913202),(1304,508960090515308561),(1305,1040453574210543748),(1306,130300517498972),(1307,70126147164337935236415580),(1308,136904567431361),(1309,140202632241302),(1310,131956697178221),(1311,68725651284021),(1312,201764276387884),(1313,10133700633),(1314,563017029805252677),(1315,68725986992210),(1316,391858252256043033),(1317,15503515702),(1318,999917328870719641),(1319,855784546192687254),(1320,125352446664809),(1321,103366375415972),(1322,1153060604975915181),(1323,127006076666023),(1324,999903582559240334),(1325,58337607344201802940522545),(1326,8449599695888791535749),(1327,12685058222),(1328,108310284738645),(1329,125350030385157),(1330,563017031214735452),(1331,103912238317660),(1332,106115624304785),(1333,1085494518152093846),(1334,1153060607593291964),(1335,463924093772226582),(1336,127008962543797),(1337,4685968442362645880865),(1338,68723839262773),(1339,100063947268149),(1340,105565331103797),(1341,68726725247061),(1342,140203706269883),(1343,68726725247027),(1344,68726725288021),(1345,1080989263283888213),(1346,37783101313563761207640132),(1347,114360954527880),(1348,572024230469492830),(1349,68725651431484),(1350,563000536661000252),(1351,140203907539137),(1352,4685756755037546512428),(1353,16980582641),(1354,572025878663061566),(1355,1031446924644491461),(1356,999917328870719671),(1357,13221142610),(1358,69825297104947),(1359,106115490046128),(1360,55313042229327946379411543),(1361,9408965510005369061569),(1362,572025879736918108),(1363,508960090381033489),(1364,563003286044188704),(1365,9187519003380944634008),(1366,1148557008570015937),(1367,13826097307),(1368,314473646348514927369418973228),(1369,30240126844950),(1370,140754200305877),(1371,136904768659609),(1372,1139532216055480524),(1373,117112149426308),(1374,139103053717710),(1376,47833453846550),(1377,972895731106103391),(1378,136904768676053),(1379,136904768675993),(1380,16712081633),(1381,14496768148),(1382,9445881503505064755390),(1383,136905372786913),(1384,936845491127328910),(1385,68725651243061),(1386,990895283725566097),(1387,33854018585804027250196524),(1388,1013431976379195575),(1389,633902377916805766566206816407),(1390,563017031214342189),(1391,4649007398023202455628),(1392,84122438541446),(1393,1121518367436087494),(1394,1153061709319626942),(1395,77077544414117043620905126),(1396,70126220505421030774784055),(1397,572019281996062758),(1398,1157531219388670118),(1399,3837386691972967055367),(1400,1013430327178879174),(1401,118209782145156),(1402,12953559214),(1403,1153061709118447806),(1404,1031448570488528965),(1405,495453140528439334),(1406,1148557009375387855),(1407,6678387956154433765413),(1408,1144046262788087982),(1409,38387490413869084560539692),(1411,436884902009765913),(1412,972877037260972165),(1413,1148557009375174839),(1414,4685981958661636407358),(1415,1153045214162247888),(1416,563017031214735420),(1417,436896996973273113),(1418,1080990369707925609),(1419,118757524684933),(1420,136904701681880),(1421,1139547611097522392),(1422,139100368961689),(1423,8523368657784918950023),(1424,4685909879624235933721),(1425,132506252222647),(1426,127005875388591),(1427,1148544911525994674),(1428,1139531663682142356),(1429,118209782268051),(1430,1044962122310688903),(1431,1076464776828543126),(1432,1153060608063275196),(1433,1153061708313157822),(1434,1085493417432490132),(1435,124807187701924),(1436,124806717800596),(1437,9187478466036428349572),(1438,140750440882237),(1439,572024227247915055),(1440,1153061708514443436),(1441,1040450275608510599),(1443,99517480599705),(1444,9408852906269715611798),(1445,55313890842610679671480414),(1446,314474552378742799696000426038),(1447,1148555356684542047),(1448,122058073038998),(1449,8191322751508308623495),(1450,544992186539229222),(1451,1148550411634352305),(1452,16175079617),(1453,120410818642060),(1454,140754602934465),(1455,139101174472878),(1456,100616522317956),(1457,936845489248239751),(1458,1148557009375371469),(1459,9445881516150320775340),(1460,37783101318059662709923844),(1461,1153061709319749852),(1462,633901773527669425848832401617),(1463,83569393803297),(1464,140202833797313),(1465,9261305965378909757502),(1466,860283745827127432),(1467,815249400767217812),(1468,54709354136824269641654364),(1469,3136320334185749331972),(1470,968389381894357087),(1471,46733808074805),(1472,140754200223957),(1473,1121518367771648213),(1474,1787959290313760772),(1475,106114683756605),(1476,1031444175731146949),(1477,1837530776884428881),(1478,1148557009375445212),(1479,999917328870793351),(1480,1130522268155822230),(1481,140199880671404),(1482,14429888659),(1483,3173083187703512612868),(1484,37480722248671019093557292),(1485,59929558425677),(1486,4169432591651031146543),(1487,34088551653395),(1488,572010485097603104),(1489,50583239434245),(1490,1080994217999442092),(1491,77078245444445487419154622),(1492,1144046262788145343),(1493,122106193763030708173381685),(1494,131956831363177),(1495,999917327528108167),(1496,140204712845505),(1497,990910679573217461),(1498,9445881522749269713084),(1499,572019281996062790),(1500,34155991781788153232621605),(1501,69822679752751),(1502,1148557008100139198),(1503,1067415241476603984),(1504,1148550409084174512),(1505,37783101318059662709833774),(1506,792728651904958600),(1507,118761685459080),(1508,508960089911697440),(1509,10268893333),(1510,4685981960860727042128),(1511,563003285440167968),(1512,572025879736918076),(1513,37783101295547713162223652),(1514,4648867771589467684908),(1515,247727118711201797),(1516,88859885128365020432351286),(1518,8412706206641659805877),(1519,68725651243067),(1520,1148555359906676929),(1522,69827176046639),(1523,69825296998447),(1524,37480832969669508069965873),(1525,68726255427661),(1529,436884902144081945),(1530,1148557009375445182),(1531,999899734268543126),(1532,563000535318634528),(1533,563007134804648013),(1534,68725651284027),(1535,1004420927289540672),(1536,468430992672219143),(1540,3837386691975785865248),(1541,104465886920836),(1542,1153061709319692471),(1543,1135029716073300092),(1544,77380661380308928101482672),(1545,486445941273698372),(1547,27203708975711215707078700),(1548,14905541203348301398060),(1549,999899734134145166),(1550,468429892825489444),(1551,787368252881775604444546121774),(1552,77380587498732848476881044),(1553,200664764760108),(1554,69825297129531),(1557,468430992873545735),(1558,990910129817288852),(1560,572024229395554336),(1561,572025876515348512),(1562,4501496501875354517541),(1563,108312969494662),(1564,50583239319571),(1565,5172638446277990141194655717916862),(1566,990910129817288885),(1568,968378385771675814),(1569,972895727079120967),(1570,999917878961922198),(1571,572024229395554366),(1572,69826370846779),(1573,1148557009375469775),(1574,1085494519158980791),(1575,1148557009375387829),(1576,1085494518219399313),(1579,68725181653069),(1581,33853944789827131569438764),(1582,76473450268042321884119185),(1583,571992890025566240),(1584,8892375605650314944687),(1585,4648863265240792809516),(1586,999917329072046230),(1587,314465183056012789434441646124),(1588,1139540462862188716),(1591,1121523315171057814),(1592,1837515932202229766),(1593,549710667369743584149977751590),(1594,8412688192243149996164),(1595,53332488609824),(1596,77380661420846272550281435),(1597,17181909221),(1598,1824027674583752780),(1599,1783495277937418316),(1600,1022439175633813654),(1601,1004420928631717972),(1602,1121517267924459668),(1603,140202162446514),(1604,77078356174462170833584300),(1605,121502545199136),(1606,103366241173677),(1607,563003284902903825),(1608,138000857333908),(1609,70126220933327874010955926),(1610,9297978721614351212598),(1611,106115020128404),(1612,3984965149814424215629),(1614,77380661420845722727334094),(1615,77380661434356521609445582),(1616,1148557009912176828),(1617,8523395679932774531204),(1618,990904630581035153),(1620,1085487370991141009),(1621,959364587232329875),(1622,117110136520878),(1623,792713258406576263),(1624,1144046262788169902),(1626,549493036985049138),(1627,16174760113),(1630,33853944789819434383802372),(1631,1035946675980648595),(1632,139104932913216),(1633,463906499438460975),(1635,2089231806845254059076751080964100),(1636,468430992672694351),(1637,80274080768134),(1639,9799082121),(1640,292766964148076561),(1641,104465887019183),(1642,130300517253180),(1645,563017030878896181),(1646,131407076188294),(1647,1013431426489106636),(1648,140754200223897),(1650,9224371956932157210771),(1651,4686035998007666155573),(1652,788209658913456264),(1653,572025879736934494),(1656,140204444491992),(1658,77380661434362018496241847),(1659,9445881522748665733303),(1661,9445872513900143747292),(1663,140204444491929),(1665,972877035583185029),(1666,139104932790465),(1667,626473226597592430477972045996),(1668,118757524643975),(1670,3689691126247949647876),(1671,9335178527112722612397),(1672,67102983902949884310978694),(1673,100617327526020),(1674,8892375604550803300525),(1675,9187550532977523703905),(1676,1067456477390913684),(1677,136905372770430),(1678,84122707042437),(1679,972895731307823254),(1680,125906229543045),(1681,140204712829121),(1682,1121527164602982497),(1683,1139547609352544449),(1684,572019281391935567),(1685,508966138433806372),(1686,563003285842878496),(1687,6376087637),(1688,1126026915805282482),(1689,990910679573217413),(1691,139104932864213),(1692,53330676228118),(1693,8117526774614507036806),(1694,1153061708514443439),(1695,1076482369484349590),(1696,1153061707238989974),(1697,4685981958111276572727),(1698,9445881521099398504670),(1701,17114734785),(1704,1139548160517644476),(1706,3689610048812018343940),(1707,140203236122769),(1709,5111761501465224958596606862622853),(1710,139100905013300),(1714,4612122903329531928601),(1715,1121523865665151129),(1716,999917878962176135),(1717,8191327264457945718919),(1718,999917878962151559),(1720,628946084066479763374172848263),(1721,1040453574143393927),(1722,136905372737752),(1723,1121528813937500375),(1724,9335137996365948010660),(1725,4686035998007800373303),(1727,508960090515251217),(1730,106115489988780),(1731,1153060607593439420),(1733,1130525566757953671),(1734,549493036112338997),(1736,572025879736934462),(1737,1130534363857469606),(1738,990910679572709523),(1739,77380144857966262831538351),(1740,4169459613796068098093),(1741,105015642824869),(1742,571992890830938160),(1743,1148557008704381135),(1747,571992890495377430),(1748,4685864843627626668057),(1750,1135039063399170237),(1751,999919528296767623),(1752,16711999704),(1753,1085480221950484616),(1756,69521425955105635693084806),(1757,51683154124822),(1758,1067415241073754160),(1759,69825095983126),(1761,140204713124056),(1762,689131017068421252),(1764,127005875388566),(1765,139104932995303),(1766,1139548160517439581),(1767,1837521980522930254),(1769,31133160660864922755940356),(1770,70126147164367078200475797),(1771,423386197419933718),(1772,140204712886465),(1773,1144046262788145329),(1774,10268852361),(1775,132506654728328),(1776,47834460635158),(1777,1837528577726980174),(1778,38386715538020300621275180),(1779,1153058409375604949),(1780,88859885128367218314625030),(1781,127008962560183),(1782,563003285440069692),(1786,118761551470739),(1787,9445872513898734149806),(1788,84122707067026),(1789,972861642084778119),(1793,9224241336049080877233),(1794,563000534513369133),(1795,131957436235919),(1797,936828446482432135),(1799,1139534415213011077),(1800,118209782366343),(1801,12282355862),(1803,110621398472192531379150926),(1804,116010624778388),(1805,792729751416569992),(1808,76473781971626089083576337),(1810,1044934631164846246),(1811,125358017388679),(1812,17114800369),(1814,140204444491991),(1815,140204444549345),(1816,572025879535558743),(1817,960679253549839124742575448108),(1819,17181909223),(1820,19647295310230786880356356),(1821,1085494515601817736),(1822,8560329705974331269254),(1823,972861642084860038),(1824,8117526774614708363417),(1825,131957302001805),(1826,279803768650400330518922051588),(1827,1130524467044843668),(1828,127555161342085),(1830,14905478154053365456928),(1832,4685909894469454929945),(1833,999903583162998919),(1834,14905478154053499658272),(1836,140204444623079),(1838,116561924366501),(1839,9335137996365679403184),(1840,139104395829441),(1841,544992186538844167),(1843,968379483134885942),(1846,55528894382085),(1849,17181909233),(1850,633900261816965561004399952024),(1851,1139538264443338925),(1852,33539064520742),(1853,47832447000584),(1856,139103322218702),(1858,38387564236874176417710124),(1861,140204511600833),(1862,47832447107091),(1863,563017029469773901),(1865,1013427024415490181),(1866,508942495712141344),(1869,131956697145449),(1870,4686022496006085025847),(1872,1080989263283847228),(1873,1148555359436914863),(1875,131947905556497),(1876,30831076793430702073430092),(1877,549493036112076819),(1878,9408852905719624155286),(1879,1153054010859307213),(1880,508963937866604583),(1881,127008694263961),(1882,84122572832900),(1883,563017029805154349),(1884,292766964148019217),(1885,8191327264454321799303),(1886,4685981960860726730799),(1889,572019281995980887),(1890,38386900045993434027507756),(1891,4027015221),(1892,140204712927415),(1893,1022438075987951764),(1894,53332622811168),(1895,139104932995288),(1896,9482774999350541475990),(1897,16711983320),(1899,3763342978061292322820),(1904,8781695141205171814550),(1905,130857387729079),(1906,7084121750184204754999),(1907,680113367083835445),(1908,1153060609606852813),(1911,139104932864215),(1912,572017632325853246),(1913,118757524684935),(1914,12684025909),(1915,572013781216305199),(1916,1153060608667254963),(1917,130306893258900),(1919,3542193746401240399948),(1921,314474552341826793549437788213),(1922,4686022496006420889679),(1923,1044962122311327879),(1925,13503521126143398363185),(1926,100617327837351),(1927,9335097463419545747637),(1928,9408965508355497320620),(1929,391847256133115929),(1931,129757876101284),(1932,1071984270166999175),(1933,3763541157889266212870),(1935,572024227046481959),(1939,549493036447842323),(1942,4685909891719199383577),(1943,572008833883758630),(1944,69826370822199),(1945,8191327264456335212694),(1946,118759537975432),(1948,468429893160902701),(1949,118207768854664),(1950,118210252169382),(1951,1842007985816510510),(1952,563003285440045109),(1953,436884902143983641),(1954,68726725238869),(1955,999917328065290406),(1956,34156250045217882449068076),(1957,69827377856572),(1958,4686036006804967137335),(1959,2576175538225075449395465706487852),(1961,118210453495974),(1962,572010485164728400),(1963,34156176249234388490338350),(1964,16980025491),(1965,14160724053),(1966,126457663250575),(1967,572024229798355023),(1968,69826370871355),(1969,1842033274382549031),(1970,68726725271643),(1971,15053106176229332729888),(1972,1842020078028251140),(1973,68726724976693),(1975,27203708975711765798461486),(1976,140204511453359),(1977,508942496182009901),(1978,13221158997),(1979,3763397025106856566790),(1980,37480869840641306955325488),(1981,139104932913345),(1982,1819524072808636460),(1984,8892375605650314879142),(1986,990900232534524037),(1988,554003234286264358),(1990,240189082819664412155060797484),(1991,468430992672546863),(1992,7969682573058819367045),(1993,9445800442560935329997),(1994,4169432579004164341805),(1995,1139531663681945745),(1996,508963938873499696),(1997,508942496181723153),(1999,572025878461669447),(2000,572025877991931983),(2001,743156068171702373),(2002,508960090515693600),(2006,68725584339004),(2008,563017030409134125),(2011,15101305038),(2013,779202459658715272),(2015,127004801384580),(2016,1139543212245655733),(2018,1044962118888358033),(2019,136904768757886),(2020,4501505510174120886311),(2021,572024230267854903),(2024,4686022496006420889647),(2026,508966138500735024),(2028,563009883046584356),(2029,1842034374364053553),(2030,55529699713069),(2031,68726725025845),(2033,140754200338648),(2034,138544975372373),(2035,508960090515578897),(2038,896316943107244164),(2041,68726725025851),(2043,441397847553171511),(2044,9445872497405053059246),(2046,139100369043604),(2047,106115691372716),(2049,4169459613798484017169),(2050,1324114369768120326),(2051,9372067512759623278742),(2052,1837538475210555468),(2053,118757524684949),(2054,860257356205662311),(2055,9408915964910768808070),(2056,572019281391763503),(2058,7305658333200229924999),(2059,69825297096763),(2060,77078245453459833969164438),(2062,3763586205431351590988),(2063,1783494178157273166),(2065,16980353120),(2066,38387564205351728073662512),(2068,454899300049502253),(2069,1010193228048634083570570797104),(2075,9445881521099398504638),(2077,382838957232398341),(2078,9482135417276229935189),(2079,972861642084761732),(2080,106115624304689),(2082,1819489987813892140),(2083,8560325178182092259462),(2085,990909028627521669),(2086,140200014921894),(2089,140202833617079),(2092,132506520928429),(2093,132506520682669),(2094,140200014872726),(2097,999912929481638033),(2098,37782363340203724858834988),(2099,454917993894920229),(2103,563009333223759925),(2104,67623992074276),(2105,20937105661722705870220209271324483606),(2108,33853944789819433645621292),(2109,1819489987679658030),(2110,100615448477828),(2111,12282159236),(2112,563000534983155748),(2113,37782953708079374922121269),(2116,1139541013222342862),(2117,77078245453459833969107097),(2121,76775645023141753464963222),(2122,1153061707238965398),(2125,10402971780),(2126,9798991877),(2129,140754200355032),(2131,1008875041712513077),(2132,17181909092),(2133,436884902009765905),(2135,124807321936022),(2136,4686036006804967399511),(2137,70126110063690805182513317),(2138,9371981942711529709673),(2139,12483698833),(2140,126451958227045),(2142,8744801651408284024998),(2143,71335183677954199131553924),(2145,1153061709319823535),(2147,15089828479207433445385),(2148,17593863905285),(2149,72846340961463739788607638),(2150,1085491219885859022),(2151,132506252427473),(2152,4575080794195117850661),(2153,4575080795294830805029),(2154,141304224751712),(2157,1139531662272684177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11165aa86030641 0x12e614a9005052d 0x180e7858bbb1481 0xb4c1a081d90d3d) (w 0x22fc104891c8d4f 0x1f3e2d188e88eb7 0x260a3f5c4f915b1 0xba4646431b8636)) (q (w 0x177e06d85de85d3 0x3fe245dc4271229 0x1b7417848e989ae 0x92e379824a85e3) (w 0x2012286c50d100d 0x1bcc11f48058d0e 0x8ae30e822a847f 0x3892308c5950c21))) (q (q (w 0x65c18a8fff1272 0x3dd41bd4197834a 0xd9a18ac0190b22 0x129c219437b8036) (w 0x1a3463c461d882a 0x156471948078dca 0x1d5c2fd87691606 0x2a6c2b147578f1e)) (q (w 0x16d47a549158306 0x24560cd8915058e 0x2d9a2b3c5671239 0xb4c75c49718652) (w 0x176e27f85da9307 0x1974512820d0b11 0x201c8678a1c841b 0x272637285910c0e)))) (q (q (q (w 0x101c1b880230389 0x175482d817f0c9a 0x16444e48937048e 0x10bc48689c98dca) (w 0x10bc4e48b670032 0x2726372801909fe 0x37ac71e800d0315 0x361cb83950a6e)) (q (w 0x1ba40c5c3151099 0x21bc26683b10a56 0x3a6c5d68a71104a 0xe5e00c801d1392) (w 0x158c0b782790e79 0x29c44128259072e 0x3441c801d10de 0x112c2c88e9b175a))) (q (q (w 0x13fc7ba80191392 0x12fc01581f0801b 0x2940bf839b026a 0x3742c38a3b0c26) (w 0x10bc22888c106ea 0x2eb427f800d0a6e 0x272420a85911d36 0x244ec41f18032)) (q (w 0x267213cc5371c7a 0x1361c4839b009a 0x209412b80d516ed 0x4c44fb8293001e) (w 0xe142c48159031e 0x5fc026861307be 0x116417f890d0666 0x14dc1ba8de101ba))))) (q (q (q (q (w 0x7c426c82791072 0x164474d8bad001a 0x2724225842f003a 0x27f45bb404d8032) (w 0xa4c4128257070b 0x2abc0ad82ff13ee 0x164451d80a502fe 0x2965d68e9b0a6e)) (q (w 0x96441281830709 0x2921c2ce9b04ae 0x184c1c2829701ba 0x161c0c781a70342) (w 0x9e441c804d0b16 0x14dc00681f109b2 0x112c4e48e9b175a 0x642c8801d085e))) (q (q (w 0x407c0968048801b 0x14d43d387350f1e 0xe14149865b0616 0x10540c781a11d1a) (w 0x20e433d85650a76 0x14dc2c8844b1c7a 0x744378bad1d36 0x407432d40498032)) (q (w 0x29c40c189c6809b 0x9641c28825039a 0x1242a984e5009a 0x16442258e3d1072) (w 0x159474d85370a76 0x3e8433d8e8f175a 0x105400c801d10de 0x29c40c189e68093)))) (q (q (q (w 0x42c84940a58a6e 0x13412b82591072 0x154c27280a5104a 0x3e840248009034e) (w 0x14ec2b2867b1d1e 0x3a6c5d6886f10e2 0x164420a801d085e 0x112c62640498032)) (q (w 0x4b6272878e8217 0x42e024810b1071 0x14d42a98fa10259 0x105433d8e8f0cb6) (w 0x4b62b280190b22 0x4b40f8c01d10dd 0x42c12c81a70a76 0x20940068871001a))) (q (q (w 0x642c8842f014a 0x2bc412410b8012 0x3aac38740af9072 0x37844918a630a7a) (w 0x13944338f1b0f26 0x19ec74785531f42 0x42c4378871034e 0x164420a801d0062)) (q (w 0x42e2b2800d0032 0x3c6c38780a91bc1 0x29ac41c412d8f26 0x3ae22580dd01d6) (w 0x26404b833f02d5 0x250c0a587f500da 0x2034162800f0192 0x378401c8037022e)))))) (q (q (q (q (q (w 0x196c163812d01d6 0x298c2a3853d1e96 0x128443385651246 0x1e741fc84330e72) (w 0x19ec747861d0ed6 0x644378fa10c42 0x427201cc415003a 0x136401c406d858a)) (q (w 0x124288861d1d52 0x19ec747810b0aca 0x21bc00688711f42 0x180201cc415003a) (w 0x25e3ef839309ca 0x248a075c1d317ed 0x19ec7d08e8f13ca 0x3420a88710c3a))) (q (q (w 0x5ae00080390a76 0xc5442686fd0a51 0x292425084d9015e 0x3a3c78d84331d52) (w 0x21c430e867b1f42 0x15940068049082a 0x44c243816b0072 0x2be335844b085e)) (q (w 0x128426c806d0259 0x3a3c2198ea9009a 0x1874406867b1f42 0x10540b580af10e2) (w 0x14ec0858565001a 0x402404b40398072 0x7401c886e809b 0x24540c588248073)))) (q (q (q (w 0x98473a88390dfa 0x1644217844b0226 0x159c26c84a1126e 0x21c4024843310d2) (w 0x21bc3358415001a 0x1b600c8039003a 0x213470980eb0ead 0x159c26c8b2301f6)) (q (w 0x3e8433d8e8f10d2 0x12431090b90c3a 0x21bc20a800d10e2 0x203400c8039003a) (w 0x3e843a3409780da 0x266c00740af882a 0xedc0c18b35051e 0x25c41c80af104a))) (q (q (w 0x1364036880d058a 0x21a421985670942 0xe449b887110de 0x10542c8800d0092) (w 0x278a006c019003a 0xe616a8f4b03ba 0x1ec45e184b11415 0x1be433840498ed2)) (q (w 0x1a8204bc5b100db 0x2daa057c67d091a 0x21da075c4f70db6 0x7542a8410b803a) (w 0x213c0068850825b 0x404007416b90b6 0xaac15482948317 0xa3e27b8d6884f3))))) (q (q (q (q (w 0x35da062c0c51b29 0x15a452442ab8b56 0x13e44398b0e862b 0x4a402389b6870b) (w 0x3f44708477162e 0x740568878872f 0x11662e7862c87f3 0x3e7a243cd2f0fd1)) (q (w 0xf0448e44cd878a 0x3b2c2af43c38786 0x9b482c81d08a53 0x27e46a845358cca) (w 0xa7c0ce8a5e8a7b 0xac22a3c2670336 0x16442e8872d0de6 0xac65d68251126e))) (q (q (w 0x154e10082090af1 0x212225dc4f30975 0x8bc4f745698fd6 0x12fc24f460182c6) (w 0x10ac52b449f826a 0x69420e442b8386 0xe24028849a883b 0x2c041ee808f043a)) (q (w 0x1a3428286d0811f 0x12fe3738c108937 0x11dc07b84291691 0x18765eb8e388a0b) (w 0x11b233ec0e31dad 0x44007838708aa 0x63c26c85ed0cfa 0x2e5473c81b51ec2)))) (q (q (q (w 0x75c1838b9f05b6 0x187441980dd114e 0x2c844448d3901c6 0x27bc5dd8307173e) (w 0xe6a33ecf2d02ce 0x1abc3448b73135e 0x2e2c38285210942 0x1f7c1ce8f0b0c42)) (q (w 0x6643a587530ed6 0x39e47b08c47031e 0x144433e82db055e 0xb1c35a83370cd6) (w 0x18740eb89911e5a 0x27bc5dd8d3901c6 0x59c5908307173e 0x12b434e46e98aca))) (q (q (w 0x311c301894d1786 0x180e33d89250596 0x26445dd85650dd2 0x59c4f781d7060e) (w 0x2eec30146e99642 0x180e0eb83071322 0x8bc1c187e10ffd 0x1f7c1ce8f0b0736)) (q (w 0x1d2c3a9800f0ed6 0x63c76b81990022 0xabc73c8f61188e 0x180c33e82db13da) (w 0x3cb4443882f172a 0x187406e81d71322 0x27bc5dd8d3901c6 0x59c5908307173e))))))) (q (q (q (q (q (q (w 0x135461e42af8dd2 0x18762ca8c128c07 0x19f62db8fa30509 0xe4c6f287310435) (w 0x1ba632c84170832 0x136c1c98b8b129d 0x17aa396cf6709be 0x3d2a0fac1f50776)) (q (w 0x1d6a1ddc5c51e72 0x3d8c3ef45c589c2 0x146c5a786328e6b 0x1d1e1c58af08e73) (w 0x2f3a1b2c76906c9 0x20b45c5475782ce 0x89c7a1475b8b6e 0x1e9e56082948f3b))) (q (q (w 0xa623d8c36b0891 0xc1c0738415062a 0x9dc2308dea862b 0xe4c2e58f4484ef) (w 0x26347a547d58faa 0x282c21686a08fc3 0x1d4126442d8cf6 0x4441c38928849b)) (q (w 0x9445958e49001e 0x27fa3ffc5a7034a 0x1b52417c1d1144a 0x1c1a419c46d0b0a) (w 0x3247c848738d0e 0x108e21185209183 0x12b428d83a30d39 0x24a626e8bc2922b)))) (q (q (q (w 0x28c050807703dd 0x12fa4a7c25300d2 0x9224cdc2510b4e 0x76441142498732) (w 0x492411c62d0c66 0xf7c7ae40c18182 0x13ee27d891a87bf 0x15ca48dca211049)) (q (w 0xbb4412499d878a 0x26de1d28a4485db 0x331a4e3c0ad10dd 0xe1c57349c981be) (w 0x14dc2cf8d1493cb 0x279e34686d08b3f 0x27fe59b8dd50511 0x386a085c0ad0215))) (q (q (w 0x227a11ecaf5047a 0x28b2085c10b1af6 0x2aec63a44c38986 0x28b658f800e941f) (w 0xdf2520c09710d5 0x15c45134a458f16 0x29ae280824894af 0x127a10ac215035d)) (q (w 0x85c105449f89e6 0xc3410185fb0326 0x13ce5eb8b84842f 0x64c105cbbb0415) (w 0x29c618682030bf6 0x2a6e056801d10f5 0xc44557c2cd1195 0xddc48a878f0ef6))))) (q (q (q (q (w 0x114c22b86510836 0x39c14b81931e26 0x804868431184b2 0x115e14b829504f2) (w 0x1b523bdc3a71979 0x153465e4abb9b26 0x24ec53d84370036 0x170663b85c0957f)) (q (w 0x2c52560c0130d49 0x55a0cbc591032e 0x3c9a1f1c15b07c6 0x31144c54ad984ba) (w 0x25c627b897095e3 0x21e22f5c3b90bd5 0x21aa582c887001a 0x2bd454f4b159646))) (q (q (w 0xc6c57a4b1f8636 0xc74128834f01f6 0xbcc12a431b90d6 0x1bcc0b287f504ab) (w 0x2a6408789609643 0x3d6c23349618842 0x43c4b088610916 0x147426c84e110c6)) (q (w 0x2194406831d1642 0x2584178887092c3 0xbc4250823e85e3 0x96c611423f863a) (w 0xbc67a5827b0b96 0x25343aa88df188d 0xbc633d82f1059a 0x17fe27185ff1239)))) (q (q (q (w 0x3d2c46fc1dd04fd 0x17fc3c9496185aa 0x9740ba87c70e1e 0x542590c27b04fe) (w 0x316a0a8c86b04a2 0xbc64b082f10bfe 0x184458185150d79 0xbc45908a0710d2)) (q (w 0x9ec12b865704b6 0xcdc4b081511e96 0x1294256831d0516 0x233c37388710cf6) (w 0x2904435823f10de 0xc6c4068b1510ca 0x1a84163834e82a3 0x9444d088710cf6))) (q (q (w 0x8fc437831d02a2 0x2c54520886b0636 0x8fe128834e82a3 0x544412831d05d6) (w 0x1f4c2e5415190d6 0x26ea178c3a307fa 0x221a18dc8bf170e 0x1eb444143f987f2)) (q (w 0x17fe2568f4e8b97 0x1a8637c86e30c3d 0x2b420d4d0890351 0x734658861f07ca) (w 0x15740f98d188c3f 0x1440af46f99186 0x2962d080a48f5b 0x168463085350839)))))) (q (q (q (q (q (w 0x2824637441d8a6e 0x1f4e1eb840c8a6b 0x37ac29a82770d71 0x168429b81a51da6) (w 0x107620e8ed284ef 0x1ae642682d104fd 0x230e44180250e05 0x9de41c841d04ed)) (q (w 0x19943e484610a69 0x3b44363829f083b 0x16a43388675034a 0xa7c20e82a48a6b) (w 0x10762d48675034a 0x2ea41f081a51e8d 0x14d420e821d1602 0x268601288628d8f))) (q (q (w 0x78c6834a078e06 0x281c7fe8281087a 0xa020f1c4850e06 0x1f2433281e51b36) (w 0x107429a821d1602 0xbfc3e5443d8b52 0x1bb44378223083a 0x281e41285a90ce2)) (q (w 0x7940f1843d109a 0x19d433881a515da 0x199432e8ba9072a 0x107410e8b010f92) (w 0x1b1c2d482770a6a 0x19946e481a512b6 0x107410e8b010f92 0x372407d85a90a6a)))) (q (q (q (w 0x87458087c90cca 0x78e20e85a90a6a 0x230c0128f431021 0x287c4268a070e06) (w 0x84c1038fed003e 0x6941118aed020a 0x118407d82ff0ce2 0x84e2d48675083a)) (q (w 0x6941098e4920f9 0x234c19880510b52 0x10740f1897f1dc2 0x3a0f1c5a9034a) (w 0x38da109d04b1346 0x78c41c421d8dc6 0x9de63e863c83c7 0x28b221ec2d30ebd))) (q (q (w 0x1354642453595e6 0x107437a907e8d8f 0x15f43038b32883b 0x219456781e28afb) (w 0x230e4d0886e8deb 0x16324adc96f1a65 0x3a4bfc6090702 0x345c15f863b1c92)) (q (w 0x38dc37a81e30b4a 0x28bc33288391656 0x169420e90068c77 0x6940f18e370dbe) (w 0x20e40d2863b1072 0x7453a886e83c7 0x18ee62b894c883b 0x3f92036c5a500d9))))) (q (q (q (q (w 0x6847c046f5803a 0x9ac06382869343 0x48c4608dc4940f 0x230626d8dba8247) (w 0x28260d082370379 0x287e1c0850915c5 0x1102516c5b71509 0x325a517c42108e2)) (q (w 0x27fa542c82501b2 0x157434b83691b5a 0x25bc3d846978a6e 0x1f40a547b18736) (w 0x22c5e2407d89a6 0x2b8e132839a959f 0x1cb43af83050f39 0x3964435479d82ce))) (q (q (w 0x2bb4116834695db 0x1f72576c16705a6 0x59c3ce87dd8602 0x39644358aed03c6) (w 0x16a4426898710de 0x1e76438821d10e2 0x16a429b87850149 0x2bb611790aa814b)) (q (w 0x1b1e363896d0f41 0x337a3d0c50b1465 0x26fc4064b218766 0x18a47aa49bf8b52) (w 0x19ec34e8e370cda 0x26fc255821d10e2 0x29047bd886f10c6 0x20346b388648c53)))) (q (q (q (w 0x36c2314c6290b52 0x26fa591c66b11fa 0x2947504b339e82 0x10bc4dd88711cb2) (w 0x20944df84ab0d2a 0x3ad259acb231666 0xb1c1db88bd12a2 0x2c8c5998825166a)) (q (w 0x36c2314c629109a 0x18a4437801d12ea 0xb3c7424629937e 0x10bc2888aaa92eb) (w 0x18a63148b23137e 0xe1c08681a71925 0x2aae563880c937f 0x21c2314c6290b52))) (q (q (w 0x63c6494b239266 0x2cce6d38a0d01ba 0x2c046ed85850421 0x18122c2c2190423) (w 0x14ba302c307060a 0x328a263c4c716da 0x3dc651418b8316 0x12ac552418b8316)) (q (w 0x3424681903e8a5f 0x16dc57f8bd2966b 0x123425b4aff8956 0x1b5c5b544b78a3e) (w 0x224199815c968b 0x2e4c52f890a9693 0x30e06181311692 0x2d240a180751725)))))))) (q (q (q (q (q (q (q (w 0x2d3e1c3858c9217 0x125663f84950f25 0x21425b3c6810fd1 0x1b025b6c84f003a) (w 0x6047e24b7396fa 0x24c44fe800f09d6 0x11d443244eb972a 0x12bc5324b779b62)) (q (w 0x78c130862896fb 0x21c2130cb7710c6 0x78c17f83070afa 0x98613088608afb) (w 0x2f3e309850713a9 0x36c4130847b10c9 0x162c047858884c3 0x36c0638fbe97a7))) (q (q (w 0x288459b834d1052 0x380c1a74a219412 0x19941748bdb862e 0x10aa174cf070cba) (w 0x73c11b8665165a 0x25441a68283001e 0x28840c082eb01b2 0x1b603685a9043a)) (q (w 0x2d3a06ccea71001 0x73e2d4800f034e 0x69c0e180570235 0x60c34b80a4869b) (w 0x2962d488251b62 0x11c44378d7b10c5 0x21841308db103c6 0x21ac72c8a9310e2)))) (q (q (q (w 0x21aa215ca41109a 0x26fc00746979b96 0xb1c26c88bd12a2 0x396443889bb0a3a) (w 0x59c43585a5090a 0x144441286290226 0x10bc34b886f0956 0x2134130842b1b62)) (q (w 0x1b4242442b9482 0x14446d886290226 0x1c0c036c82504c2 0x16a4338879d0d6a) (w 0x188428886290896 0x1a5e130842b0d2a 0x3a400c47110c5 0x254403688bd05d2))) (q (q (w 0x144435a870305d6 0x16a4412867104c2 0x1b621586210d2a 0xe1c362810d1925) (w 0x254400781cf034e 0x12142d48671117a 0x1b443885110226 0x1a5c4008629104a)) (q (w 0x12ac53382611b62 0x20041308a3d10c2 0x1a540528db10d2e 0x2182036c42b0c42) (w 0x13ac3fa40a59002 0x213443883070fca 0x20940f18f7b130e 0x21bc2d4842b04c2))))) (q (q (q (q (w 0x7443142e980da 0x1b4338c86f09d7 0x1e7413042e985d2 0x18a46d882e9014a) (w 0x1a5c7288cc08d2f 0x18a417480a510de 0xba603682611b62 0x39c27089cf1099)) (q (w 0xe561ca8dda8d2f 0x1ac40bd834d0bce 0x3c1c0e7865d166e 0xbe47ac8a01117a) (w 0x44c242884d02ce 0x128431085110c52 0x9847bd842b0d6a 0x16a44008f0f05d2))) (q (q (w 0x3dec34b88251b62 0x73e130862903c6 0x1b5c34390c31209 0x128443781cf10e2) (w 0x1b6412806d05d2 0x345a0e7c35f10e1 0x274c30485091902 0xb1c4f689730736)) (q (w 0x59c08a827b01ba 0x169452086eb109a 0x9440082590c42 0x1b4314811304ea) (w 0x98623a886503c6 0x27ba174cf771379 0x197435890bd0446 0x1ad413a82111a2e)))) (q (q (q (w 0x59c12c827b058e 0x7ac31481e300da 0x20a45d48d3e8423 0x135c10885371a4a) (w 0x2ccc0f589d30736 0x45406e89ed0b52 0x94400884d02ce 0x18a4089806d04ea)) (q (w 0x73c13081e30d6a 0x7ae7bd847510ca 0x9ec1f5878f1755 0x59c5d08bc90a3e) (w 0x78c12c8f7b109a 0x44c13a8025014a 0x984435806d0c52 0x136423a8865039e))) (q (q (w 0x9d434a88c303d6 0x73e314811300da 0x3a0f5c2c91eed 0x73c2108d331686) (w 0x1b413a802510c6 0x73c4b686290226 0x73c851402589aa 0x9601288608423)) (q (w 0x20a2130c1cf1631 0x15940c78f7703f2 0xd745c28494869b 0x39b21afc99114c6) (w 0x12a421b442b84b2 0xd7c2158b85092a 0xc1c08a899110ce 0x1b5c438886b02ce)))))) (q (q (q (q (q (w 0x2c6c03681e30422 0x9843148025039e 0x435410840259982 0x29044264025804a) (w 0x846012886e839f 0x256a130c4711b61 0xd7e2108471143e 0x2132215cb8511cd)) (q (w 0x1256108806d1e82 0x135e24a8261109d 0xc1c438835f0f41 0x21846b2847103c6) (w 0x844314849509ae 0x23440ae435f80da 0x586468816082bb 0x58224ac2d50eb1))) (q (q (w 0xa5c4fb80dd05fe 0xf9430b858b031e 0x44c2c289d307c2 0x586288825904ea) (w 0x37414a82ff02b9 0xf841f286171926 0x42cc504415d84b2 0x1a846ed81cd07c3)) (q (w 0x5842bf858102ba 0x1b413a862903c6 0x5762d48db104c2 0x7340d0823707c1) (w 0x6f40b7827c82c3 0x44c0c6806b049e 0x3442035c25904ea 0x1ac724824f0696)))) (q (q (q (w 0x1634230845d070e 0x3bea035c27502c2 0x7dc00f85e50772 0x1e60be8079038a) (w 0x3c17f810716e5 0x2f6c1218079069e 0x1ac2c181a715ea 0x197413a81610cf6)) (q (w 0xa5a035c6630cca 0x964284846d01ba 0x274c2c6818f0cc6 0x44c0ae8d1700d6) (w 0x1b42d48db10a22 0x18a4438821103c6 0x25c71b802504c2 0xe541a7406b843a))) (q (q (w 0x1e140bf89d9062e 0x94438867b146e 0x188469285a10a6e 0x1b45208ad3058e) (w 0x1ac10e88610956 0x1ae108835f04c2 0x2dda03cca751099 0x3b2035c86300d6)) (q (w 0x23540f1409785a2 0x1e72076c06b0c52 0x16a40f1806b12fa 0x15020aec62910ca) (w 0x9d40b086fb15ea 0x21c20b0c5a900da 0xf9452c418d9226 0xbfc4d4861f0342))))) (q (q (q (q (w 0x93c5e9808f0432 0x1fd435a8a9518f6 0x5943ce8d25109a 0x94314851102ce) (w 0x14dc2d4806b0896 0x36a40c68860811f 0x28e4426818d883a 0x18a40f1808f10ca)) (q (w 0x3b4310806b00da 0x18a40c681e2811f 0x2132076c06b00da 0x57404780ed02c2) (w 0x2132012c02510de 0x78c520808f9af6 0x3b6108802500d6 0x1bdc6f3841d10c1))) (q (q (w 0x21ac432884d0b4a 0x1b40f180ed1482 0x3b6438802500d6 0x213436f857d1e25) (w 0x940768a4110d6 0x78c314806d00d6 0x218c0a78860804b 0x16443708e2d156a)) (q (w 0x21c2035c73d1c5e 0x94434886b19d6 0x1b643784d900d6 0x3bbc076c4eb10c1) (w 0x1b6036815d9a6e 0x586036847b1ae9 0x21ba0c6cd7500d9 0x7420a814f0ace)))) (q (q (q (w 0x21840c6847510c6 0x21a4438884d02c2 0x136403686211482 0x1ae2036c06b004a) (w 0x1e4c3c1892306f6 0x129c2578ceb09ce 0x53c2c98337147e 0x151a0b0c87110c2)) (q (w 0x584412418d8566 0x219c18a8839031a 0x94434814f0b26 0x42a20a7c87110c2) (w 0x21ac0a7884d0df6 0x218400e886f1592 0x19ac47e847510c6 0xd64035847b0a22))) (q (q (w 0x21ac0a7884d0df6 0x218400e886f1592 0x11d423d88fd10c6 0x9443485110cd6) (w 0x21320b0c06b10e2 0x35d4435814f06b2 0x21bc0b0802510d2 0x1ac4388861003a)) (q (w 0x53c81e886a829f 0x58401288691aea 0x1e2480f414f90c2 0x2a9467583c51056) (w 0x21bc5db85ef0b26 0x14cc37b86ed10d6 0x19cc0c6c02510d2 0x53c0b0806b10e2))))))) (q (q (q (q (q (q (w 0xdd45db414f90c2 0x218c0c68ce083c7 0x19b42968bcc831b 0x21bc2c98a3d031a) (w 0x2034240815d10d6 0x21a4036853b029e 0x5840358871004a 0x584769406d90c2)) (q (w 0x21aa036c06d10ce 0x21a40b08d751d3a 0x34dc437867b004a 0x53e035887100da) (w 0x87c007900d009d 0x21a46fa814f1072 0x21ac0358871004a 0x34dc43781611aea))) (q (q (w 0x2c44433414f80da 0x2094168867b1da6 0x5846ba886b029e 0x21c40368d3710de) (w 0xd64433414f80d6 0x53c42686fb1fc6 0x35d469b886b10de 0x1ac438802510d2)) (q (w 0x9ea035c06d02c2 0x12b4515406d92ae 0x164c2998f5f154a 0x20920a7c5ef0cf6) (w 0xbac412415d989e 0x6365c4844082c3 0x84601284f10491 0x1b3432486791469)))) (q (q (q (w 0x142c083870a8433 0x153421b421d864a 0x1954833827c843f 0x11c41042498cae) (w 0xf7c03a8ad10136 0xace3f08f7c84c3 0x30b41b58b5b0735 0x2372175c96f00e2)) (q (w 0x18fc4124315860e 0x183c6cb86ce8697 0xdee2858b4086bf 0x20921cac67d1049) (w 0x16f435140cb8196 0xe6428086928773 0x9ae135882487c3 0xd1c0fe89cd182d))) (q (q (w 0x129428e43e58686 0x10762e186a2882b 0x3b1a220c3310935 0x40941a2445d859a) (w 0x23242b889ea88c3 0x75483844d79de2 0xb3c4c6834719b6 0xbd617a882489e3)) (q (w 0x9ca0bdc17b1049 0xa04412427384ea 0xa1614288248503 0x20920c3c1871049) (w 0xb7441242838506 0xa1e143882485bb 0x2092144c2891049 0x2fc41240d581aa))))) (q (q (q (q (w 0x31e0638824817f 0x2092067c0cf1049 0x60441240db81b6 0x99e13388248303) (w 0x2092134c2691049 0xb9441242e385c6 0x60e0c1882485cb 0x20920c4c1891049)) (q (w 0xbdc41242f985f2 0x14b64b3882485ef 0x20922a3ca531049 0x297c412456793f6) (w 0x15fe4f488248afb 0x209205cc2750171 0x295441242c18582 0x160e4ef88248b03))) (q (q (w 0x20922c2cb091049 0x2ce4412458d966e 0x16965ca88248b43 0x20922d4c7db1049) (w 0x2f7441245c3987a 0x2e00588248bcb 0x20922f3cc211049 0x13c4124609995a)) (q (w 0x183e6908824809f 0x209230fcd3b1049 0x3f04412462992ba 0x19265bc88248c7f) (w 0x2092336c9fd1049 0x2544412467d9726 0x66e0cd88248d27 0x2092131c2631049)))) (q (q (q (w 0x2c744124697968e 0x1a8e7ac88248d43 0xbf22efc5df1049 0x390441242fd84ea) (w 0x1c2e4d288248d73 0x209239ec9531049 0x2dc41247859a2a 0x1e766488824816f)) (q (w 0x2092301c6031049 0x65c41247db9c32 0x1f864ff8824832f 0x230a400ca071049) (w 0x167c412427584ea 0x208659a88248b3f 0x209245ecaff1049 0x242c41240c38186))) (q (q (w 0x20965d988249187 0xd8e1b189991cd9 0x234621a865904f9 0x20aa00ac0150026) (w 0x1fa246ec5330bde 0x19ec35f88bf0796 0x24165c2811691fb 0x158a485d03b04fd)) (q (w 0xeb62e9864d075a 0x31f2326c1931379 0x41ec6a189239792 0x2f947b7495184f6) (w 0x3c143178f650552 0xe8448e89251e96 0x21cc36949538cf6 0x9a433448738daa)))))) (q (q (q (q (q (w 0xd7451649578d1e 0x16dc7a29065129a 0x15f456a867c92b7 0x9a4171828692bb) (w 0x25f62d0855e92cf 0x10f241ac47d1069 0x2d242be443d8596 0x5cc4ac48c39186)) (q (w 0xee625683b882e7 0xc524acc5b712a5 0x764096498d8bde 0x1a3428086cc825b) (w 0x22542b488889333 0x1044432456990fe 0xc34426841190de 0x26dc55f49a58612))) (q (q (w 0x26a633d84ab086e 0x26f653d8b9b157d 0x1ba24dfc3d3161d 0xe9e2198437074e) (w 0x2222374d0c90469 0x25324e7c2d109aa 0x32c14149d39862 0x8244fb49d985f2)) (q (w 0x9a457349df840a 0x27ae1358caa93d3 0x1fe234fc6530d3d 0x14402949fb82ca) (w 0x17540c4856280a7 0x27f666a85628313 0x247a4ffc9151699 0x17bc48f4a0189c2)))) (q (q (q (w 0x1b2467a491f89c2 0xacc1a146c98d0e 0x114c073830e8567 0x272c026841b0efa) (w 0x76461989d2809b 0x2cfc1a384ad094a 0xb444dd8cdb02ce 0x137420a41d98cf6)) (q (w 0x1df62698ca488a7 0x8b431781df0681 0x1a34213849e8683 0x272e1849010893f) (w 0x274e03880d50295 0x1c420eac1d513c5 0x5bc46847119fb2 0x23462ad855d06b6))) (q (q (w 0x20aa4f1caf9086d 0x1afc3aa864f0f0e 0x7ec7c44a079892 0xf7c0af4a0997ca) (w 0x10a4084846c943f 0xc340c889f68213 0x27dc01d88e68323 0x10dc1cf860a8077)) (q (w 0x28866bd81f0873f 0xb4483790831bd9 0x8947a14a2b8956 0xcc02d8f7d1e7e) (w 0x46c7ee836307ca 0xd8e0b38ba1022a 0x15521f2c5ef1201 0x1a6c21b41df83be))))) (q (q (q (q (w 0x240605688628aab 0x1aca516c06b10d9 0xa22265c4cb1f26 0xec7bb4a358302) (w 0x132e265839a946f 0x28e63568ba50d5d 0x294e1868f1f13ed 0x3b12175c0d705d5)) (q (w 0x33ac1d08f610612 0x19ec51485ef1b22 0x17e427383c894ab 0x3e2446b43c98786) (w 0x14dc82c48d78bde 0x1b6168806c94b3 0x1ce210cc4a10431 0x13e437f4739944a))) (q (q (w 0x4c410e835502b6 0x37c071870894bf 0x45c01a84b88e13 0x1cfc3a487091566) (w 0xe460c44b986ae 0x325441d4749861a 0x299e255886094c7 0x2afe440801d1115)) (q (w 0x162e2c4900f0b15 0xe6a56ac2071881 0x96425c4ae7877a 0xf8c02581568973) (w 0xf8e774839a8097 0x1b5c3438ae50936 0x96432689508937 0xc02d464d82ce)))) (q (q (q (w 0x224674495181e2 0x10f45f28c5e95cb 0x114c3c783930566 0xace33d8169191e) (w 0x3bca131c0cb04c5 0x199414144538202 0x2bfe333828295f3 0x2c2605f826b0509)) (q (w 0x74206cc71d01b1 0x53c434471d96ea 0x2c4658b8556961f 0x11a258cc4791da5) (w 0x404093804715fe 0x49e3308282808f 0x21a2234c5970031 0x1ac4324aff804a))) (q (q (w 0xb7e37182de80d7 0x21c458dd0b115fd 0x2c760358a4105be 0x3f45e38cbf1621) (w 0x32fa588c479004a 0x2cce23c802501ee 0x2c74588cb1110c5 0x2c740f88b10963b)) (q (w 0x33441a4b1190c2 0x4ac0688128906b 0x2c7658880d188fe 0x19c00788f50181) (w 0x2c4423f8b1d00c2 0x2c460c789f68183 0x141c27e865d1545 0x266c2d383b10736))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c4cc8b570fc6 0x2b3425f45078c0e 0x1b3c3468b5711e2 0x169c3738607064a) (w 0x1a366d9839a897f 0x3122373c9b5050d 0x1a1c50942a98552 0x37c07186a48fc7)) (q (w 0x2b5a4cdc1150236 0x194c54e8fcb0796 0x2a764d285609427 0x2f32551c3a316cd) (w 0x6742be4acd8b7a 0x2c76336814a95af 0x384259ac0cb0acd 0x59c3fd4b3784ce))) (q (q (w 0x5a440947ed8fda 0x5ec2a347fb82c6 0x2ce61638bd09027 0x19125a0c6871769) (w 0x2dd25a3c83d015a 0x5144fc89c300ba 0x54e03b81530292 0x26c0ab8133216d)) (q (w 0x1dc07e805d0106 0x27b4284839b02a6 0x426c0318ae48137 0x26c4e18f97028a) (w 0x27b4284839b00ee 0x4cc09d871c80c7 0x18c0ac815f1256 0x17407c80cd0c8a)))) (q (q (q (w 0x1dc22d409b8106 0x18c5a98ae5150e 0x26c7cb805d13da 0x2d1c23f88468277) (w 0x26c6fd813b0c8a 0x436c091405d80ba 0x334423847f018a 0x3e5a04dc645168e)) (q (w 0x1a4064807115ca 0x26c03182c5001e 0x2bc20a405d80ba 0x26e07e88f280c7) (w 0x35b2062c6e10421 0x1fec3f641238a12 0x51601287d88277 0x25ea0a9c6e509f5))) (q (q (w 0x35c3d84105820a 0x84617d8c5c82af 0x7c220ac6e512e1 0x9461d445b8a5e) (w 0x10962fd842489f7 0x2822297c07112ed 0x9443941ff83fe 0x11162ca84448c8b)) (q (w 0x25e238ec67b167d 0xddc1e447b191d6 0x1f662cb8aa08793 0x18423f6c59311b9) (w 0x41c52f46118a66 0x21ce06f81148ff7 0x16b446ec1830abd 0x15342aa8b7e91d7))))) (q (q (q (q (w 0x1a6c2a845558e22 0x154613e827f0cae 0x2f02388c10f163d 0x258450848f384a2) (w 0x3a65f280e89257 0xa6412f82051425 0x2bc211425f852a 0x2b7a057c5210782)) (q (w 0x132211c82d1416 0x289c48a81b5078e 0x35ec54a85c51c62 0x97a026c67b09c2) (w 0x19ec1838fcb1f62 0x45c009827c84bf 0x91c0bf81be878f 0x25de73188c692e3))) (q (q (w 0x109c1cd808700a9 0x2bcc084846d001e 0x25e60d281ba8213 0x1cc12280650145) (w 0xa944728b6092f7 0x25ec04a48e5a15e 0x14941c3800f02be 0x20bc2338a9907ba)) (q (w 0x3a8c27d8af70daa 0x12f4332866704de 0x2560d28331054e 0x20be19986150c89) (w 0x61c3ce8f710cf9 0x2bfc4364a0981aa 0x147c2718dce9427 0xc0bc4a5f8a42)))) (q (q (q (w 0x1cbc38980ef0e7e 0x9f483d82c9059e 0xa4c14a819504f6 0xf7c52640ef84b2) (w 0x142c80c815f0cbe 0x12ac837419581fa 0x2a5636c8cf6949b 0x10841b580d7088d)) (q (w 0x2c7e12780a295ef 0x3ffc1c480510efd 0x7c29443898f92 0x68c60540218042) (w 0x29242b78ab28a53 0x3a4a2b7c65501ce 0x2b4407477f80ce 0x19944134a49903a))) (q (q (w 0x37415282a305fe 0x6f23fbc1a50fee 0x4441524827830a 0xb3c7b941118346) (w 0x27c40bf8c68967f 0x97413e4b498bba 0xdc01e8116969b 0xf609b80ba806f)) (q (w 0x31ca05dc2ff09f5 0x2d2c19c84d9031e 0x310c58641378bde 0xdbc160433992d6) (w 0x13ee0678a348583 0x2a0f1c1e31a3d 0x16bc55b45a98b52 0x496805812492d7)))))) (q (q (q (q (q (w 0xa94151836d0385 0xdb612381c48387 0x246448b826f16c1 0x15fe0c1857e946b) (w 0x10e618388b90871 0x24ea55bc1a51c75 0x3dac5ea4b0d8036 0x3a487c5b7121e)) (q (w 0x18403381b91612 0x18e432086ce8373 0x3c194804e8c73 0x32ba027c18102f6) (w 0x70c0e0464180be 0xa7c0f281bc8387 0xc242fd892483cb 0x2d3e12783548d9f))) (q (q (w 0x1aac2c183af06bd 0xd7e34385d71682 0xe2c632848b08d5 0x7440bd81c4875f) (w 0x26822ebc19f008a 0x397c72e46ab8b4e 0x197465b855b1af2 0x17444a48cfb0576)) (q (w 0x1a1442742bb8b5a 0x25267408b6a8ab7 0x158a4d0c4f7179e 0x36e25a9c5ad0306) (w 0x2d4a5abc4f7051e 0x11122e9cb890ba6 0x11165aa83210e6a 0x181c4f08a1d0419)))) (q (q (q (w 0x7440bf85e0841b 0x1b4c347839b0c2a 0x178629b86d113ce 0x110a39ac2ff1621) (w 0x3a2a221c9b51642 0x6f24f0cb270cc2 0x22ec3a345d78bae 0x12ec27a839a8e8f)) (q (w 0x422a1c2c46f070a 0x19ac38386870a16 0x9bc6ee44bb9072 0x2d1c07d89190252) (w 0x19ac38384bb0906 0x3d405f85668977 0x99c2c289aa81eb 0x159e38a8e5489eb))) (q (q (w 0x199c1ee8053075d 0xcc423389b308d6 0x122c34380538a16 0x19ac383810f0cd6) (w 0x1c1c07684bb1072 0xbdc40940ed8cd6 0xebe00c886285ef 0x213a25dcbad10c2)) (q (w 0x6441e45858c96 0x43c0f6464b9076 0x3b40f6c50b0662 0xe4a076c4bb1072) (w 0x7ac1a148139fb6 0xbfc59f89f70076 0x7ae4518e95032a 0x1a4451c5b3037d))))) (q (q (q (q (w 0x88c3fa853b02de 0x1f94077818f1276 0x65417f89f7068a 0x19ac0f58cc310d6) (w 0x7ae22582590226 0x1a4122853b1145 0x21a43fa8cc301de 0x27dc0c7893b02de)) (q (w 0x5a480c82ff121a 0x19ac07e850b03d6 0x1a1c22582590226 0x7ae0eb8f9481df) (w 0x3be07680ef1099 0x21fa451cf4110dd 0x3bc42688a314ea 0xeba077c86501da))) (q (q (w 0x3bc25d48bb975a 0x3f4065812081df 0x388425dc7f500d2 0x64431886b0d0e) (w 0x5ec34b4919975a 0x3f484a8d411357 0x218c48c87071362 0x2eb435a866b0032)) (q (w 0x219442680ef10c2 0x45416789c881df 0x232c0b3828d17ae 0x964434880d1986) (w 0x159e5cf85669233 0x3b407789191099 0x98448649b390ca 0x11ae285846b2032)))) (q (q (q (w 0x3c12b8181050d 0x37408682950cda 0x1f4c04e42958b4a 0x3c02b880500e2) (w 0x37408681190cda 0x1a1c36a90191c0e 0x27628585a505f2 0x243414a824508d5)) (q (w 0x38843fa809d05fe 0x59c435868705f2 0xf04305409d975a 0x21bc2558aa90eae) (w 0x218c0b38bc9013a 0x122c00c886b101a 0x3b407789b30cd6 0x2764268861175a))) (q (q (w 0x197c6c58cdd08c9 0x2192076c6d10da6 0x322c77c409d813a 0x1b645fa82a109b2) (w 0xd0c16386ac81df 0x41742ec80ef05fe 0x20e436c86870206 0x1472077c01910c6)) (q (w 0x46616884ab015e 0x1734077829590de 0x265c02e40ef813a 0x5a457e8c0d0fe2) (w 0x1a479a405d8db2 0x1742418b470ff2 0x321a02ec1690cd6 0x36cc68e81090536))))))) (q (q (q (q (q (q (w 0x200c607826100d2 0x40c82e82470d6a 0x5e43a187d08213 0x242c8408ded07aa) (w 0xb445268a2b0956 0x40c82e81d30212 0x173441c83af0c42 0x64077816900ba)) (q (w 0x2c2c3f7405d813a 0x13d2077c839126e 0x15fc59a80f5023a 0x3d407788a281eb) (w 0x27402e89371072 0x25cc17d837a80bb 0x1b6457e89ed0736 0x218a077c01910c6))) (q (q (w 0x1a434640f582ba 0x155c090410984a6 0xedc47a85a5023b 0x2bc16384fb10c6) (w 0xa5443784ab0a3a 0x64089809d01de 0x2bf44f68108815f 0x6404e88630fea)) (q (w 0x3be45180af02d2 0x2d4a084c0691e75 0x218a14ac5b506b6 0x2bc0b480ef0976) (w 0x3bd43f740af8032 0x3be00e80f5126e 0x3d045408295086d 0x24dc077886f0956)))) (q (q (q (w 0x17604e805d015e 0xf841cd8a951071 0x11043eb40af95fa 0x2bc5a38a950662) (w 0x122c04e89190db2 0xe6a057c05d0cd6 0x2bf41f080ef86be 0x2bc43180f58db2)) (q (w 0x64335848b013a 0x27344e440af80ba 0xf04305880c852b 0x12ac4f985210a3a) (w 0x243431b86d4875f 0x2d4c0c4865d06f6 0x6262d6850b11ba 0xeba1dbc35b086d))) (q (q (w 0x174057886f16de 0x1b6457e83e2815f 0x218c1f089370d0e 0xebe7a0886f03e2) (w 0x99c0cd8ad703c9 0x79649b81830b22 0x3d44378a610311 0x24dc335848b075e)) (q (w 0xa4c1788a7e81eb 0xc141a2822503f6 0x14841e087d50ebe 0x2ff428e89f317f2) (w 0x79441c8b6f0956 0xebc07a84eb10de 0x17424580af2172 0x17604e86210cd6))))) (q (q (q (q (w 0x8ec2eb8ae10389 0x16b4065869712ce 0x218204ec1831612 0x176432884d00ba) (w 0x21bc288902301d5 0x20e2057c00d10c6 0xde42b940eb9196 0x2da432b844d1e92)) (q (w 0x9ec13f84af03ba 0xa3451f8b7f1fbe 0x3eb4435806d1216 0x2bc4348bad05a2) (w 0x38fa057c05d109a 0x3d623b80cb1d76 0x28403b80870735 0x776204808796c6))) (q (q (w 0x57c32f83df1d59 0x7420f2c4f72032 0x2d8c0508075010a 0xe6453587470a4a) (w 0x532042c05f03ba 0x43400788c300ca 0x7920a6c5a509ee 0x7920fdc66d021a)) (q (w 0x25ea0a6c1fb029a 0x2c740078fb70806 0x91404241fb80ea 0x534486832b03f6) (w 0x35ac00740858b4a 0x141407e8397162e 0x218c27b85111222 0x53417a890c83f7)))) (q (q (q (w 0x203444d87f5010a 0x21ac42680af03f6 0x53602e800d10c6 0x3d627b850501e9) (w 0xbfc19d8a4303c9 0x1fd20f2c00d10c6 0x20340f28f9b010a 0x218c0a682c701ea)) (q (w 0x34057884d10d6 0x2522042c86100ba 0x1b9427b886f1896 0x34431805d010a) (w 0x15543bd40af80ba 0x74c5bf890b1fbe 0x18844658839082a 0x2bc168805d010a))) (q (q (w 0x2be02e800d10c6 0x2bc042815d10dd 0x183410c8152815f 0x3abc24f839b0802) (w 0xdec12384f70dca 0x2bc02e80850dca 0x17602e800d10c6 0x19f2042c66d0511)) (q (w 0x17443040af9356 0x8dc39c405d909a 0x3d61a782230486 0x53602e83250329) (w 0x262c087866100a5 0x534245805d1072 0x8dc33e40538cd6 0x584192834f0486)))))) (q (q (q (q (q (w 0x6565d8886e82bb 0x2bbc68641e580ba 0x15542de8b0d0caa 0x29ec40b84370866) (w 0x964432886b0956 0x93c0b0834e83f7 0x12ac55383250fea 0x7ec432886b101a)) (q (w 0x5340f2805310d2 0x1746a5805d175a 0xc9428580ec80a7 0x14c5b8805c81db) (w 0x5362ea90be80a7 0x352c45d805310c1 0x2182029c86100ba 0x796431805d801a))) (q (q (w 0x7ee12c8e051379 0x4ba10cc22f2005 0x10d4254801b0e8a 0x63c0dd42258866) (w 0xcae279811485eb 0x318a0f6c70703d9 0x90622e827b0482 0x14cc308837d1bd1)) (q (w 0xdb60bd836c86f3 0xc048228a450889 0x34a1d7cbf31d72 0xd1c5f983af025a) (w 0xf2c5df85c681a7 0x4b625084a315be 0x18d21d7c35d0f75 0xf567a28fd50c76)))) (q (q (q (w 0x16d41dbc3b70ac5 0x12ac5458a4687c7 0x2a341ad89fc8803 0x184449380d28807) (w 0x34e0b385331812 0xb2c21e8c710889 0x83a20ac0d305a6 0x34431420f853a)) (q (w 0x454863811a853b 0x117416a8d548883 0x2702226c8cb1276 0x347403a81210c82) (w 0x4b4290446580d2 0x4b63358bc90a3e 0x4b43fa81691099 0x27e4096c0d90896))) (q (q (w 0x28ec0e8846510d6 0x1ad407e850b1d46 0x219433587070d0e 0x7dc1d8840c88cb) (w 0x7de03a80a307b2 0x147c7cc83010c09 0x5a411787e50432 0x198c04d42198fea)) (q (w 0xec62c884648137 0x232c1cd82c71681 0x2f3c3f1857b0126 0x228c426409381fa) (w 0x24c44a446b8126 0x214c446889100da 0x1b62d183b108d6 0x28ec096824503a1))))) (q (q (q (q (w 0x1c1c07e86b513f2 0x2034285882f0cd6 0x2034036846b10d6 0x1b641c88650b22) (w 0x265c4f68b490735 0x20bc4268f4110de 0x1b429b84fd0a16 0x1194474409380a6)) (q (w 0x3f451d89ed0736 0x142c4178e9b101a 0x13f44d7809a825b 0x36410c409b8896) (w 0x74404d812d048a 0x219c43790291476 0x203407e82591e82 0x159474d850b105e))) (q (q (w 0x24c435884d00a6 0x2194029806d1072 0x119c2098d8c80db 0x37407187190d32) (w 0x59c69c88730b82 0x443d040938d6a 0x232c28580928137 0x122c04d84b90492)) (q (w 0x14c2b2866b0226 0x1b441c884d10ca 0x24e7a0867080db 0x1b6426886500da) (w 0x6944068103122d 0x7da04dc06d00a6 0x3114620412d848a 0x69435a89b10662)))) (q (q (q (w 0x19ac089848b00a6 0x21940b3811501ba 0x2ffc7338f328433 0x26c089848b0432) (w 0x69414586b50cd6 0x70a04dc05300da 0x263c2c58b2d00a2 0x1460d285370b46)) (q (w 0x3a6c00c82e71021 0x9d2028c1a500a2 0x14443281131e82 0x14c036809b109a) (w 0x1b636d89a080a3 0x1b6c6cf849f0995 0x232c53a82c710de 0x14402984f71072))) (q (q (w 0x1440068863109a 0x3b2408780948137 0x14404d805309ee 0x146028800d10c6) (w 0x1f8a04ac32b0eb1 0x14c303886f0db2 0x224a04dc051214e 0x213210cc1a511a6)) (q (w 0x24c432409b8136 0x433204dc84d0136 0x351432e820d09fa 0xa7440386e509ee) (w 0x14c02885a70136 0xc7c0d28f3c80a3 0x2e9c23181288137 0x90c0d98a250daa)))))))) (q (q (q (q (q (q (q (w 0x161c0d08af5069e 0x26c41c41b38b12 0x14204dc05100a6 0x3f451d4195832a) (w 0xd4c12186c503a2 0x6cc30a8af5069e 0x12e2173c537064a 0x3621d8c27d1746)) (q (w 0x185457a80f514d2 0xc942d185370366 0x6ce1d8880c81eb 0x1594541853b01ea) (w 0x3d643584ab04b2 0x29442cc82e70365 0x12ac43580f50b22 0x1440298565032a))) (q (q (w 0x26e432809b04b2 0x219407ac6f510c5 0x14402984bf0136 0x3a04dc05105de) (w 0x9a40bd81b113ca 0x1a8c35084fb15f2 0x65617c80cb13b2 0x3c0e886151e31)) (q (w 0x13ec57c826902f6 0x32c4ec86a30d42 0x61c19441b185f2 0x2cac59b829f001e) (w 0x14c41c8267034a 0xd6c46241b38136 0x60c2ae855f0b6a 0x26641cd42e78a6e)))) (q (q (q (w 0xbbe57e86d906be 0x1aac015896703a1 0x169c29b859f0306 0x26c0ca886e86bf) (w 0x9a4140419580a6 0x118e2c181d10763 0x654029809b0361 0x4b433e419590de)) (q (w 0x1e84417818100ca 0x38843fa89b105f2 0x1ad42c886870363 0x21bc432884d10d6) (w 0x255c41781d088cb 0x27c41cd8501084e 0x14dc0c18e7709fa 0x1a1c35a81b0884f))) (q (q (w 0x21944268e9b10d6 0x19ac2458465084e 0x21bc029809b032a 0x1d412280a2832b) (w 0xb9e2d182e68363 0x32c32481090ff9 0x108a084c4ab142e 0x2aa44f983eb147a)) (q (w 0x42440681670eae 0xb9c43584ab0896 0x2134255809b00a6 0x21ba084c865032a) (w 0x3a8a0cac60705de 0x2bc211c6ab0cba 0x289405d44278a16 0x88c123823b1e86))))) (q (q (q (q (w 0x2b7c7a285b50c8e 0x27cc1f484d90782 0x1ad40b387570a3a 0x2ee25585a70c0e) (w 0x112c05d84271019 0x21340ca860705de 0x219402981090136 0x4260d2904c8177)) (q (w 0x57443280bb01e9 0x1c2c14440bb8136 0x15742af802b076a 0x3d629b85a30306) (w 0x61c3ce8ea30cf9 0x2ec036886e832b 0x37441942ef80a6 0x63c149829705fe))) (q (q (w 0x6fc12b86610cce 0x7cc1b88023050e 0xac1da85e903d2 0x168c0c1855d0abe) (w 0xf520f9c0530a6e 0x8bc4c181631d2a 0x6040ca42939fe6 0x1fd4498800f0cda)) (q (w 0x203451e85a50526 0x13dc759884d10d6 0xbbc0d981f31d36 0x26c02984f700da) (w 0x2ec00688630176 0x1b9462580ee80db 0xaf415b814881df 0x32dc2f5903703ea)))) (q (q (q (w 0x23c450e820d0c86 0xd7c511839b080e 0x169c40386e501de 0x26c029806d0c0e) (w 0x2dc414e40538176 0x2b3a029c0bb00a6 0x14c430406d848a 0x169c303821880a7)) (q (w 0x2ee1da8dac8137 0x3be07381630229 0x7341978b2f1e21 0x1b540e3829a832b) (w 0x6560ca82a50542 0x199c41941b38cc2 0x321c0878661122e 0x12ac4f18a80838f))) (q (q (w 0x3c2458d6883e7 0x8362c6802a83eb 0x2a0210cc2690a1d 0x205210fc4ab043e) (w 0xb345ef429384c6 0xa4e1498854853b 0x14a15bc9050eb1 0xa5469c42bd91de)) (q (w 0x2f5c0b382591986 0xa5646581670592 0x2134177c91910c9 0xe6a1eac2bd1072) (w 0x9946a883b50c32 0x180c15c82f912ba 0x1b54203c4d50d0e 0x1a1c71087f505fe)))))) (q (q (q (q (q (w 0x219a213c86b00a6 0x24341d28d0f0c3a 0x17b42f886d515be 0x12342e385b50c5a) (w 0x19ac28f85210942 0x21ac343844b0d6a 0x101e203805288cb 0x2434687843b016d)) (q (w 0x219c29884070daa 0x119431383210ae6 0x374233846d06ea 0x2fcc7a182c7022a) (w 0x38840b387f5084e 0x10844358869101a 0x1c1c1ea80530d0e 0x142c5d682bd0cd6))) (q (q (w 0x2b42190c84d10ca 0x22c1eb890d048a 0xdd664e86d10d9a 0x31921eac2451789) (w 0x327c4ea83dd1486 0x1ad44d8816700a6 0xef45c485c287af 0x18b425084ed147a)) (q (w 0x14c35a85210a3e 0xa1a203c86b0896 0x18c0c182c70572 0x101c3ad8b8b10ce) (w 0x28a4822875f0f7e 0x1b4c33086790bda 0x14c17f83010da2 0x21bc74a86b51362)))) (q (q (q (w 0x98484a406390d6 0x88c3fa80dd08da 0x18c7a187e5022a 0xbbc0b389b107ae) (w 0x1ad44358839101a 0xc8453580530842 0x18e4328bad057a 0x24342be817b0259)) (q (w 0x18c426412d8666 0xcc4087901880c7 0x19ac0f680630d0e 0x2e32031c50b00c6) (w 0x9865b28afd1572 0x190215ec2bd1019 0xbac1cd800f00ee 0x98453b886e85d7))) (q (q (w 0x14a177c06300a6 0xdbc0c4426184c2 0x986130886e8603 0x16b40df432180c6) (w 0xb1c2f241bf8306 0x134c49b886701a6 0x112c35a839b0ba6 0x14c13286210842)) (q (w 0x249c308841481a7 0x3c180893710ce 0x169406983bd171e 0x14c210844b0d6a) (w 0x21a40b388390c42 0xbbc15e80630642 0x1b7464f40d390ca 0xbbe131880c857b))))) (q (q (q (q (w 0x2d5c19383d30a4d 0x14c031846f0842 0xc062498fc880c7 0xc861ef87ad0715) (w 0x35c52e890f10cd 0x239c559800f0402 0xc8423680dd021a 0x21bc4b78325043a)) (q (w 0x14c21086b51072 0x21ac03182bd066e 0x11b405a8272857b 0x14e418c83dd0cd2) (w 0x2ab436e8bbd13aa 0x113205ac4210d0e 0x239c5598201121e 0x143400780dd0022))) (q (q (w 0x21bc10e8325171e 0xaf405a886b1072 0xcdc02984210d6a 0x6cc15040b580c6) (w 0x2d4031831f021e 0x34ca031c06302ba 0x11cc0c588cd157a 0x2f5c4cd40b58842)) (q (w 0x20e442681671c42 0x2d4406886b0d0e 0x2d6432806300a6 0x20e403cc07910dd) (w 0x26540d440b5816a 0x1a1c55e8d310172 0x7a40de418b8a6e 0x9c40e8817f0aba)))) (q (q (q (w 0x1854365800f1a62 0x63c2368589070e 0x108447389f701ba 0xbfc29b80530f9e) (w 0x13f40c587070bc2 0x164441c8e9b0a6e 0x18c210866b016a 0x63c55d40b580a6)) (q (w 0x3744738ab305fe 0x1084309838108da 0xdac723418b80a6 0x6a610e800f01ae) (w 0x6a40a58ea315e9 0x3c1cd80d700f6 0x35cc10e896f04ca 0x18c0c580530842))) (q (q (w 0x55a03dc0b51072 0x261402987a104ca 0x1ec031842108de 0xe1c689407b80a6) (w 0x694579846d054e 0x30b41b58ae2816b 0x178c672414b81ae 0xca41c3853d001e)) (q (w 0x2bcc05a846d065e 0x52c55e86870842 0x14c03d8063157a 0x2d603d866b03da) (w 0x2a620a5c4b70a41 0x18c21080b50702 0x71a05ac07b00a6 0x1ec03180b5063e))))))) (q (q (q (q (w 0x1ee029807b0fd6 0x170c007836b0735 0x35cc2d2826512de 0x14c03d80630842) (w 0x1940398fba816b 0x41c1f3800f081e 0x184c5c78155121a 0x184c322838108da)) (q (w 0x14c0318421016a 0x69c1c389e8816b 0x187c0bd828315f2 0x2a140b082b912de) (w 0x184c5f041078842 0x58415c8107024e 0x2d403d806300a6 0xa3c4c28442816b))) (q (q (w 0x1ec05a842108de 0x2132031c05300c6 0x1ee0318a8f01a6 0x18c2838a7904c1) (w 0x2e1455940b580f6 0x1f603e839a81a7 0x15f4143866509fa 0x10846b989b504ca)) (q (w 0x181c53e81d102f6 0x14c03185a70846 0x297203dc0b500f6 0x287c54c40b581ae) (w 0x43c19880530842 0x1ec031809b00f6 0x1ec372838480f7 0x30b2031c05300c6)))) (q (q (w 0x142c031407b9712 0x2bcc4b1800e80c7 0x11cc4a283b28137 0xab423641078842) (w 0x3cfa0aac3830346 0x3df41a1834503fe 0x2f401e418b939a 0x3c0e8842901ee)) (w 0x28c4a1808d00ea 0x93c17980870142 0x7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591665204),(6,123703179010133),(10,46732801024005),(12,66527433515093),(14,16979255381),(16,70126147137343280271925381),(18,2040039),(19,14228693133),(21,8560320698774942154901),(22,8597155632980245651604),(27,4764934151),(28,572025875844210733),(29,34088551882759),(30,42041298036617612414084138749987528840),(31,2619698896935045136423),(32,65591236260552650184065161),(35,65289927205902523059724340),(36,21104030014089462360109902238228889646),(37,855775748757307536),(38,314474553042879639991171342361),(39,1148518521367576628),(40,9408794346274111004725),(41,17114497145),(46,123709286195287),(49,17114521721),(53,2039904),(54,113811064496264),(60,138551350452277),(61,69219120722232883017269396),(62,8043739796120309964948),(64,1216014784571498502),(66,103365099962420),(67,8043717261626612711559),(71,7084121750183130882103),(73,963823652276019253),(74,17531453764976303055044633),(75,4686035980413466746912),(77,968378385771315332),(78,132506520330292),(82,136903760986196),(86,139102516093015),(87,140199410737204),(88,139103321989303),(89,1139534965237276850),(90,1031445275377049733),(91,9335083949869669654580),(92,100067571884085),(93,1135039063399112893),(95,84122639949876),(96,16711688345),(97,1148539960636350516),(98,1148554810285105371),(99,117107988783156),(101,10268876852),(103,84122639835188),(104,136903493099656),(105,14646962521644497838084),(106,10000310324),(108,131951059804241),(109,117107988668468),(116,38387896282753508818911248),(117,12214304821),(118,9445881510102604374209),(119,391848905400328209),(122,8855477612802817400884),(127,100617260679231),(130,115461003051155),(131,968391031631585332),(132,140203236188338),(133,564539045773468648962899058743),(136,118210252169351),(140,4612122914324849532960),(142,689133216293077124),(145,118761685901447),(146,14496768150),(147,138001326964788),(150,77077876446499320095637556),(151,10773348934746800275460),(155,534855083486272505822936105063),(156,1126021967399051411),(157,1008889889078911009),(159,70126220505415531740192793),(162,9408979025202901401774),(165,37480279454750158468251680),(166,596757225082654602035285229700),(167,38388006967746293205311574),(168,106115153993840),(169,1148550411231920335),(170,67103389843927640761876615),(171,981903480318443653),(174,17114341428),(176,12953559092),(181,9150598488138068787264),(185,4612194981816908029997),(189,11611185204),(192,11074052148),(193,15369281588),(195,11610923060),(196,9408924971010579005492),(197,1012757058329163568126812921888),(198,69219120722233432773116110),(200,571987392802971655),(202,5172633491494854327312983044579478),(203,72543961761470703555387444),(205,125906699345972),(213,1040455772629491847),(214,4686036000755103023157),(216,114360820310152),(218,69825297080375),(220,128103373414452),(223,8892362064610836152372),(225,1044935730005196936),(229,220455974060076),(231,16711024704),(234,270246217769164845),(236,4686035998006323879961),(238,8302016714654820139143),(239,468429891147636781),(240,38387195193890916597440534),(241,534855084593077150245509193829),(242,123709421158521),(243,31435797993665150559920133),(245,508963937866719277),(247,119860458823823),(248,8322211925),(249,8449626689443103252565),(250,5030592245946530158944267355177092),(251,594278925639649451553334632584),(253,4612190472168892981301),(255,572014334193311791),(257,30239925592079),(259,12819292332),(261,38387453335714109019439118),(262,70126147101300737210228788),(263,7047507517102942773384),(264,9335137965575863828625),(265,990909028627521670),(266,1035932929870848134),(267,4685941425712012869679),(268,1017933926738911284),(269,84023517582450822507331602),(271,563005485268770853),(272,8486529200182671515712),(274,247617327444517533175064707109),(277,277325772619590373231521382449),(286,8117436691073865973896),(287,132504104714428),(288,2555893126505803441505386650574892),(292,55531981676597),(293,139104395894977),(294,1085481871016599694),(298,9445872508949119877265),(303,314474553042879642188718202902),(305,12953264180),(306,17114554581),(307,12282388532),(308,12550823988),(309,12013690932),(314,1040449171868319797),(315,314470925711986937148620578848),(316,33539064520726),(320,103366039732276),(321,103366039601204),(322,97867541938228),(323,846774597487591476),(324,103365100077108),(326,4362559541),(329,1026875694917255192),(330,3800466164085841895449),(333,8191322751510859112615),(334,68725651234869),(340,69826370838587),(341,1121528813736173783),(343,38387859344250806676676633),(344,9335088446322269692009),(345,4686035998007196393489),(346,463922444504342535),(347,17531453733450004876558340),(348,14295408692),(349,77380587593330983593279700),(351,8560329705974398378119),(352,8449577176787116400692),(353,9372081020809457844379),(354,122060555886739),(363,2361457992901419450412),(365,4575067281746565644332),(366,106115557187636),(367,17114800321),(368,990388907281769675807300927506),(369,12685107252),(370,139100906020916),(371,8523427155094132138036),(372,2576118579078961000193125115068422),(373,65894390228328967268614289),(374,139101174472756),(375,12952436760),(376,33853944789822183766851600),(378,96768030212135),(379,139100503253044),(380,16980090932),(382,76170444067899766597582901),(384,66463874518071261215460302063141183506),(392,20937876489857849469331680205572841497),(393,51682885181459),(394,572017630178107414),(395,12953575596),(397,7121235915813681872988),(401,423386199433338905),(404,140200551833772),(405,1787959292192882713),(410,76774980764688875527520398),(412,534855082268683806469490794558),(416,4169459613796336648237),(420,1148557008704381141),(421,123709488275508),(422,5152326320672602221470503928127494),(424,1085494519158989007),(427,1315106070464995332),(428,77378373470574598805053541),(431,1085494519158964276),(432,50583239622709),(433,4561052333271556646016106291161959330040160281),(434,3320792278522472734724),(438,1085495065156059188),(442,77380661420845722727334033),(444,443777058048177936718159668127330583445529),(445,1153061708514386092),(450,1153054010859249877),(452,574474002033391397287658709164),(457,224306412503116),(458,53802659772108899043024948),(459,123709488218265),(463,3394583760066339667993),(464,4612235519711716900941),(467,2576135918400793430707230954848280),(470,77380144830940816575168676),(471,4169432590551519764557),(472,103366643712052),(475,8707908163809546305621),(476,563012082338471996),(477,4686036001857030864941),(479,468430991934496847),(481,69827377635407),(483,238718269719232517),(484,572025879065714767),(488,17181450385),(490,95117487751304),(492,932341889620869256),(493,972895731106570390),(496,1148544363515281623),(497,8560320664683168890965),(498,2576145825548512420449066393706528),(508,1139537163924217958),(512,68725986992188),(513,70126146885093315647807548),(516,123709689569425),(517,8486475169637499846793),(520,106111194366006),(526,563005484933161020),(527,14351972260597132320786),(530,4685941425715099918383),(533,14646994047942407692292),(534,38388006873149258003284014),(536,139096341798996),(540,4686036000755103006775),(542,1842040971433844782),(544,1842020078498029585),(546,20937795382504471522075606384950853676),(550,4612136408630251864068),(553,118761685459079),(554,1071983719068778662),(555,37479061866044756433608726),(556,20605326119329653072569700807524859948),(557,4685981957011966451797),(558,8389091381),(560,314470925970241356379577516064),(561,1139506374780420148),(564,544997684231725141),(576,136905372737689),(579,3542202751401538994252),(584,896276805966422054),(585,14757823148216879308818),(586,14610384289870383587374),(589,1148557009912373438),(590,103366643581068),(601,1567320846489067604),(604,3763586181239612317700),(606,1130507972356915350),(608,572019281593229374),(609,120410818969748),(610,1153060609002840252),(611,77380587588826834210062549),(614,69827377619015),(619,38387195238944507204976679),(632,562985691106353184),(637,103364361756724),(641,120411020517526),(657,118761685459092),(660,104465886666884),(662,1153060609606778932),(663,8154420244067006873733),(666,69823436044574058253271172),(670,1139548160517644462),(672,17181450428),(675,103366375276596),(680,4612154448320213196836),(681,468430990793498671),(684,314474552415622775944287592494),(685,1139534415010627648),(688,572024230469156911),(691,2292073236158125441925010654543876),(692,9297717512285738139702),(693,123315045723609250320875537),(695,3800475183379724541977),(702,12685000756),(703,125906363514932),(704,1153060604707446836),(705,139100905914420),(706,7896161332229927927872),(710,124807187562548),(711,309514329482496960372060397585),(719,1085494519158644788),(720,124805576818740),(722,14429610036),(724,972894627433701428),(733,4686017992406457950253),(738,572025878663061551),(739,626472622134718654160500687036),(740,37480832969673354212917292),(741,1139533865389334624),(743,37480722248663321169739820),(747,8560127016499953066036),(749,140203907670241),(751,1044961021926613044),(754,8412706206641659805748),(755,77380587498732847335899188),(761,15053106167432971141196),(767,314474553005990655443782287404),(768,4685981937217938071569),(769,1139528917520515124),(772,117109935161396),(775,125906027847732),(788,990910129816936500),(789,4575283472122811891761),(796,9408965510005503017137),(798,14905541230836763238432),(799,1139543212245655604),(800,96766755176583),(805,7896161326732369788982),(806,2576145825246059546052135162912793),(822,10000318516),(824,14362312789),(827,16980287540),(831,15100510272),(834,16980385985),(837,3006759),(840,4169459613798752854093),(841,12617670708),(847,68726724984883),(848,139099228020788),(849,16979746868),(850,81073589989720068),(851,563017027993190445),(853,132506655146159),(860,8117526774614708133940),(867,9335174016365934321798),(868,9408979010907908071607),(871,572025879065534511),(883,7859159749997756465204),(884,752701395616448525753357901829),(890,6510272597),(892,8560320698772324827284),(900,1751930493294796804),(902,216055242866692),(903,218254266122244),(904,118210453495984),(905,213858904293420),(906,222652312633348),(907,72543814246061062355009672),(908,224851335888900),(909,14905541237437054328885),(910,572025876515356719),(911,3252489),(912,3318025),(913,3350793),(914,3219725),(915,3318031),(917,3252503),(918,15053106176229332672544),(919,3318039),(920,3350807),(921,16980582464),(922,105014568083509),(923,106115154198660),(925,3318049),(926,117110606028852),(928,3219749),(929,3252517),(932,14905541237433698803765),(934,3252519),(935,3285287),(937,3350823),(938,216057927548972),(939,4612122914325856264217),(940,217707194990636),(942,222105241501740),(943,224854020571180),(946,3285297),(948,213861052039244),(949,216060075294796),(950,220458121805900),(952,4575080794195117850668),(954,15089995133836673368108),(956,136905372737751),(958,959379433189441681),(959,123709353566341),(960,1139540463332327612),(961,3252549),(962,8892375604550803234868),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,15052948535398095282194),(974,137999716352052),(977,3318097),(979,391851654649405462),(980,224307217989731),(981,216060880781411),(983,15053110685878018850874),(984,628937015646912955181301923987),(986,102266461061265),(987,3318109),(991,3318111),(992,140202699579596),(994,3252585),(995,2213848004917117108228),(996,1044962122311188663),(997,562985691710398512),(998,77380587633869427754893521),(999,127008962683013),(1004,55313042265361691200700503),(1005,116009483796532),(1006,562985691509088288),(1008,70126147123832480853164084),(1010,508960088569397265),(1011,1139543212379906212),(1012,3542202753600629358668),(1013,123709488275639),(1014,98532140280550389485060174),(1019,1040432127760121943),(1021,5111781310923188641579697184309395),(1023,1085494518219284663),(1024,959370085729984564),(1033,34155475169369098644045873),(1035,6174711827),(1036,10773348928149529133060),(1040,972861642084851764),(1041,279807698175818434919547650064),(1042,990910679573217332),(1043,1044961019443855493),(1044,76775645027646455489609894),(1045,98531513050719486512644174),(1046,68726725288027),(1047,77077876478042664596930735),(1048,486445941139087365),(1050,15101239449),(1101,508942496047505425),(1105,1134960438116098101),(1115,463924093772251215),(1116,4686036006802416959543),(1118,366468034729768109083302993972),(1119,69827377741886),(1120,53332421566486),(1123,21442154643463),(1124,69825297276990),(1125,4026982453),(1127,17181450423),(1128,8707908163813706997813),(1129,1071984270166614182),(1130,47832447057945),(1131,4685981958661636341798),(1132,999917327058567313),(1133,8855464076159304409142),(1134,1044961022799544372),(1135,59927410679853),(1136,123709488152729),(1137,14295408774),(1138,9224331408041292513412),(1139,34088551882774),(1141,1085493419445878836),(1142,6174728277),(1145,140203907358908),(1146,10268893316),(1147,84122774151309),(1148,1148557009912430812),(1149,119305065365528),(1150,38388006891177951707627582),(1151,2231322579063310909998977780138028),(1152,139102583955577),(1153,1157562001888608320),(1155,1148554808607285441),(1156,1148557009912299708),(1157,46733271146501),(1160,119307280056406),(1161,140204444491989),(1162,563017030140936269),(1165,106115557081140),(1166,69827377872990),(1167,4685981958111478079510),(1168,4686036006805034360880),(1169,122408425217936016747962400),(1170,69827377872958),(1171,3837386693622905561120),(1172,2576175538829759720132764454305838),(1173,314474551271816547086895587374),(1174,572024229194113079),(1175,572025878461554743),(1176,127008022601863),(1177,1148554809278431448),(1178,9335137992517187502287),(1179,126459139006569),(1180,12953534641),(1181,3691421732),(1182,9372080965826292457557),(1183,459414994439020569),(1184,116561924366471),(1186,117108257234996),(1187,9371513496330056687701),(1189,1153060608666992819),(1190,3320765255823988736044),(1191,1085487370923614353),(1192,688374454119849186072822095878),(1193,4686036006805437251688),(1194,2097345),(1196,4686036006805437218917),(1197,2535581006341135234067634657280044),(1198,9408830365177337749556),(1199,869295345074798742),(1200,69827377405997),(1202,1153060609606721710),(1203,102815344263220),(1204,9445872497403912134830),(1205,136904567333017),(1206,139102718173331),(1207,14832804046),(1208,8892375604547246407816),(1210,2576145827663652890331965334962229),(1211,4464575992127285305351),(1212,1040432131049029768),(1213,114360820310149),(1214,8560320682279046381620),(1215,8892375605649576943782),(1216,100615448576132),(1217,562985690569318417),(1219,140204713124072),(1220,9297843613625530097688),(1221,118210453495986),(1222,4685981958109330333718),(1224,69825498669118),(1225,38083524775852071021019158),(1227,16980353230),(1229,247715573369274372),(1230,4058752127208774164559),(1231,8043753310768959438996),(1233,120960574783635),(1234,572025328839942191),(1235,118207768879236),(1236,314474553042857115393817223212),(1238,16980517057),(1240,14967038078),(1243,68727664648261),(1244,117108257235078),(1245,69827377725500),(1247,9445746394417134690503),(1248,84122639843460),(1249,10268876934),(1250,118757524570245),(1251,117106310848599),(1252,2089231806845254059076751081005060),(1253,572019281391788079),(1254,35737685041184),(1255,66801047699485813583093813),(1256,14295687315),(1257,990895281846394932),(1259,1499188),(1261,130307698565256),(1262,118761551241366),(1263,61026586763311),(1264,1148544913673560247),(1269,959349193935314996),(1270,16980336855),(1271,571992890495336480),(1274,1130504121851306078),(1275,34088551882790),(1276,16980091054),(1277,7895855035226115022873),(1278,70126147029229946415054908),(1279,2576175541549400078894363406999606),(1280,572017632325853206),(1281,4612194982366663966756),(1282,2576175538829833489089161882615852),(1283,2576138397908276654113774499119148),(1284,1148531715439894580),(1285,69827377856604),(1286,571992890495377446),(1287,8412688192238989131908),(1288,2361467000100808409132),(1289,983142),(1290,436900847075991577),(1291,508960090381361169),(1292,8855464076159572877366),(1293,136904298913985),(1296,4685909891720541642807),(1299,4685909891719534927897),(1302,1843320),(1303,1121517267924459716),(1304,508960090515308561),(1305,1040453574210543748),(1306,140200014692484),(1307,252558508504491642501588156455),(1308,77380587633869427754631340),(1310,131956697178221),(1311,68725651284021),(1312,16711688304),(1315,68725986992210),(1316,5608368711287790272536),(1317,15503515702),(1319,855784546192687254),(1320,125352446664809),(1321,572024226576769071),(1322,38388006967746843095261249),(1323,314470321470447071964445335577),(1324,132506655170733),(1325,58337607344201802940522545),(1326,8449599695888791535749),(1327,15053115174631689027616),(1329,9298113876332685008950),(1330,563017031214735452),(1331,116556621946973),(1332,106115624304785),(1334,1153060607593291964),(1335,463924093772226582),(1336,572013781216280623),(1337,4685968442362645880865),(1338,68723839262773),(1343,68726725247027),(1346,117110941712436),(1347,114360954527880),(1348,572024230469492830),(1352,4685756755037546512428),(1353,16980582641),(1355,1031446924644491461),(1357,1139542655241158743),(1358,4686031508153813434415),(1359,106115490046128),(1360,55313042229327946379411543),(1361,314473948469262345536983933006),(1362,572025879736918108),(1363,508960090381033489),(1364,563003286044188704),(1365,136904768675864),(1367,68723436609589),(1368,314473646348514927369418973228),(1369,30240126844950),(1370,140754200305877),(1371,1085494516071661704),(1374,139103053717710),(1375,1144053407936053374),(1376,166643082891173894),(1377,972895731106103391),(1378,136904768676053),(1379,136904768675993),(1380,16712081633),(1381,14496768148),(1382,38388006967746843095203917),(1385,68725651243061),(1386,968374537145385126),(1388,549493036447866899),(1389,633902377916805766566206816407),(1390,563017031214342189),(1394,96216999362696),(1395,14631403599),(1396,70126220505421030774784055),(1397,572019281996062758),(1398,508960088569380881),(1400,8191327264457006440598),(1402,12953559214),(1403,990910129817362565),(1405,495453140528439334),(1407,2039910),(1408,1144046262788087982),(1409,38387490413869084560539692),(1410,8486515701484524347494),(1411,436884902009765913),(1412,90170222338100),(1414,37936842579973),(1415,69517920663847982378786902),(1417,436896996973273113),(1418,123708011634800),(1420,136904567349401),(1421,9187050574587093590103),(1423,936854835097075848),(1425,1121520017039097982),(1426,127005875388591),(1427,1148544911525994674),(1428,1139531663682142356),(1429,118209782268051),(1430,1044962122310688903),(1432,1153060608063275196),(1433,136903627317395),(1435,118209782014004),(1436,851250156950921317),(1437,9187478466036428349572),(1438,140750440882237),(1441,1040450275608510599),(1442,1148557009912316124),(1443,1139528365683712054),(1445,55313890842610679671480414),(1446,3557064723),(1447,1153027620231151761),(1448,122058073038998),(1450,544992186539229222),(1452,16175079617),(1454,140754602934465),(1455,139101174472878),(1462,1139528367697559616),(1469,3136320334185749331972),(1470,4612235519711112765517),(1471,46733808074805),(1472,140754200223957),(1473,1121518367771648213),(1474,1787959290313760772),(1475,106114683756605),(1476,1031444175731146949),(1477,1837530776884428881),(1479,999917328870793351),(1480,1130522268155822230),(1483,3173083187703512612868),(1484,37480722248671019093557292),(1486,4169432591651031146543),(1487,34088551653395),(1488,572010485097603104),(1494,131956831363177),(1495,999917327528108167),(1499,572019281996062790),(1500,34155991781788153232621605),(1501,69822679752751),(1505,37783101318059662709833774),(1507,118761685459080),(1508,508960089911697440),(1509,10268893333),(1512,572025879736918076),(1514,4648867771589467684908),(1515,247727118711201797),(1516,88859885128365020432351286),(1523,69825296998447),(1524,37480832969669508069965873),(1525,68726255427661),(1531,999899734268543126),(1532,563000535318634528),(1533,563007134804648013),(1535,1004420927289540672),(1536,468430992672219143),(1540,3837386691975785865248),(1543,1135029716073300092),(1545,486445941273698372),(1549,999899734134145166),(1550,468429892825489444),(1551,787368252881775604444546121774),(1554,69825297129531),(1557,468430992873545735),(1558,990910129817288852),(1560,572024229395554336),(1561,572025876515348512),(1562,4501496501875354517541),(1563,108312969494662),(1564,50583239319571),(1571,572024229395554366),(1576,1085494518219399313),(1579,68725181653069),(1581,33853944789827131569438764),(1585,4648863265240792809516),(1587,314465183056012789434441646124),(1594,8412688192243149996164),(1597,17181909221),(1598,1824027674583752780),(1599,1783495277937418316),(1601,1004420928631717972),(1604,77078356174462170833584300),(1607,563003284902903825),(1612,3984965149814424215629),(1616,1148557009912176828),(1620,1085487370991141009),(1626,549493036985049138),(1627,16174760113),(1633,463906499438460975),(1635,2089231806845254059076751080964100),(1636,468430992672694351),(1637,80274080768134),(1639,9799082121),(1640,292766964148076561),(1641,104465887019183),(1651,4686035998007666155573),(1653,572025879736934494),(1656,140204444491992),(1663,140204444491929),(1666,139104932790465),(1671,9335178527112722612397),(1677,136905372770430),(1678,84122707042437),(1681,140204712829121),(1683,1139547609352544449),(1684,572019281391935567),(1685,508966138433806372),(1686,563003285842878496),(1687,6376087637),(1689,990910679573217413),(1691,139104932864213),(1692,53330676228118),(1694,1153061708514443439),(1706,3689610048812018343940),(1707,140203236122769),(1709,5111761501465224958596606862622853),(1710,139100905013300),(1714,4612122903329531928601),(1720,628946084066479763374172848263),(1721,1040453574143393927),(1724,9335137996365948010660),(1725,4686035998007800373303),(1727,508960090515251217),(1730,106115489988780),(1731,1153060607593439420),(1736,572025879736934462),(1740,4169459613796068098093),(1742,571992890830938160),(1747,571992890495377430),(1748,4685864843627626668057),(1750,1135039063399170237),(1751,999919528296767623),(1753,1085480221950484616),(1758,1067415241073754160),(1759,69825095983126),(1761,140204713124056),(1766,1139548160517439581),(1769,31133160660864922755940356),(1771,423386197419933718),(1772,140204712886465),(1773,1144046262788145329),(1774,10268852361),(1775,132506654728328),(1777,1837528577726980174),(1780,88859885128367218314625030),(1781,127008962560183),(1787,9445872513898734149806),(1788,84122707067026),(1794,563000534513369133),(1797,936828446482432135),(1799,1139534415213011077),(1801,12282355862),(1803,110621398472192531379150926),(1811,125358017388679),(1812,17114800369),(1814,140204444491991),(1825,131957302001805),(1826,279803768650400330518922051588),(1830,14905478154053365456928),(1833,999903583162998919),(1840,139104395829441),(1846,55528894382085),(1849,17181909233),(1851,1139538264443338925),(1852,33539064520742),(1853,47832447000584),(1866,508942495712141344),(1869,131956697145449),(1879,1153054010859307213),(1880,508963937866604583),(1883,563017029805154349),(1884,292766964148019217),(1886,4685981960860726730799),(1889,572019281995980887),(1890,38386900045993434027507756),(1891,4027015221),(1894,53332622811168),(1895,139104932995288),(1897,16711983320),(1899,3763342978061292322820),(1905,130857387729079),(1906,7084121750184204754999),(1907,680113367083835445),(1911,139104932864215),(1915,572013781216305199),(1919,3542193746401240399948),(1921,314474552341826793549437788213),(1922,4686022496006420889679),(1925,13503521126143398363185),(1926,100617327837351),(1929,391847256133115929),(1931,129757876101284),(1942,4685909891719199383577),(1943,572008833883758630),(1944,69826370822199),(1946,118759537975432),(1949,118207768854664),(1951,1842007985816510510),(1952,563003285440045109),(1953,436884902143983641),(1957,69827377856572),(1958,4686036006804967137335),(1961,118210453495974),(1963,34156176249234388490338350),(1967,572024229798355023),(1970,68726725271643),(1972,1842020078028251140),(1976,140204511453359),(1979,3763397025106856566790),(1980,37480869840641306955325488),(1982,1819524072808636460),(1986,990900232534524037),(1988,554003234286264358),(1990,240189082819664412155060797484),(1991,468430992672546863),(1995,1139531663681945745),(1996,508963938873499696),(1997,508942496181723153),(2000,572025877991931983),(2002,508960090515693600),(2011,15101305038),(2019,136904768757886),(2021,572024230267854903),(2024,4686022496006420889647),(2030,55529699713069),(2031,68726725025845),(2033,140754200338648),(2035,508960090515578897),(2043,441397847553171511),(2054,860257356205662311),(2058,7305658333200229924999),(2059,69825297096763),(2065,16980353120),(2069,1010193228048634083570570797104),(2080,106115624304689),(2083,8560325178182092259462),(2085,990909028627521669),(2089,140202833617079),(2094,140200014872726),(2097,999912929481638033),(2098,37782363340203724858834988),(2103,563009333223759925),(2105,20937105661722705870220209271324483606),(2108,33853944789819433645621292),(2109,1819489987679658030),(2116,1139541013222342862),(2135,124807321936022),(2136,4686036006804967399511),(2138,9371981942711529709673),(2149,72846340961463739788607638),(2152,4575080794195117850661),(2153,4575080795294830805029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23625589ed10dd 0x1bfc1e841a98a42 0x19ac13b884d13da 0x21ac03188710a22) (w 0x6cc046851c8367 0x2f241cd81a901b2 0x1cd441c408d90d6 0x2440aa815f00aa)) (q (w 0x3cec064800f0706 0x3f41628ddd0252 0x148428f84a109b2 0x6c418b906280ab) (w 0x136413b884d01fa 0x246034806310e2 0x21bc31e803d1099 0x24428e84a10956))) (q (q (w 0x1541f480d900d2 0x2341cc83bd0f1e 0x21c45d0886b1792 0xf6430880d00c6) (w 0x21345c28af11071 0x122c26c827718fe 0x21c4288866b0226 0x15606e886b00c6)) (q (w 0x1545188e450a3d 0x2e8408d80150066 0x21c443581151792 0xf402ac06310c2) (w 0x23618e8110807b 0x39e479885ef0331 0x232c0f582d90392 0x270c018808d1072)))) (q (q (q (w 0x12ac1628ddd1e76 0x1d3426c85210942 0x213463e877318fe 0x18c438839d04ee) (w 0x1a403b8b1e8063 0x213401883e901b2 0x21c4435839d04ee 0x18f4426403180c6)) (q (w 0x1dc3c780a3049e 0xfa406c83eb00d2 0x20345d080310a3e 0x2184438886b00aa) (w 0xc601e839d00c6 0xd1201ec1030241 0x1e3c6338f7d17ce 0x24ec86888ca80ab))) (q (q (w 0x30cc15980e880ef 0x36cc0f780a08123 0x3a637982548147 0x62c1238ab710d1) (w 0x3f426c8b5117ee 0x41ea094c06310e2 0xc1c1a283431776 0x26b442681291072)) (q (w 0xb144378c7d1bba 0x297c25084ab0952 0x18c43884d90a42 0x10a405e810482ab) (w 0x86a05ec1291bba 0x2f441c8259060e 0x31fc63e83930e56 0x21c4271880d0896))))) (q (q (q (q (w 0x94c05140bd80c6 0xfcc4a787f4820b 0x46443789ed017a 0x144c40b83e91742) (w 0x18c438880d02aa 0xa74529894c817b 0x20e433d803918ae 0x9444d6871110de)) (q (w 0x55428980bd109a 0x18c4388ba109c6 0xb3c1a340bd901a 0x147c76680550456) (w 0x94c6d94055984a 0xfb41cd87f500d2 0x21344f68055077a 0x1474255886f135a))) (q (q (w 0x188440680bd0a3e 0x2f603188711742 0xd9c0a883631099 0x37c3c184351072) (w 0x1c6463f8c7d16f6 0x148452f84a90e46 0xe7a08cc87109c6 0x21c427181190a26)) (q (w 0x4143fa4119822a 0x188402a83ed13da 0x18c438851f07d2 0x266c1f6879280ab) (w 0x21340a888390656 0x3b3428f886f00aa 0x5401981191552 0x2f408a811b00ae)))) (q (q (q (w 0x18c43088711742 0x28a018c0310c42 0x1561298db31952 0xb1c19f8dbd0d65) (w 0x4441968df68147 0x34744e0803c817b 0x32401e410580d2 0xa841378ddd001e)) (q (w 0x410431940c98222 0xc344ef86c28223 0x257a094c0770233 0x5561218237021e) (w 0x3f408289f50179 0x146428a80a301d6 0x154382886b0942 0x21c4673886f13da))) (q (q (w 0xcdc0b487f500d2 0x28e288866b00c6 0x414103808307a9 0x2f603480fd0192) (w 0xd84398833f2055 0x2644260821b086e 0x2f441c8259060e 0x15443580a3102e)) (q (w 0x1fd4437806913da 0x2034225816919ce 0x322051c06310e2 0x203408180bd863a) (w 0x41601880a3109a 0x145425581b50251 0x57e03188710253 0x44617f86bb0221)))))) (q (q (q (q (q (w 0x1ca421b8b0d0e19 0x205c12c803b0436 0xbcc5e1886e8317 0x44635d81110c5a) (w 0x32dc79d813d069d 0x4440998ddd10d6 0xc34185815b0262 0x137407e818b05fe)) (q (w 0x112c26c851709c6 0x57c426806310e2 0x3cea088c80d0146 0x93c05080831386) (w 0xfa442680d900d2 0x26b418d886e8143 0x44428d80a104a2 0x2134082883902be))) (q (q (w 0x18c438880d0146 0x17bc76b40a18062 0x1dc0718e791e62 0x3a2051c25908ae) (w 0x26a44378211062e 0x299422640e990d6 0x2c3452980e90146 0x205c21984370ca2)) (q (w 0x24ec0ed816f0252 0x93c38888391196 0x594438884d0fea 0xc403180a102ce) (w 0x18c438403190c2 0xf40d189c28143 0x10a43d8403d8386 0xcb40308ddd1386)))) (q (q (q (w 0x3f441c80c9007a 0xcdc018859100c6 0x2f4426403d901a 0xf440688390206) (w 0x10d42a58224807b 0x2e5c20c80a9169a 0x45408d8033002a 0xf4225803102ce)) (q (w 0xf60d28f52802b 0x94438840a3975a 0x5441c884d0146 0x2cc41a640158062) (w 0x19ac3828bad10de 0x35e2051c59100c6 0x24dc43785d10f02 0x145453940a98b22))) (q (q (w 0x3ddc5dd8205068a 0xb2405180a90aca 0x232c0b781db058e 0xec0c5893b0942) (w 0x2841838ce7141a 0x5401885110896 0x27bc43840a3866e 0x5bc02b81c50446)) (q (w 0x28c0b3827d0236 0x964018859100c6 0x2a642680a3802a 0x20a40e881330095) (w 0x361418b824f046e 0x12e29b82f31cee 0x12ac4dd8b3d0315 0x3f4025886f0dfe))))) (q (q (q (q (w 0x19ac4068bad1d36 0x164428880630896 0x26ec5c3818a8097 0x9444d6886f0956) (w 0x112c05080a90096 0x1dc2025c0150062 0x12ac32881b514a6 0x2f5c21b84350a2a)) (q (w 0x96413e81db161a 0x14ec25c40a99196 0x2f65d68e9b0aca 0x1cfc4d4870908ad) (w 0x96413e81db06ae 0x32605e86211196 0x37420983db0735 0x115c21a8e6113da))) (q (q (w 0x87c2a5884d10de 0x21c405480bd0192 0x44c465827d0916 0x18c33580a30096) (w 0x5412c80310a22 0xaa43b8401590c2 0x9342848c1a8063 0x12e08784050116)) (q (w 0x22e13d90d304f9 0x171c0ca85e30f81 0x1a1c15281a5028a 0x417417d905d039a) (w 0x3c32051c6c908be 0x2a615082a503a6 0x1ac44a685e315cd 0x6740e889f903a6)))) (q (q (q (w 0xa84152866104da 0x2f617f83030612 0x11e45998ddd1e69 0x2d140518dc28193) (w 0xcdc250886d10e2 0x9dc36140a38a22 0x21b401288690bde 0x1b0a074c1670952)) (q (w 0x416146834312ea 0x2f2074c0e90145 0x1284074810f13da 0x28e05184a90946) (w 0x28c43680c91019 0x11e45e340a390d6 0x26c45a240bd80d2 0x326250886d10e2))) (q (q (w 0x12a425182770209 0x4162718fa481d3 0x128c082878f0c79 0x3a2088c1670952) (w 0x2f43fa40e9860e 0x20e40748169101a 0x28c064811110da 0x198435840a390d6)) (q (w 0x28c549886c817b 0x94c02582ea8147 0x294337404b93a2 0x28c22586eb0b62) (w 0x28c43040c990da 0xed447c88708147 0x3a43e0887081d3 0x219a074cb83145e))))))) (q (q (q (q (q (q (w 0xda4086886903c6 0x2b12088c471004a 0x4441b981298b5e 0x34cc363886b01d2) (w 0x28c2108a2f08e2 0x28e250886d0192 0x144428587031701 0x299c2508b83066e)) (q (w 0x28c43780a310da 0x3a62d88ac48193 0x2a617f80a91ef9 0x32443680e910c1) (w 0x81c52740c98956 0x28c064886e8223 0x3263bc88648147 0x4f61838ee70671))) (q (q (w 0x333c007802903ed 0x3e5c0a486410262 0x1d412282fb039a 0x39dc0ce81108053) (w 0x1aa03ad0af054a 0x1bc41c240a38146 0x28e051886c8263 0x13e475789350735)) (q (w 0x77466541458de2 0x3abc1cd414987b2 0x21720a9c1530dca 0x73a0adc8530956) (w 0x62e051815f8c42 0x29b20cac15b109d 0x112c05241a985e6 0x1bbc25081a88367)))) (q (q (q (w 0x21ba0d4c0a3109a 0x94435886919d6 0x6a42508b8309b2 0x12ac43d418b8316) (w 0x262440741c3915a 0x71402f8214838f 0xb1c0b78a69037a 0x77612788cb1276)) (q (w 0x18ca0f4ca6710dd 0x7a443241eb8452 0x2d120c5c1a90316 0x21c20d4c85f17fe) (w 0x28c25081a91bb2 0x6545ff8b828353 0x24f444041e98942 0x7be483887083db))) (q (q (w 0x8060f68c8316b9 0x8042558c0f16b9 0x7a40f781ed0dc6 0x21940c580a30352) (w 0x238c52e800e8317 0x3c7c28c2c8353 0x2d7c68741e991c6 0x1984136819d03a2)) (q (w 0xc74087898b054a 0x7c0118c2c83db 0x2d7c08880bd13b6 0x26c0d2819d0b66) (w 0x43c4c5808d054a 0x62c436401f863a 0x14dc15f81a8811b 0x1f3c007409b8b46))))) (q (q (q (q (w 0x8f2088c4211ae6 0x196825807100ca 0xe040078ddb104d 0x1f2415f8b2b0b12) (w 0x62e2d18537034a 0x21b20f7c5f71409 0x213404682019436 0x3ac4105408d8146)) (q (w 0x7a051c30d0406 0x2e7447f401f83da 0x5560aa871083db 0x1252101c9230a39) (w 0x38c2b34205859a 0x25a2105c3071b4e 0xbac108c23913f2 0x27b401488d90a12))) (q (q (w 0x30e4078402989aa 0x45431e80330e5e 0x12a10ac1670236 0xe04844404b93da) (w 0x87627c88d88437 0x133c09886f10575 0x114c4dc85228263 0x140c55e818c843f)) (q (w 0x27120c6c42107b6 0x49407b89a71bba 0x27e424e81d081ef 0x5f40fb422595ca) (w 0x2b9411289f9048a 0x1bbc2a041f780e2 0x6cc436422585e6 0x85632682148367)))) (q (q (q (w 0x94225880d10d2 0x21b404681b310d6 0x2e7c1468cc68367 0x6cc432422984b2) (w 0x1ccc438886d08ea 0x55442141b390da 0x5940ee87f48457 0xb3416a875d0406)) (q (w 0x55441c88cb1dee 0x21bc0a788670b5e 0x112c4068869109a 0x21ac012847110c2) (w 0x21ba0eec86d011a 0x6cc04681dd147e 0x21c4436847510ca 0x7763718c7a8367))) (q (q (w 0x2a9c4d883750fe9 0x1a1c36b886b0d6a 0x21b40d98025011a 0xb1c2a04203901a) (w 0x21bc7a0884d15a6 0x3d0442686e310c2 0x234430820310de 0x21940d9886d08e2)) (q (w 0x6320d9c86d08ea 0x3b20c6c6c7021a 0x21a2076c0250dc6 0x21344358025027a) (w 0x78a101c86d1a4e 0x21a47698867021e 0x63443341e3804a 0x78c41c82030b26)))))) (q (q (q (q (q (w 0x21b4435802510d2 0x341410a884c831b 0x234225818d10c2 0x94434880d0366) (w 0x219a0c6c86b10da 0x634437814f1da6 0x21a40d9844b10e2 0x53e435886d004a)) (q (w 0x21bc51f80ed1099 0x6cc046814f1b86 0x1ac43640ed90da 0x164c09e406b81da) (w 0x20e4081813681db 0x213423c887101da 0x2c6443385930182 0x3b6012886910d6))) (q (q (w 0x370c4378a3d20dd 0x23458c884d01da 0x1ac43680c108f2 0x3c08083da80d7) (w 0x31f45c58acc811b 0x57c03540ed89ba 0x228c430410190da 0x21b406480e91526)) (q (w 0xb0a035c10100d6 0x185c1c440b98172 0x6944148589039a 0x41ca064c5370b46) (w 0x304a074c0e704b2 0x20c41b241018b6e 0x331a080c5b70202 0x9940a9410395b2)))) (q (q (q (w 0x69486541378992 0x53e256841c827b 0x33407d89d11bf1 0xbc1b5840c81f7) (w 0x25ec039817d07b2 0x25042b1402f848a 0x25c40bf85d5035e 0xeb40a640738b5a)) (q (w 0x157412185e8829b 0x1ac4314153838a 0x2134060880c82fb 0x229c11288568183) (w 0x19e4544417f804a 0xbcc26a86ef0d5e 0x218c432886f09c2 0x6344818954831b))) (q (q (w 0x1ac436884d02fe 0x21fc112884e82ff 0x21b443181f102fe 0x894456417f80d6) (w 0x5fe436817f10b2 0x247a095cddd0255 0x1b0c17f807501ba 0x3cb441c84e10bde)) (q (w 0x13842c98aa080eb 0x219c2d78074831b 0x21947968839031a 0x1f3404f407595fe) (w 0x126c10880891c86 0x2bb41a187f505fe 0x242447c8965058e 0x135443886870dae))))) (q (q (q (q (w 0x1ac436886300ea 0x1d6432817f02ce 0x35c038802f05f9 0x1d603a886e805f) (w 0x4aa044c6810f1d 0x23ec406896d019a 0x1ac03a886303e2 0x33423f8aca813f)) (q (w 0x21b403a809f103a 0x27e0f8886080eb 0x1d4035812b90c6 0x334565407590d6) (w 0x1bb47f184c682ff 0x1d4436886f08f6 0x1ac43181f110c2 0xdbc0108d5a80eb))) (q (q (w 0x1cda010c0d7030a 0x333c297418d93a2 0x374a032c24f00ca 0x39c51383c71182) (w 0x6be270831304b2 0x1964e880650319 0x5f450990b110c9 0xb7c43841b380ea)) (q (w 0x6ce43681b3109a 0x28d20f1c2d11c99 0x12844fe42039302 0x86010818506de) (w 0x1a5408088670b5e 0x844334101885e 0x80c08085910b26 0x1e3c0f1883913a2)))) (q (q (q (w 0x1d4168869510da 0x21c426f84db02ce 0xee40be8a1309c2 0x8603a81b305a2) (w 0x27441018ccf005d 0x147425080750d2a 0x33ac4388a751072 0x845768a130fea)) (q (w 0x59c03a82d1066e 0x8643588650366 0xbe010842f11f5 0xbc080c17f1019) (w 0x1bec55a40218042 0x21b4010884d005f 0x3d34489888a830b 0x21b4012806b110e))) (q (q (w 0x22a20f1c0750042 0x80e01289331b52 0x11ec1018f4d1645 0x21b401081e30992) (w 0xfa0f1c075030a 0x364457583090606 0x219c4388173176e 0x78c57f8ed319e2)) (q (w 0x21b4010847b00ea 0x20d44064173830a 0x21ac0108173030b 0x847a088608043) (w 0x21ac43280750366 0x295c6eb4021945a 0x8203ac4e11402 0x820afc86d02be)))))))) (q (q (q (q (q (q (q (w 0x20e20b9c86d1ce6 0x5cc375886f012e 0x25e0af886d0042 0x25c0b38da9107d) (w 0x840b986f702be 0x1b7c438886d02fa 0x25e010886d02e6 0x840b986eb10dd)) (q (w 0x4447241b390da 0x2a415087150cc2 0x34e406e80e101ca 0x6cc6b282ff012e) (w 0x3d04430817d02be 0x1bdc432815f0366 0x21c4010886d02e6 0x8443681730dbe))) (q (q (w 0x218469b8864812f 0x2032054c1f110de 0x23ec0804173812e 0x24a04bc861012e) (w 0x21940af809700d6 0x8443681730902 0x1ec0d581a88043 0x39dc26a8b291346)) (q (w 0x1ae26185370b46 0xc5c2698b4f00fd 0x2e437c81470286 0x19ac210806b0dfe) (w 0x14dc3e785a30042 0x7240cc8e7880d7 0x1dbc38682d90e96 0x76c22b870901be)))) (q (q (q (w 0x1d647bb80d280f7 0x9644ef80a280ff 0x1294782878e8127 0x2a942db875d095a) (w 0x28da04bc67b059a 0xc1c50689ef1776 0x75c6cc40a382ce 0x34e0768cea8173)) (q (w 0x37e2fa84e30d79 0xa2064c18b0191 0x124414d402993a2 0x2d2c15284d9031e) (w 0x17bc18e898b021e 0x4061fc88a681db 0x50e4448d2310a1 0x38143ac8bd50855))) (q (q (w 0x23220a3c259053a 0x10dc19d833f1ef2 0x23420afcb7f086a 0x14dc2d18deb0436) (w 0x5f65eb820a82e7 0x21420c5ce0b11c5 0x117415b41a98d0a 0x6ce2ad887e8357)) (q (w 0x78e7638d5504fd 0xfe2b9803f0ae9 0xfa0d4c1a91111 0x9043e582270c4a) (w 0x9b449c42038cae 0x82e18e829f069e 0x36444b085531421 0x1a7c13d421188ba))))) (q (q (q (q (w 0xcc47298212842b 0x14d210dc4c909fe 0x11bc2108e0f12da 0x9066b9800e847b) (w 0xbf45fb80711301 0x355c66784090362 0x27b40a241b189fe 0x22a40318886828b)) (q (w 0x20f4031884a848b 0x27b417d807c849b 0x22d4031888880fb 0x124c1c88e16849f) (w 0x8ac42b42538f2a 0x1bf41c2422b910e 0xc247a14255909a 0x330c4e441ff83fe))) (q (q (w 0x2d1c424426184b2 0xb5446f821484db 0x197415f800e84e3 0x274403e853d01ae) (w 0x7546ce407d839a 0x1dc446540d7859e 0x2e2c4c88a11039b 0x31f46bf82310c6a)) (q (w 0x1d8c3af875d0b9e 0x378c55341d58eaa 0x9ce41186c30c5a 0x3b8c13bc03d1109) (w 0xa6e2f6828f9072 0x232c508822b04e6 0x7541c683f10ee2 0x1e447fb41d58ebe)))) (q (q (q (w 0x1d4428a87ab086e 0x6645eb8b0d0e96 0x2e7c4fb803b1dae 0x6d418588cb09ba) (w 0xc414d822a84e7 0x7560ea82731d8e 0xa6e44680b1113d 0xfbc4a68681183d)) (q (w 0x173c316862f0462 0xa763aa87770ec6 0xa9618784e90d85 0x3b8c45380b1111d) (w 0xa92058c8390536 0x17b414e838d071e 0x1f0c3bb81cd0162 0x7360ea875f0eaa))) (q (q (w 0x196c27484170925 0x1d443a787ab0f7e 0x27dc01d81990e96 0xc2c79883cb173e) (w 0xa76341825b036a 0x2c42f682a904f5 0x7540e6825b053a 0x18bc1f88b98839b)) (q (w 0x2eec049868109c6 0x4662fb8a530232 0x9da0eacee310cd 0xa3c58088391bd6) (w 0x1ad431081190456 0x1fa208cc1cd03f2 0x24c3178f990746 0xf1a049c5f71776)))))) (q (q (q (q (q (w 0x37ac14d427781e2 0x2c430d8b011072 0x269434086c30126 0x7e42fb8119153a) (w 0x2c635a8621039a 0x39b4045803b00f5 0x46612c893b1196 0x7367ab8b8b0c69)) (q (w 0x153c11883a5154d 0x1d7c4a68f57039a 0x26420e6c7550ec6 0x9ec32b81cd061e) (w 0x7363aa87710eee 0x2ac0a582490cb5 0xcc02d80f107ee 0x52e73681150236))) (q (q (w 0x14055805b022d 0x10dc147c65b0f2e 0x8c431a854d0a86 0x52c0b285150a2e) (w 0x1db438f872b0ec2 0x9f473687930ed2 0x15c4bc88388297 0x1514147429b8236)) (q (w 0x1c8403783ab06ba 0x1d8c3b387650e4a 0xa6c0b285150462 0xfc42dc86350446) (w 0x405c0b789910296 0x9ec13e808b0456 0x73412d86831cda 0x1be2fa80b10232)))) (q (q (q (w 0x194c12d80df0399 0x464037803104f6 0x189404c406f8162 0xcc08d408b8c46) (w 0x73661a827c8297 0x82a0a5c14b0229 0x6a4441422b834a 0x2c408c84108353)) (q (w 0x6cc43a406f80de 0x7ae1fb81ea8367 0x194c3b982d904f5 0x13042b089910f1e) (w 0x145c0f342318392 0x39b432986570d7a 0x46c0a5805a83cf 0x16e63f85170e3e))) (q (q (w 0x1a0413d87751715 0x79c02d86bd0ca6 0x72411881fd0c66 0x16e2fb81eb0d22) (w 0x15a455e801f1071 0x18b42a684350366 0x8433583bd0782 0x18b200fc1a90c42)) (q (w 0x1fa20d4c5b91932 0x6a4058827d003e 0x194434086c30126 0x2a744d286530c9e) (w 0x2c403785f700b6 0x14c0318142803f 0x213400f802110e2 0x28c41fb8460803f))))) (q (q (q (q (w 0x52c4a8405b845e 0x1fd2037c1150236 0x21bc43088390052 0x1cbc02d806e8053) (w 0x59c157863d0e42 0x28dc50640938042 0x75441c40b1860e 0xfd424b878e8287)) (q (w 0x73412486350966 0x29c35d86b70cb6 0x8bc7cd825d0156 0x1cbc390806f01e2) (w 0x50c0a581150bea 0x2192053c5ed10d2 0x6a64308839047a 0x9fa0d9c56910c6))) (q (q (w 0x1b0419d833d1772 0x1e3c1fd84870d02 0x6cc0af8249075e 0x17d405381630286) (w 0x222053c8690bda 0x4bc2dc81cd07de 0x974055862f0c66 0x1bc078822f00b2)) (q (w 0x46c08a872f0e42 0x1162044c7430296 0x34bc274838d0782 0xcfc1b040ab8366) (w 0x34bc3c784b51f32 0x2ac0d98249075e 0x2c4053808914e6 0x1d643d287b90f86)))) (q (q (q (w 0x21a4146875f0eba 0xa3404a40898126 0xd24441409382ce 0x24c438805300c6) (w 0x1ba049c021048a 0x1cbc3908c630fca 0x221204ac1670eba 0x252053c8a100c6)) (q (w 0xc13b4095851a 0x10bc02888708157 0x254058c1b300a3 0x93c0498245066e) (w 0x2a8a044c0210112 0x18cc7cc85611e86 0x3af42fb89cb0612 0x18c4e74093844e))) (q (q (w 0x252c358870500a6 0x69425e82a70b6a 0xb1c12680dd0c5e 0x3a5408a82ff0412) (w 0x14440b38f43160e 0xcdc01086210cd6 0x1ebc1704095844e 0x1c3cf83fb0722)) (q (w 0x39b42a18b850e32 0x12d2003c3a304b2 0x10d421b87b3082e 0x39b42a68007170a) (w 0x16d41d18f17014e 0x3e6c317863302de 0x239c01d8b9f1276 0x72412c830513be))))))) (q (q (q (q (q (q (w 0x841278095044e 0x25419b80b0800f 0x9140108007049e 0x8400f80890126) (w 0x4641398076800f 0x5d44d68854803f 0x1f9c00f819100f6 0x96449d88cb02de)) (q (w 0x7e003886910d6 0x1de42687ff1071 0x1dc42881511079 0x21a4010886b003e) (w 0x219200fc86f000e 0x21bc03dc84d0d0a 0x218a00fc01f0113 0x8400f80938142))) (q (q (w 0x4f42ec807c803f 0x20e4525897f021e 0x169c010886f002a 0x21ac434886300fb) (w 0x51204ac021055e 0x21ac43788652046 0x7c003809510c6 0x218c0508020800f)) (q (w 0xe1c6b84007800e 0x13544d181e90222 0x54528853705e6 0x18840318591109a) (w 0x5200fc86f0042 0x84426886f0496 0x21a4003801f10d6 0x20e44e8809a803f)))) (q (q (q (w 0x256010817d14a2 0x26e05182c91195 0x1f426a809510d5 0x59c010886f002a) (w 0x21a4003801f0136 0xec146834c803f 0x4ba03ec307141a 0x95c3a1800f0022)) (q (w 0x1a2405987590272 0xa340b981f909de 0x292c0d482bf1052 0x294429b807d1072) (w 0x18c2c886210b32 0x2194342884d2046 0x514435407d8042 0x21bc432902300fa))) (q (q (w 0x21c40038869003e 0x1e431802100c6 0x112c00fc2750201 0x232a003c021000e) (w 0x213203ec93b03b6 0x3a04ac839007a 0x9bc00a84d115ee 0x142415388650736)) (q (w 0x43c103821d13da 0x3ae43fa893111b2 0x840e98095059e 0x21a403e8a4b1072) (w 0x8400f886f000e 0x232c05c8030800f 0x7e12c82170bde 0xac400f824b10d5))))) (q (q (q (q (w 0x7e0108565109a 0x7c41c80ed02a1 0x5403182b110e2 0x842b28863109a) (w 0x7c4218401f800e 0x98200fc021003e 0x369c06b83430592 0x59c5eb8871060e)) (q (w 0xa2018c02100c6 0x18842cb870500b6 0x59c19b85110cd6 0x1c00f803100c6) (w 0xde2014c42f0042 0x97409785331812 0x1d3403780f100b2 0x1c84397878b0e86))) (q (q (w 0x46c0a5875d0eb2 0x8414689cd022a 0xc422581ff02ce 0x9ec16380bc80b7) (w 0x2e5c4b8825d15aa 0x1fd400780590346 0x12c4e885d1016a 0x20e4435893709aa)) (q (w 0x15c2c8844b0042 0x16c08a811b0066 0xa401881670aca 0x8400a8007003e) (w 0x7e010806310e2 0x7c09589010041 0xa60298abe803f 0x8401b897716a9)))) (q (q (q (w 0x1a0465a892c8063 0x15b41ff83ab0726 0xce50682590bf2 0x281c361864f1339) (w 0x2f5a025c3071f96 0x17bc2e4803302c6 0x39b400b84b30096 0x1c543d187b7161a)) (q (w 0xec146907b1e7e 0x24ec4658217173e 0x112c12c830701ae 0x17e41be403380f6) (w 0x195c01dc03f1bd2 0xc00080f1078e 0x1d2c3ae878b0e5e 0x15da01fc28d0eaa))) (q (q (w 0x16e01b8c01118e 0x4bc32b825d0e2a 0x1d74389873f007e 0x1a9408b403f851a) (w 0x9740b8805b172e 0x58c13d827f0cae 0xfe01f89cd059e 0x1d2c3ae878b0075)) (q (w 0xcc01f403b8eaa 0x2d5202dc07b0896 0x30ac01b8117006a 0x112c1468fdd0076) (w 0x16c299802100f6 0xce003801f0066 0x20ac27487890f79 0x193c3408573078a)))))) (q (q (q (q (q (w 0x17ec18486bf0d86 0x105c27488c880b7 0x6c2fc87bf086a 0x24ec114804b0eba) (w 0xa3402d830701ae 0xee7ee803a8037 0x6c01f85330062 0x112c02d8033051a)) (q (w 0xce003801f00f6 0xee299828d0075 0x84031c43110c5 0xfc018803a80df) (w 0x1bc006801b00b6 0x1ec01080330b96 0x21aa00dc007003e 0x7c43288670262))) (q (q (w 0x8400d85970b2a 0x2b40954007800e 0x1e010800710c6 0x6e01080a100c5) (w 0xcdc00d80510041 0x21bc00f800700f6 0x238c0358866800f 0x1ad42888621012e)) (q (w 0xb1c01e8021002a 0x31444b782128037 0x1fd4498801b10d6 0x544b0832b02ca) (w 0x294c4658205058e 0x19ec426803d1072 0x10fc5a1401b8042 0x14dc035855f11c6)))) (q (q (q (w 0x1084010862114a2 0x1e5a00fc591007a 0x196c416807f000a 0x166c29f85491cda) (w 0x72c3e2801b003e 0x294c0b782c7040a 0x20e412c893b1196 0x213400a842f007a)) (q (w 0x1ad4288886310d2 0x844b0845d0cf6 0x2e1401a8ab2800b 0x81422e807f0356) (w 0x14003401b9196 0x7e0aa8838800b 0x24aa018c863109a 0x171445f803388ba))) (q (q (w 0x1c002893f09c2 0x24c002c00703b2 0x3dc457a40358042 0x9940ab820b0cc2) (w 0x292c41c818d164e 0x1224426886110e2 0x112c37a893f10d2 0xd4010866b0a22)) (q (w 0x14c440403b800a 0xfe22e8c62807b 0x2c1c27881fd127e 0xec16881671aca) (w 0x160038005006a 0xd6010859701a5 0x22fc5cf830113ed 0x21ac11f82ff124a))))) (q (q (q (q (w 0x10bc46582c7006a 0x540e5875f0eba 0x29c433d8863109a 0x84557803904b2) (w 0x1401880210126 0x7640494035800e 0xd60108007006a 0x22fc48a81af0065)) (q (w 0x19ec2e284e103b2 0x51c28a88d48077 0x64c12c83c70622 0x14601d80e71566) (w 0x1fd40b284410e59 0xf4426883900ca 0x14401086f50076 0x16e0038005006a))) (q (q (w 0x147a031c4ad0be5 0x37a2032c4df077e 0x147c13e844f0cae 0x3da43cd83fd0026) (w 0x18c3b487530882 0x39408d84ad094a 0x9f2035c065022a 0x16400982f114fe)) (q (w 0x3da42b586a480df 0x113c222806f80de 0x1ac28e852109b6 0x46c22e803b00ca) (w 0x8408a80e101ca 0x1ae479884c80cb 0x1ee62d8215058e 0x1f625284ad10d6)))) (q (q (q (w 0x19641f68ac104f9 0x1fe26f88b70a3e 0x147429084db00dd 0x1942ca887100fa) (w 0x38403f80510076 0x8408d811501ca 0x21ac03d887080cb 0x1bc0ba855080df)) (q (w 0x129425680630e32 0x15cc2fe875480f7 0x22dc5ec86550e96 0xad4189807b06ee) (w 0x1174028803b0a2a 0x21c2028c27100ca 0x2b4c163806580d6 0x146435803b00a2))) (q (q (w 0x12b425288b700dd 0xb1c13d8ad30cb2 0x9c4028859500ca 0x16c43580210076) (w 0x1460028035000e 0x13c414a81fd007d 0xb440b38d65160e 0x1401a803b00a2)) (q (w 0x294c00d4005800e 0xd6138867b0037 0x9c433d8bd70035 0x8404980070062) (w 0x2040458a0a8037 0x124c1c8848f123a 0x196c0b689f70f2a 0x1c9c39d874d0332))))))))) (q (q (q (q (q (q (q (q (w 0x400980170f52 0x1d743ac81cb0006 0x294c01a8e6d0ebe 0x9c433d82591276) (w 0x1fec007403b88ba 0x218c434884d1ae6 0x136417f82230cd6 0xf0c69489f70c62)) (q (w 0x6640f7869b0826 0x10dc21a8f030e9a 0xb1c3ac80110002 0x294c01a8b0d0076) (w 0x9c433d86951196 0x1884010809308ba 0x6c00280070062 0x218c03b88688023))) (q (q (w 0xf341e7891c8077 0x7ec78183c30132 0x196c0b6823304a6 0x1f7c3d4873b0ec2) (w 0x72c0018013002e 0x1d7c3ae87590e26 0x24ec52980351cda 0x9c433d82591196)) (q (w 0xec010809308ba 0x1c00d801110d6 0x9544304003800a 0x15e4266837c8023) (w 0x41e3878b0522 0x964538844d0e92 0x1cc405581788027 0x1e1c3c6827d0e82)))) (q (q (q (w 0xdc7c7837d0cae 0x4c1088033099a 0x254c2db8d9104e2 0x24c01085970bde) (w 0x4443240138042 0x94437e83548023 0x23f417f8865109a 0x7ec16384a7095e)) (q (w 0x21ac43180111196 0x8404980310026 0xe00280070006 0x3241058b3910cd) (w 0x21a44268a4b1072 0x4649f86b50c42 0x213443889e11071 0x24fc008886510d2))) (q (q (w 0x213458a88388023 0x24fc008801390ca 0x4600380050006 0x40a00bcb591099) (w 0x3bdc01c830b078e 0x96478980e70ade 0xf1c40c401b8cf6 0x8447c7844f0cae)) (q (w 0xe4c22e87430ebe 0x254c1d085b70f26 0x3b0c2f78ceb15ba 0xf2433d85971b22) (w 0x4a018c01b0042 0x232a009c0310036 0x20e200dc27101d2 0x2194426887120a6))))) (q (q (q (q (w 0xc00880130036 0xdfa001c005000e 0x106c6df845101ca 0x78a008c39109ca) (w 0x1edc00884b11216 0x1c6c56e85bd0f16 0x1c744dd8bd11e96 0x62a008c2d10cf6)) (q (w 0x333c20481b10282 0x9944e884c90436 0x21a443888390fea 0xb4444d83370d2a) (w 0x2194010800d007a 0x165c52a40118022 0x80c13d40138042 0xb447ef828d04e2))) (q (q (w 0x4400980210b2e 0x3e84558401194ea 0x9c413d8ec50cb2 0x1c7433d81ad0606) (w 0xb444dd8f4b0752 0x176c43540138022 0x4c432886910e2 0x1c00280030022)) (q (w 0x139415a87c68027 0x9fc83c8175129a 0xf24367828d04e2 0xb444dd8f4b0752) (w 0x13fc09b401b8022 0xf4438886b0063 0x6c4328021001a 0xc00280110026)))) (q (q (q (w 0x1c740f14011800e 0x3f7c5bf827f0a9a 0x4e168890b04e2 0x218c43087eb01d5) (w 0xc008801305a2 0x24c0028865000e 0xe40680210022 0x2192002c1f11491)) (q (w 0x27740014007906a 0xa008c77f11ea 0x6e41c801381f6 0xd3c1a982510dfd) (w 0x22fc46582ff058e 0x138435a85110cd6 0x1bfc4aa40338042 0xde239821e806b))) (q (q (w 0xc0928bcb1595 0x8405680788073 0x74409980408077 0x37411b82430242) (w 0xb1c4c9834f14d2 0xc940bf88cb066e 0xc43880cd04b2 0xfc16a88ca807f)) (q (w 0xec01080ad10de 0x219423e80108077 0x8401d80928023 0x35ec41c401b8036) (w 0xfe00d884d0077 0xea427384e51dfd 0xb447a589bb117e 0x20e4426842f060e)))))) (q (q (q (q (q (w 0x2b4437801b007e 0xcc41c403f8042 0x84056801b0022 0x2b44378003007e) (w 0x4643180130042 0x3cba009c05d10c9 0x1bd4430401b89ae 0x4401080130022)) (q (w 0x129c47e401190c6 0xdc00a4013895e 0x5601080030022 0xc01c847710c9) (w 0x232001c0150022 0x108423989450b52 0x862008c0030582 0x23ac5c481d10006))) (q (q (w 0x14dc2cf83510d56 0x2cb400740158006 0xed46d681530e7a 0x168c78b87cf11ba) (w 0x8600181830a6e 0xc1c18a80dd0671 0x19dc43740338bde 0x17c0df40398006)) (q (w 0xfe001823b033e 0x10841b78a970481 0x219479688388083 0x3c24c8dae80a3) (w 0x41c1608b090736 0x203400884730c52 0x4643180030306 0x46008808f0071)))) (q (q (q (w 0x46008818510c9 0xb1c2da858d0ab9 0xc177801080b7 0x17600189ea8023) (w 0x168c78b80bb0abd 0xc0c180390d2a 0x2e244b786b880cb 0x21c405782651ee2)) (q (w 0x25140c1879d0fb6 0x4640680110006 0x30c4ae8ccf150d 0xc27f82b90992) (w 0xc0c18a8480d7 0x59c353809080df 0x1bc42683071e86 0x5433d88691ebe))) (q (q (w 0xe4431809310ca 0x37c494401590d6 0xc3433d886512a6 0x36442f78ceb0616) (w 0x8442640778072 0x1a544328869055e 0x5431080770072 0x237440080408043)) (q (w 0x218c434853700ca 0x60c01085910b2e 0x24c00180150c42 0x9ac0638284802b) (w 0x311c0488f428043 0x19ec18381670d4e 0x1960018a848083 0x13200ac0150021))))) (q (q (q (q (w 0x52026c0e700ea 0x1bc42680111626 0x71402b8e7a802b 0xc0c185ad04a2) (w 0x5600a886480df 0x1de001834b10c5 0x15c44344079802a 0x3f2c09f87a70532)) (q (w 0x1ee073867b060e 0x213403d803110e1 0x21ac01c85ad00de 0xc600a801100f2) (w 0x263403d85a310d1 0x1024035406f81ce 0x3bc3fa406b84ca 0x1e6438806b80d6))) (q (q (w 0x1be01c807700de 0xc403780651099 0xc0c18011002a 0x5600180208023) (w 0x4641c801110d9 0x8600182b90afd 0x4a443140118022 0x3b4c00840318022)) (q (w 0xda46d6855c80df 0xe434a897d0b42 0x8dc2eb40778006 0x203203dc2dd1236) (w 0x1da03ec01112d6 0x4ec15c857d007e 0x60c00a800f12d6 0xc00885af0bbe)))) (q (q (q (w 0x1f446a8030807f 0x60c3f0847b007e 0xc00885af00de 0x1324412403f9072) (w 0x1d443840778006 0x39c01f884d03ba 0x21a4008803100fa 0x214a018c011004a)) (q (w 0x177c23d800f00f6 0x16bc03780150fc2 0xc400180110306 0x460108839007e) (w 0x282a00acdcd076d 0x175c336402187c6 0x16842c182e50476 0x16b40c18d790b1a))) (q (q (w 0xc04e40318006 0x3c0339046807f 0x282c02d840280df 0xfc407881f038e) (w 0x21bc2d681830022 0x21b2018c0030062 0xc6008803100a6 0x7042c0819f08c5)) (q (w 0x16e0018061038a 0x13ec0e081a10b05 0x16c007806f00ce 0x21ba02dc0031612) (w 0x1d600181830d42 0x26ec53188b90385 0xa2416380930d2a 0x21b400180110196))))))) (q (q (q (q (q (q (w 0xc018818300ea 0x6540104031901a 0x1d62888011109e 0xc400182631099) (w 0x98c42d4031901a 0x4404f407b9036 0xb9c454403b8076 0x22bc4a3886f08d2)) (q (w 0x112c01d80291102 0xfc001801100a6 0x35ec00240298062 0x14c0148809103e) (w 0xa643680310022 0x16445b6818300e9 0x14c42f844b0b0a 0x44131884f03e2))) (q (q (w 0xa4018880d0006 0xa6001802900f6 0x52018c01110c1 0x17446bc82f90cba) (w 0x5600185ad0306 0x3541cd850903e9 0x171c6c385e70bba 0x442d289ed05f2)) (q (w 0x17bc11a403b8006 0x1d9c08d819900b2 0x31fc63e874d0e1e 0xb6c0da8f311cf2) (w 0xc0eb84ab0952 0x1484271839e807f 0x2eec071803f0a3a 0x27bc08a8343173e)))) (q (q (q (w 0x21c401fc167060e 0x20e4008803100a6 0x58404240598052 0x6f40e280450006) (w 0xc0c185ad04a2 0x1d6008884f008b 0xd3c2c68785062d 0x60c42e825102c2)) (q (w 0x1ee00a80030b5a 0x1f602c80750956 0x16b403e802100f5 0xc02c80750306) (w 0x60c2c681f280f7 0x14c0b088b50006 0x217c00a80030022 0x44029807500f6))) (q (q (w 0xb9c42b401580b2 0x282c2df8a911b22 0x56c42e88591376 0x44029851110be) (w 0x144401a40758006 0x16400a803100ea 0xea01ac01100a6 0xee0088b6d0e0a)) (q (w 0x10c20589fb0235 0x6ec2458057199e 0x14442eb819f0b46 0xc0c180110226) (w 0x15e0e882370cda 0x199c13582691a1e 0xec14482810cc2 0x44c28884a11aba))))) (q (q (q (q (w 0x60c00e801100a6 0x7dc00740758006 0x333c24581230cda 0xec3f989970b4a) (w 0x14445b68859154e 0x60c00880530226 0x2dc02b403b8006 0x9ac134843706b6)) (q (w 0xa24140858d0cce 0x7403a803b05da 0xc401a80030306 0x20e400a80590052) (w 0x761068288802b 0x30200ac01510d9 0x346c00a40299442 0x2b1c43180310052))) (q (q (w 0x203441c80150b56 0xb8c1d8402990d6 0x8c4be40358006 0x175c0e2800f01aa) (w 0x60c2d28035196e 0x144476984850006 0xa400885ab0226 0x72014c86b002a)) (q (w 0x203200ec0030022 0xc40f888631632 0xb1c2004035802a 0x540c185af003a) (w 0xd601880350006 0xc0c185af0039 0x169466781c48077 0x19d42be84850472)))) (q (q (q (w 0x440c185af0076 0xbe438140578006 0xec17c886e80b3 0x3643ab40758006) (w 0x1884288807500ae 0x5401a80290226 0x58402c40358062 0x188428886b50006)) (q (w 0x21c201dcc7b0076 0xd401d884d03ba 0xa0200ac0150052 0xc14240298006) (w 0xee0018186806b 0xa1a02bc0030505 0xc14440598006 0x1ee00182b880eb))) (q (q (w 0x33a03ec003017d 0xc06d407f8006 0x216001826a8103 0x99a045c00302ed) (w 0xc134408d8006 0x25600182ec8123 0x14b204bc00305f1 0xc2a340998006)) (q (w 0x276001857c8137 0x1792051c0030b49 0xc00540a78006 0x2ae00182da8017) (w 0x1822058c00302c1 0xc30740b38006 0x2de001863e816b 0x1a8205cc00305ad)))))) (q (q (q (q (q (w 0xc34940bb8006 0x2fe00186a2817b 0x1cf2060c0030695 0xc1ca40c78006) (w 0x336001879c8193 0x180a067c0030859 0xc3ed40d38006 0x35e001819681ab)) (q (w 0x19da06cc0030cd9 0xc45e40db8006 0x386001882081bf 0x2512065c0030195) (w 0xc06140e58006 0x3a600189d28187 0x2372075c00312cd 0xc0c140ed8006))) (q (q (w 0x3ee001826281e3 0x49a081c0030dcd 0xc02341078006 0x4460018180808f) (w 0x5ea089c00313ad 0xc0dc41178006 0x46e001819a8233 0x572092c0030afd)) (q (w 0xc05741278006 0x4a600182f6815f 0x13a095c00306d9 0xc0c4404f8006) (w 0x4c60018a08825f 0x3d2099c003166d 0xc14940f58006 0x4b6001812c826f)))) (q (q (q (w 0x31ea001c00306bd 0x5443241398dee 0x229400880028277 0x16c354801c8007) (w 0x760788f170b46 0x16e09d80b710dd 0x4443080130041 0x16c009c307002a)) (q (w 0x8622580f10b5a 0x5341d6802300e5 0xdec0978d3d048e 0x13dc2d680f10022) (w 0x8405088b30dca 0x8609d82ab0aca 0x1aac01580eb03a1 0x4c122853714b2))) (q (q (w 0x16b402d80210006 0xaac225801101e2 0x440f240038276 0xe00180218276) (w 0x4ec001813910d9 0xc022884c8007 0x215c012816a8007 0xe001886a808b)) (q (w 0x20e202dc4751da5 0x2c402b40038006 0x104c56188c880e7 0x213448880328143) (w 0x4ec342844b101a 0xc310886f175a 0x2032019c869002a 0x764378033003a))))) (q (q (q (q (w 0xce40d8b1910d9 0x4ec437801d1dde 0x23844df8396803b 0x1ad407d84770e02) (w 0x188433586950276 0xcc00e880d0006 0x12a00ec13b00b6 0xc1c46b83410326)) (q (w 0x222019c0030bde 0x18845d68033002a 0x4192044c44b0006 0x2c40678a5b1242) (w 0x254c42685bf0cf6 0x364418685ef1e62 0x112c01980890062 0x21a40018621175a))) (q (q (w 0x22604183348067 0x4ec02d803310d9 0x74404880588067 0x18043fa8ae513f2) (w 0xc426886f1cee 0xdc401180270056 0x3b4078855d076a 0x4407a801d0022)) (q (w 0x14dc2d180030c42 0x2440e8401d8066 0x74009884c8047 0x3c401985a301ea) (w 0x112c00186210022 0x767c486be8027 0x8643680130041 0x21a463d86fb1dc9)))) (q (q (q (w 0xc43388021004a 0xe009813b0006 0x24a009c03d10f9 0x225a010c86d0006) (w 0x844368053001a 0x440018013002a 0x1c4572809c8023 0x16bc7e3813a802b)) (q (w 0x21a001c0030022 0x3a4007810d0112 0x27b404b84cf0812 0x4627c80a3199e) (w 0x14a2001c0031071 0x2d404e80d9065a 0xc08d8125011a 0x213c07d880e8007))) (q (q (w 0x56409a80548043 0x9e086808300be 0x472015c0371019 0x2ec05180cb0222) (w 0xac430403181fa 0x104437403390c6 0xf60018866806f 0x153c5f4862b0a41)) (q (w 0x59c157856d007a 0x35cc61b810280ab 0x1542c8893711a6 0x311c0c784d90bda) (w 0x1a0c73c81b51e62 0x2eec4c881d70156 0x10840b389ef0686 0x34c001835b060e)))))))) (q (q (q (q (q (q (w 0xdc34a80a3012e 0xde019886d1072 0x1e643b086e90e31 0x218202ac167083e) (w 0x1a2c7854037806e 0x1547fb85330332 0x1a0c73c8f311862 0x264407181d70156)) (q (w 0x4541a18b9f1776 0x221418380411e86 0xcc0b38037107a 0xce432884d0006) (w 0xde04081110069 0x12a019c1130065 0x3a547a185ef045a 0x18841838e9b055e))) (q (q (w 0xac41c800302ce 0x218c430886d0066 0xae089884d10ca 0xe9a018c03110dd) (w 0x12ac75b869d188e 0xac18380310cf6 0xc64328839101a 0xc4432803f1071)) (q (w 0x45c51c402b8056 0x25c06580bb020e 0x2c0c2ce40318006 0xfcc63f87c50d7e) (w 0x26ec16982cb0eae 0x285418389910cf6 0xae015884c8067 0xa84007803b040d)))) (q (q (q (w 0x4cc046810f0146 0xae431802b007f 0x8dc020c0b11b09 0x44403a404b83a2) (w 0x31c4718055801e 0x16e07d880c80b3 0x45c37f82510081 0x36c05880650a82)) (q (w 0x15202fc02b0d6a 0x17c430405581b2 0x1c603d807280bf 0x1ce0f68cc91045) (w 0x1ca043c05b0055 0x2e742dd8f3102ca 0x1ce29985ef07ca 0x4340508a4710dd))) (q (q (w 0xd3c01d82ff001e 0x255437f82510082 0x122c35a80b10146 0x21a201dc42f01f6) (w 0xcdc01e886b00e6 0x1ce00189ad1d36 0x35c42f181b70081 0x199c33186b10052)) (q (w 0xe1c5198b431722 0x48c4cb839b00e6 0x26b402a8009021a 0x25435a80a313da) (w 0x3ec043848b0076 0x7c015805f085e 0x21b443188650056 0x24408b804a8013))))) (q (q (q (q (w 0xae2d88aaa803f 0x18840e7892f10dd 0xee01f88390012 0x1062128bfb1299) (w 0xcc3fa802700a9 0xb1c16582d30082 0x21a425580a31376 0x19ac01281cf10de)) (q (w 0x29401e84d90c42 0xac01d84dd09c6 0x20e400485b10cea 0x21aa013c863007e) (w 0xf405284ab154a 0x9c381867310de 0x9e43280090d6a 0x32c023402b81b6))) (q (q (w 0x1e1c3f6403388f2 0x264425481050ed6 0x1c5a01dc30702ce 0x20c80a83350706) (w 0xec28e84d9021a 0x59c43087f5199e 0x17bc00e818f0fca 0x2034183886b0b26)) (q (w 0x25c05f80550066 0x1ad4015803d007e 0x2401388631526 0x21a4431803f1072) (w 0x21944268009004a 0x219c587886e803b 0x745208003004a 0x2411288650012)))) (q (q (q (w 0x42c42a4009803a 0x21b200ec003113a 0xae0048027815a 0x112c5b683070035) (w 0x21bc015800909c2 0xce6bd80088037 0xc2c1dd85ff019d 0x88445f891d084a)) (q (w 0x159400484e110b6 0x6c01980030a66 0x2ba200dc009003a 0x2db443c83070b4e) (w 0x6c01580090896 0x6e00481f110de 0x21bc00d8a9b1155 0x8c059401b8012))) (q (q (w 0x8e2d38ddf0256 0x283c007811f00b9 0x8e011806700c2 0x6c015c08f0011) (w 0xce08988388037 0xca01dc113108d 0x1fdc080401b8036 0x68c4fc80588083)) (q (w 0x81c14f4047833a 0x19ac47d8ece8097 0x6c338886f10d6 0x213202fc0090896) (w 0x17c004828b00a2 0x17e549886e80a3 0x11e02381290095 0x22b4422804b811a)))))) (q (q (q (w 0x14600d805100be 0x1444378a9310f5 0x6c004844b0ce2 0x211a00dc0330056) (w 0x26b4455405184da 0x2400d886f015a 0x24026805a80bf 0x1cda02fc01b00be)) (q (w 0x6c41c808d006e 0x112c02f84890016 0xc004801b01f6 0x17e04f80088017) (w 0x54441c400b8016 0x2c41288a9e80e7 0x13403988ab108e 0x6c004800b00b6))) (q (q (w 0x21ba005c01b1482 0x2200dc009004e 0xc400240279e5a 0x213c43e886f004e) (w 0x2c31087050036 0x1600481f10d6a 0x22c400dc7d90081 0x2c27080470896)) (q (w 0x112c0028051011a 0x112c00d40318012 0x14028803110fa 0x24270844b03e2) (w 0x6e01580058016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,229),(2,9150593972438108700769),(3,14295441504),(4,15033426006),(5,123153826054241),(6,123703179010133),(8,76776124611458376171700369),(9,136353669955668),(10,103913580724357),(11,16175079488),(12,66527433515093),(13,9150593972438108479543),(14,74960484937843448067317815),(15,12953477285),(16,116553870213144),(17,8892371100400547471508),(18,2040039),(19,8264713355505231650841),(20,12617924772),(21,8265006105977712025655),(22,8597155632980245651604),(23,136904298897601),(25,54),(26,11946721428),(27,14295646341),(28,1745020),(29,16643981366),(30,100),(31,1761463),(34,8301998720050673795136),(36,21104030014089462360109902238228889646),(37,16980287671),(39,140200014815378),(41,17114497145),(42,12617662598),(43,12617924756),(44,14295728262),(46,117108055900307),(47,123159530430588),(49,1837537373954220110),(50,14295769252),(53,77077322994580332933996569),(54,113811064496264),(55,70126183859667700930461830),(56,14295769266),(58,12617810068),(59,123709555384530),(60,68009936233799677513228313),(61,1745045),(62,10268876947),(63,10268876933),(64,14295408773),(66,1466515),(69,160531650748420),(70,1499315),(72,1532083),(73,8456708182),(75,2072765),(76,140754468946140),(77,12617965732),(78,1548462),(79,14228095063),(81,1761427),(83,1026941675615436988),(84,136897519943767),(86,139102516093015),(87,17114185881),(88,1581245),(89,14295646382),(92,288263915149049900),(94,1540243),(95,2072723),(96,15101255893),(97,140202631913617),(98,1148554810285105371),(100,6567707491712512090213),(101,1253525),(102,16845668500),(104,136903493099656),(106,14161313940),(107,8855464082210779242601),(111,44734867520723646128332885),(112,118757524668561),(114,14295441557),(119,391848905400328209),(123,14497276057),(125,1581209),(127,100617260679231),(131,16845865108),(132,140203236188338),(136,1351813),(137,183),(139,1417381),(140,15637618825),(147,2089153),(150,9408920464660561535112),(152,140201625419909),(155,125351036977176),(162,1139543211977179351),(164,68010121066080918129746056),(167,563005485268705340),(181,9150598488138068787264),(227,9298113859840010592280),(239,468429891147636781),(240,38387195193890916597440534),(248,8322211925),(256,123709488111736),(263,7047507517102942773384),(277,127006546559159),(303,314474553042879642188718202902),(316,33539064520726),(372,2576118579078961000193125115068422),(378,96768030212135),(401,423386199433338905),(404,140200551833772),(428,77378373470574598805053541),(442,77380661420845722727334033),(476,563012082338471996),(496,1148544363515281623),(516,123709689569425),(530,4685941425715099918383),(536,139096341798996),(540,4686036000755103006775),(542,1842040971433844782),(554,1071983719068778662),(557,4685981957011966451797),(579,3542202751401538994252),(610,1153060609002840252),(684,314474552415622775944287592494),(688,572024230469156911),(711,309514329482496960372060397585),(768,4685981937217938071569),(796,9408965510005503017137),(805,7896161326732369788982),(824,14362312789),(831,15100510272),(905,213858904293420),(958,959379433189441681),(986,102266461061265),(992,140202699579596),(1004,55313042265361691200700503),(1006,562985691509088288),(1033,34155475169369098644045873),(1046,68726725288027),(1047,77077876478042664596930735),(1050,15101239449),(1119,69827377741886),(1127,17181450423),(1133,8855464076159304409142),(1137,14295408774),(1142,6174728277),(1146,10268893316),(1147,84122774151309),(1149,119305065365528),(1161,140204444491989),(1170,69827377872958),(1171,3837386693622905561120),(1175,572025878461554743),(1190,3320765255823988736044),(1193,4686036006805437251688),(1196,4686036006805437218917),(1197,2535581006341135234067634657280044),(1207,14832804046),(1216,100615448576132),(1217,562985690569318417),(1219,140204713124072),(1227,16980353230),(1231,8043753310768959438996),(1240,14967038078),(1243,68727664648261),(1251,117106310848599),(1256,14295687315),(1279,2576175541549400078894363406999606),(1281,4612194982366663966756),(1285,69827377856604),(1291,508960090381361169),(1292,8855464076159572877366),(1310,131956697178221),(1335,463924093772226582),(1362,572025879736918108),(1378,136904768676053),(1380,16712081633),(1389,633902377916805766566206816407),(1394,96216999362696),(1405,495453140528439334),(1410,8486515701484524347494),(1417,436896996973273113),(1421,9187050574587093590103),(1426,127005875388591),(1437,9187478466036428349572),(1470,4612235519711112765517),(1479,999917328870793351),(1495,999917327528108167),(1512,572025879736918076),(1525,68726255427661),(1532,563000535318634528),(1540,3837386691975785865248),(1550,468429892825489444),(1594,8412688192243149996164),(1604,77078356174462170833584300),(1607,563003284902903825),(1616,1148557009912176828),(1639,9799082121),(1640,292766964148076561),(1641,104465887019183),(1653,572025879736934494),(1663,140204444491929),(1685,508966138433806372),(1686,563003285842878496),(1691,139104932864213),(1721,1040453574143393927),(1725,4686035998007800373303),(1736,572025879736934462),(1759,69825095983126),(1788,84122707067026),(1801,12282355862),(1811,125358017388679),(1812,17114800369),(1814,140204444491991),(1890,38386900045993434027507756),(1911,139104932864215),(1922,4686022496006420889679),(1944,69826370822199),(1957,69827377856572),(1958,4686036006804967137335),(1970,68726725271643),(1976,140204511453359),(1990,240189082819664412155060797484),(2011,15101305038),(2024,4686022496006420889647),(2035,508960090515578897),(2054,860257356205662311),(2136,4686036006804967399511),(2138,9371981942711529709673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2716915 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c145e8882d13fd 0x2c9444c40318b32 0x210404687d90166 0x10600184e1113a) (w 0x16dc33d84e10061 0x67407f88be8063 0xc4423808d0166 0x24270801b0082)) (q (w 0x213a00dc0050016 0x116c00e40419af6 0x44c420401d8082 0xea020c003003a) (w 0x6c00e80410062 0x160058009000a 0x203407280e10fe9 0x2427088fb1fce))) (q (q (w 0x2134005842f0cd6 0x9c426401b800a 0x12c41c401b8036 0x2458d801b10de) (w 0xac02f80050016 0x7c03840058066 0x17c00dc00500ca 0x4dc0e38aa4803b)) (q (w 0xc34a80fb066e 0xc1918876803f 0x9c22d8860804f 0x35c00c402789c2) (w 0xc44e88771082 0xc446788468057 0x1ad437f80270056 0x7400f86950c42)))) (q (q (q (w 0x2400580050036 0xc8588898800b 0x116c6758878803f 0x14012801f09c2) (w 0x24005801b003a 0x2604709400590ca 0x23401b80b313a2 0x2e00188410013)) (q (w 0x2034002847701ed 0x7626781448037 0x21ba00dc01b10c5 0x121a00ec005003a) (w 0xf2c002851117d6 0xc1c01e8925117e 0x7c0608860803f 0x20e200ec01d000a))) (q (q (w 0x1200ec01d007e 0x5c002401f8cfe 0x21ac431801d002f 0x3ec41a816a803b) (w 0x2182013c44b000a 0x2034002800d106a 0x97a015c86d003a 0x74073830703c2)) (q (w 0x131200ec839007a 0x1443786f1012e 0xc4089801c8063 0x29a00bc02b002e) (w 0x1444054401d8cce 0x1456480168057 0x132400e8070802f 0x21aa00ec0030162))))) (q (q (q (q (w 0x443fa4017802e 0x180419b80050d6a 0x20e400d886f002e 0x13a451e8f648023) (w 0x17d421c843d0f86 0x3d3445f89250bee 0x18840028511060e 0x6e0018011002e)) (q (w 0xb4c060895b1075 0x3d2c78285f70596 0x210446d8a1912a6 0x19ec00b8621000a) (w 0x21b4008801b0006 0x3bbc4374011807e 0x364400b401b800a 0x944348031860e))) (q (q (w 0xfc41c80110036 0x1433f801190c6 0x46008884c8037 0xce389873f0115) (w 0x17bc2cb89590079 0x15201dc01b002e 0x1152020c0b10146 0x1046b981a7070e)) (q (w 0x254c2f6800509f2 0x5c2cc85b710d2 0x6c01d8011007a 0x6c10080108037) (w 0x21ba008c863000a 0x44002800d0862 0x195c00082e88037 0x26dc60e854f0066)))) (q (q (q (w 0xb2c16985f71d8a 0x282c7a58925117e 0x19ec00885b70b32 0xc1c00d80171e9a) (w 0x641c800310ce 0x14006800b10ed 0x2005c28b0022 0x7440540018226)) (q (w 0x343358021004e 0x77a010c011000a 0x144402480b9136e 0x3f447828005001a) (w 0x4400d85b70cf6 0x36fc13c80170b32 0x16dc7a5800101ce 0x36008801b002e))) (q (q (w 0x3441b801d0c95 0x1401e85990042 0x4008844b002e 0x2e001800b001b) (w 0x76046807b00ad 0x740b5822b1609 0x3d2c16389530bde 0x5c00585b70b32)) (q (w 0x44002866b0896 0x600680010036 0x40028d3710d9 0x6000886c8017) (w 0x19d40b785911405 0x1dc22480d506b6 0x11ec00b84c900f6 0x2c4378001000a)))))) (q (q (q (q (q (w 0x27c008400b807a 0x5c2b08558801b 0x4449783070cf6 0xc443c8b7d17a2) (w 0x19ec0128017007a 0x2c000800d1072 0x365e880168017 0x14017800b1099)) (q (w 0x76c695401b8002 0x17bc2128f310172 0x1142db8593001a 0x44225800510aa) (w 0xf2006c003002e 0x1bec434801706b2 0x9400f8005001a 0x210c37d8358801b))) (q (q (w 0x6c00688371082 0x1400f8001004a 0x2e001800b002e 0x4008802b0009) (w 0x63c806829e800b 0x2342f7859315f6 0x219c00280170016 0x401288690006)) (q (w 0x271c002c0930003 0x4c0f880928017 0x2e43680010016 0x3342006c00510d9) (w 0x1294031894d087a 0x14745fc8f8c8023 0x249c6048c8f0022 0x5a42ca85330fba)))) (q (q (q (w 0x2b9447b81208023 0x2bc00887f500d2 0x2034438883510ca 0x64009807b0016) (w 0x4006803d0b2a 0x1e4432400b9072 0x2c41c80011626 0xf42ca80190026)) (q (w 0x37e2005c001001a 0x21b2006c0cb00ba 0x323c4a6400b8016 0x46182816705a6) (w 0x440a789831299 0x39c2c78a6f060a 0x2341978cd28023 0x6e0008870802f))) (q (q (w 0x222a004c0090015 0x14c85a8019007e 0x2c2b280090026 0x2ca004c0030002) (w 0x21b2005c017011a 0xbd414b40098012 0x33412b85b30c72 0x19c088803700de)) (q (w 0x3e4079833301ba 0x394057800d11ea 0x39401140138006 0x20ba00cc00300a6) (w 0xccc30a81a115b6 0x6438380af001a 0x2b428883370026 0x1c00d8053000a))))) (q (q (q (q (w 0x20e4406801b00a6 0x21940358052800f 0x1c002801b1626 0x14a002c86d1072) (w 0x1e00088a90016 0xd4107804311c5 0x14c19481170052 0x694151829f0036)) (q (w 0x140468009000e 0x22cc08488a4800f 0x24002808d000e 0x32c09040058002) (w 0x21840688004800f 0x2e07e80068013 0x164c47a807f01bd 0x94433886910d6))) (q (q (w 0x19c400180051c52 0x1c004800b10ca 0x1e002801b19fe 0x219c43480c910d5) (w 0x21403e886f0006 0x18408c800f130e 0x38a4012800700ce 0x267a003c0050036)) (q (w 0x260168c750262 0x7442238f7112dd 0x15c08b86670122 0x2032005c10700ea) (w 0x10840044007800e 0x9423883e1158a 0xe443040098006 0x2044d88b3a801b)))) (q (q (q (w 0x2a004c0010012 0x1ec02c877d1c4e 0x204c1a3400b8006 0x1fd400582c70772) (w 0x34b453787dd0022 0x59c004886301ce 0x20e4012886910ce 0x6c714886b000e)) (q (w 0x26001800d000a 0x6c004891310c9 0x2e3a004c861000a 0x45c3e080290cce) (w 0x32246508055132e 0x38a404b80bf0132 0xc00286d70d0e 0x24338887110de))) (q (q (w 0x38a443540038002 0x36002800b8036 0x2ebc007801500a9 0x26c40518ccf025a) (w 0x12ac2888a170fea 0x6c71480090006 0x36000800d000a 0x12ac00688ed10c5)) (q (w 0x1ed2001c0030012 0x333c0a4868f00da 0x14ac06183751f6e 0x3bc3fa84ff0812) (w 0x38b437080c510c6 0x1c012887110ca 0x14001800b0c42 0x13a000c8390002))))))) (q (w 0x5c04e809b017a 0x49c426801b0002 0x36 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  intro h10 h14 h20 h28 h36 h44 h58 h59 h64 h79 h80 h92 h100 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2716915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3914,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2045,(R Z2829 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4123,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1336 u92 92) u122 122),Z2268,(R u57 Z3117 57)⟩,⟨Z547,Z1554,Z2420,Z3312⟩,⟨(R u84 Z923 84),Z1808,Z2633,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u121 Z2093 121),Z2859⟩,⟨⟨(R Z404 u80 80),Z4147,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1390 u92 92) u123 123),Z2329,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z612 u80 80) u92 92),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3357⟩,⟨(R u84 Z969 84),(R u37 Z1907 37),Z2675,Z3692⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R Z2164 u122 122),Z2903⟩,⟨Z489,(R u85 Z1490 85),Z2361,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z714 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2547,Z3489⟩,⟨(R (R u84 Z1039 84) u92 92),(R u37 Z1960 37),Z2769,Z3756⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4103 u36 36) u100 100),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u57 Z1251 57),Z2205,(R u121 Z2941 121)⟩,⟨Z516,Z1530,Z2388,Z3296⟩,⟨(R u79 Z776 79),Z1731,(R Z2592 u122 122),Z3545⟩,⟨(R Z1102 u150 150),(R u101 Z1998 101),Z2798,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2052,Z2838⟩,⟨⟨(R u79 Z334 79),Z4131,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1340 u92 92) u122 122),(R Z2274 u100 100),(R u121 Z3137 121)⟩,⟨Z554,Z1562,(R u79 Z2426 79),Z3317⟩,⟨Z927,(R (R Z1813 u97 97) u100 100),(R Z2642 u123 123),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1192,(R u121 Z2106 121),Z2871⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1449 21),Z2340,Z3199⟩,⟨(R (R Z616 u80 80) u92 92),Z1592,(R Z2484 u80 80),Z3424⟩,⟨Z980,(R u37 Z1913 37),(R u84 Z2682 84),Z3701⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1222,(R Z2169 u122 122),Z2909⟩,⟨(R u78 Z496 78),Z1501,(R u78 Z2368 78),Z3247⟩,⟨(R (R u78 Z721 78) u80 80),Z1634,Z2554,Z3498⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),(R Z2775 u53 53),Z3773⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4107 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u121 Z1268 121),(R Z2220 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z528,Z1537,(R Z2404 u15 15),Z3300⟩,⟨Z797,Z1755,Z2604,Z3553⟩,⟨(R u85 Z1106 85),Z2011,(R Z2803 u117 117),Z3871⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,(R u85 Z1158 85),(R Z2063 u100 100),Z2842⟩,⟨⟨(R u79 Z344 79),Z4137,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1358,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨Z558,(R Z1577 u15 15),Z2435,Z3322⟩,⟨Z953,(R u37 Z1879 37),Z2647,Z3663⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,(R Z1203 u20 20),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1458 21),(R Z2351 u14 14),(R Z3209 u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1598 79),Z2488,Z3430⟩,⟨(R u84 Z1019 84),(R u101 Z1934 101),(R u84 Z2691 84),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1226 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨Z500,Z1513,Z2372,(R Z3260 u123 123)⟩,⟨(R u79 Z764 79),(R Z1654 u92 92),(R (R Z2563 u58 58) u178 178),Z3505⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1983 u167 167),Z2790,Z3813⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z4113 u36 36) u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1280 121),Z2252,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R Z538 u15 15),Z1541,Z2411,Z3304⟩,⟨Z900,(R (R Z1760 u97 97) u100 100),Z2613,Z3602⟩,⟨(R u85 Z1110 85),Z2025,Z2812,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3936,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1168 85),(R u57 Z2074 57),Z2852⟩,⟨⟨(R Z376 u136 136),Z4141,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3168⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1583,Z2450,Z3327⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1895 101),Z2658,Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4053 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u84 Z1214 84),Z2152,Z2892⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),(R Z2355 u14 14),Z3227⟩,⟨(R u78 Z651 78),Z1608,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3470⟩,⟨(R u84 Z1031 84),(R u101 Z1939 101),Z2765,Z3749⟩⟩,⟨⟨⟨Z152,Z4075,Z152,Z152⟩,(R u57 Z1239 57),Z2198,(R u57 Z2928 57)⟩,⟨(R u78 Z504 78),(R Z1524 u14 14),Z2382,Z3292⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1658 u80 80) u92 92),Z2586,Z3521⟩,⟨(R u21 Z1080 21),(R u101 Z1988 101),Z2794,Z3821⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4117,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2259,Z3105⟩,⟨(R u79 Z543 79),(R u78 Z1545 78),(R u79 Z2415 79),Z3308⟩,⟨(R (R Z906 u17 17) u20 20),Z1784,(R (R Z2619 u59 59) u179 179),Z3610⟩,⟨Z1129,(R Z2032 u36 36),Z2823,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),Z2046,(R Z2830 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4124,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1337 u92 92) u122 122),(R Z2270 u100 100),(R u57 Z3118 57)⟩,⟨Z548,Z1557,(R u79 Z2421 79),Z3314⟩,⟨(R u84 Z924 84),Z1809,Z2636,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u121 Z2096 121),Z2862⟩,⟨⟨(R Z405 u80 80),Z4150,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1391 u92 92) u123 123),Z2330,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u80 80),Z1588,Z2467,Z3359⟩,⟨(R u84 Z970 84),(R u37 Z1908 37),(R u84 Z2677 84),Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1219 84),(R Z2166 u122 122),Z2906⟩,⟨(R u78 Z491 78),(R u85 Z1493 85),(R u78 Z2362 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2548,Z3491⟩,⟨(R (R u84 Z1040 84) u92 92),(R u37 Z1961 37),Z2770,Z3757⟩⟩,⟨⟨⟨Z178,(R (R Z4104 u36 36) u100 100),Z178,Z178⟩,(R u57 Z1254 57),Z2214,(R u121 Z2942 121)⟩,⟨Z520,(R u78 Z1532 78),Z2390,Z3297⟩,⟨Z794,Z1732,(R Z2593 u122 122),Z3546⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),Z2799,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1154 u151 151),Z2053,Z2839⟩,⟨⟨(R u79 Z335 79),Z4132,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1341,(R Z2275 u100 100),(R u121 Z3138 121)⟩,⟨(R u79 Z555 79),Z1566,(R u79 Z2427 79),Z3318⟩,⟨Z929,(R (R Z1814 u97 97) u100 100),(R Z2644 u123 123),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,(R u121 Z2109 121),Z2875⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1452 21),Z2341,(R Z3205 u122 122)⟩,⟨(R (R Z617 u80 80) u92 92),(R u79 Z1595 79),(R Z2485 u80 80),Z3425⟩,⟨Z981,(R Z1931 u166 166),Z2684,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,Z2170,Z2910⟩,⟨(R u78 Z497 78),Z1504,Z2369,Z3252⟩,⟨(R (R u78 Z723 78) u80 80),Z1641,Z2557,Z3500⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),(R Z2776 u53 53),Z3774⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4110 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 Z1271 121),(R Z2221 u123 123),Z3052⟩,⟨Z532,(R u78 Z1538 78),(R Z2406 u15 15),Z3301⟩,⟨(R (R Z800 u14 14) u15 15),Z1756,Z2606,Z3557⟩,⟨(R u85 Z1107 85),Z2019,(R Z2804 u117 117),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2064,Z2849⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R Z3155 u117 117)⟩,⟨Z565,(R Z1579 u15 15),Z2437,Z3323⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2648,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1204 u20 20),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1461 21),(R Z2352 u14 14),(R Z3210 u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1599 79),(R u57 Z2490 57),Z3441⟩,⟨(R u84 Z1021 84),(R u101 Z1936 101),(R Z2694 u100 100),Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1227 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨Z501,Z1515,(R u78 Z2373 78),(R Z3262 u123 123)⟩,⟨(R u79 Z766 79),(R (R Z1655 u80 80) u92 92),(R (R Z2565 u58 58) u178 178),Z3506⟩,⟨Z1076,(R u101 Z1985 101),Z2791,Z3816⟩⟩,⟨⟨⟨Z285,Z4114,Z285,Z285⟩,(R Z1282 u81 81),Z2253,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u79 Z539 79),(R u78 Z1542 78),(R u79 Z2412 79),Z3305⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3603⟩,⟨(R u85 Z1111 85),Z2026,Z2813,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),(R u57 Z2076 57),(R Z2854 u117 117)⟩,⟨⟨(R Z400 u80 80),Z4144,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1381,(R u101 Z2317 101),Z3178⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1584,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩,⟨(R (R Z960 u17 17) u20 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2670 u20 20) u36 36),Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1215 84),Z2154,Z2894⟩,⟨Z455,(R u85 Z1482 85),Z2356,Z3231⟩,⟨(R u78 Z702 78),Z1609,Z2541,Z3473⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1941 101),Z2766,Z3752⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4076,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1242 57),Z2200,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z505,(R Z1525 u14 14),Z2383,Z3293⟩,⟨(R (R u79 Z773 79) u80 80),Z1712,(R Z2588 u122 122),Z3522⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),Z2795,Z3823⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4120,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2261,(R u57 Z3106 57)⟩,⟨(R u79 Z544 79),(R u78 Z1546 78),Z2416,Z3309⟩,⟨(R u84 Z920 84),Z1785,Z2626,Z3611⟩,⟨(R u21 Z1130 21),(R Z2033 u36 36),Z2824,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3917,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z2047,(R Z2832 u53 53)⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,(R (R Z1338 u92 92) u122 122),(R Z2271 u100 100),(R Z3129 u53 53)⟩,⟨(R u79 Z550 79),Z1558,(R u79 Z2424 79),Z3315⟩,⟨(R u84 Z925 84),Z1810,Z2639,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1190,(R u121 Z2100 121),Z2863⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R (R Z1392 u92 92) u123 123),Z2332,Z3188⟩,⟨(R (R Z614 u80 80) u92 92),(R u79 Z1589 79),Z2478,Z3373⟩,⟨(R u84 Z971 84),(R u37 Z1910 37),Z2678,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1220 84),(R Z2167 u122 122),Z2907⟩,⟨(R u78 Z492 78),Z1496,(R u78 Z2365 78),Z3245⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3495⟩,⟨(R (R u84 Z1041 84) u92 92),(R u37 Z1969 37),Z2771,Z3767⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4105 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1256 u17 17),(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨Z521,Z1533,Z2394,Z3298⟩,⟨Z795,(R (R Z1734 u33 33) u36 36),Z2594,Z3548⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R Z2800 u117 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3928 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z2840⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1352,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨(R u79 Z556 79),Z1571,(R u79 Z2428 79),Z3319⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),(R Z2645 u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R Z2112 u97 97),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4163,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u21 Z1455 21),Z2343,(R Z3206 u122 122)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1596 79),(R Z2486 u80 80),Z3427⟩,⟨Z982,(R u101 Z1932 101),(R u84 Z2686 84),Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4067 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,Z2181,Z2911⟩,⟨(R u78 Z498 78),Z1507,(R u78 Z2370 78),(R Z3258 u123 123)⟩,⟨(R u79 Z761 79),Z1647,Z2560,Z3501⟩,⟨(R u85 Z1060 85),(R u37 Z1973 37),(R Z2777 u53 53),Z3795⟩⟩,⟨⟨⟨Z247,(R (R Z4111 u36 36) u100 100),Z247,Z247⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3095⟩,⟨(R Z533 u15 15),Z1539,(R Z2408 u15 15),Z3302⟩,⟨(R (R Z801 u14 14) u15 15),Z1757,Z2607,Z3560⟩,⟨(R u85 Z1108 85),Z2020,Z2806,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),(R u57 Z2067 57),Z2850⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3158⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1580,Z2439,Z3325⟩,⟨Z956,(R u101 Z1889 101),Z2649,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4049,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1205 u20 20),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1462 21),(R Z2353 u14 14),Z3211⟩,⟨(R u79 (R u78 Z648 78) 79),Z1601,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3447⟩,⟨(R u84 Z1027 84),(R u101 Z1937 101),Z2753,Z3746⟩⟩,⟨⟨⟨Z139,Z4071,Z139,Z139⟩,Z1228,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨(R u78 Z502 78),Z1518,(R u78 Z2374 78),(R Z3263 u123 123)⟩,⟨(R u79 Z767 79),(R Z1656 u80 80),(R (R Z2567 u58 58) u178 178),Z3517⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),Z2792,Z3817⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4115,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1288,Z2255,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z541,(R u78 Z1543 78),Z2413,Z3306⟩,⟨Z903,Z1765,(R (R Z2616 u59 59) u179 179),Z3604⟩,⟨(R u85 Z1112 85),Z2027,Z2814,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3938,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R Z2855 u117 117)⟩,⟨⟨(R Z401 u80 80),Z4145,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1384,(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z595,(R u79 Z1585 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3351⟩,⟨(R u84 Z967 84),Z1905,(R (R Z2672 u20 20) u36 36),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,Z2156,Z2895⟩,⟨(R u78 Z486 78),(R u85 Z1487 85),Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z703 78),Z1614,Z2544,Z3475⟩,⟨(R (R u84 Z1037 84) u92 92),Z1958,Z2767,Z3753⟩⟩,⟨⟨⟨Z172,Z4077,Z172,Z172⟩,(R u57 Z1245 57),Z2201,(R u121 Z2939 121)⟩,⟨Z512,Z1527,Z2385,Z3294⟩,⟨(R (R u79 Z774 79) u80 80),Z1729,(R Z2589 u122 122),Z3524⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),Z2796,Z3824⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4121,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2262,(R u57 Z3111 57)⟩,⟨(R u79 Z545 79),Z1548,(R u79 Z2417 79),Z3310⟩,⟨(R u84 Z921 84),(R (R Z1787 u33 33) u36 36),Z2630,Z3612⟩,⟨(R u21 Z1131 21),(R Z2034 u36 36),Z2825,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1143 21),Z2051,Z2837⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R Z1339 u122 122),(R Z2273 u100 100),(R u121 Z3132 121)⟩,⟨(R u79 Z551 79),Z1560,Z2425,Z3316⟩,⟨Z926,Z1811,(R Z2641 u123 123),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,(R u121 Z2102 121),Z2869⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1393 u123 123),Z2335,Z3193⟩,⟨(R Z615 u92 92),(R u79 Z1591 79),(R Z2483 u80 80),Z3388⟩,⟨(R u84 Z972 84),(R u37 Z1911 37),(R u84 Z2680 84),Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1221 84),(R Z2168 u122 122),Z2908⟩,⟨Z495,Z1500,Z2367,Z3246⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2553,Z3496⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R Z2774 u53 53),Z3769⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4106 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u121 Z1265 121),(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨Z522,(R u78 Z1536 78),Z2399,Z3299⟩,⟨Z796,(R (R Z1735 u33 33) u36 36),Z2600,Z3550⟩,⟨(R u85 Z1105 85),Z2009,(R Z2802 u117 117),Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3929,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1157 85),(R Z2062 u100 100),Z2841⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1353,(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨(R u79 Z557 79),(R Z1574 u15 15),Z2429,Z3321⟩,⟨Z936,(R u37 Z1875 37),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z1202,Z2117,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1456 21),Z2346,(R Z3207 u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1597,(R Z2487 u80 80),Z3428⟩,⟨(R Z988 u81 81),(R u101 Z1933 101),(R u84 Z2688 84),Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z1225 84),Z2188,(R u57 Z2923 57)⟩,⟨Z499,Z1511,(R u78 Z2371 78),(R Z3259 u123 123)⟩,⟨(R u79 Z763 79),(R (R Z1653 u80 80) u92 92),(R (R Z2562 u58 58) u178 178),Z3503⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R Z2778 u53 53),Z3810⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z4112 u36 36) u100 100),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u121 Z1277 121),Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z534 u15 15),(R u78 Z1540 78),Z2409,Z3303⟩,⟨Z883,Z1758,Z2610,Z3598⟩,⟨(R u85 Z1109 85),Z2021,Z2811,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3933,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1167 85),(R u57 Z2070 57),Z2851⟩,⟨⟨(R Z375 u136 136),Z4140,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3166⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u79 Z1582 79),Z2444,Z3326⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1891 101),Z2652,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z1213 84),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z2887⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R Z2354 u14 14),Z3226⟩,⟨(R u78 Z650 78),Z1606,(R u121 Z2516 121),Z3449⟩,⟨(R u84 Z1028 84),(R u101 Z1938 101),Z2764,Z3747⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨(R u78 Z503 78),(R Z1521 u14 14),(R u78 Z2375 78),Z3291⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1657 u80 80) u92 92),Z2583,Z3519⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),Z2793,Z3820⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4116,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1293,Z2256,(R (R Z3104 u92 92) u122 122)⟩,⟨Z542,Z1544,Z2414,Z3307⟩,⟨(R (R Z904 u17 17) u20 20),Z1782,(R (R Z2618 u59 59) u179 179),Z3608⟩,⟨Z1128,Z2031,Z2815,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R Z2086 u33 33),(R Z2856 u117 117)⟩,⟨⟨(R Z403 u80 80),Z4146,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1389 u92 92) u123 123),Z2325,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z600,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3353⟩,⟨(R u84 Z968 84),(R u37 Z1906 37),Z2674,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2158,Z2900⟩,⟨Z488,(R u85 Z1488 85),(R u78 Z2359 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z705 78),Z1620,Z2545,Z3488⟩,⟨(R u84 Z1038 84),(R u37 Z1959 37),Z2768,Z3755⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4078,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u57 Z1248 57),Z2203,(R u121 Z2940 121)⟩,⟨Z515,(R u78 Z1529 78),Z2387,Z3295⟩,⟨(R (R u79 Z775 79) u80 80),Z1730,(R Z2591 u122 122),Z3525⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),Z2797,Z3825⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2265,(R u57 Z3112 57)⟩,⟨Z546,Z1553,(R u79 Z2418 79),Z3311⟩,⟨(R u84 Z922 84),(R (R Z1788 u33 33) u36 36),Z2632,Z3613⟩,⟨(R u21 Z1133 21),(R Z2036 u36 36),Z2826,Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
