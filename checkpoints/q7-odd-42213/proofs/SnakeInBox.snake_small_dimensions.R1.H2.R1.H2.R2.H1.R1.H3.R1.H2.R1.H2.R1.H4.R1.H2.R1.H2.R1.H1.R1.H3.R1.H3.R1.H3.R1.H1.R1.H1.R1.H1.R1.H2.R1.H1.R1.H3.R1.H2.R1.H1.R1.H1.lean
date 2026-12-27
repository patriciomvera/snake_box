import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2717448 : Store4 := (node (node (node (node (node (lf 57349) (lf 95507501207548606221221916) (lf 140202833862871) (lf 3260783)) (node (lf 1812111379) (lf 47833655336967) (lf 15906676909) (lf 1638472)) (node (lf 85837127663781805736230924) (lf 53331750412305) (lf 17114816731) (lf 85837127663781805736230924)) (node (lf 15906218125) (lf 16711885001) (lf 3391797) (lf 15906218125))) (node (node (lf 1105927) (lf 139100905906333) (lf 1585320401457250336) (lf 3441021)) (node (lf 14295408787) (lf 57729796874309) (lf 16040714415) (lf 139650862661696)) (node (lf 53328528793629) (lf 5704933395) (lf 2089087) (lf 53328528793629)) (node (lf 35737416605713) (lf 53332555767885) (lf 3424585) (lf 35737416605713))) (node (node (lf 1122313) (lf 864796144299262110) (lf 13134568226422340206628) (lf 138548129792016)) (node (lf 47830836371475) (lf 1794255) (lf 2023651) (lf 138552827412566)) (node (lf 161631296610310) (lf 990910679573217476) (lf 3252619) (lf 161631296610310)) (node (lf 3557187603) (lf 123709890928845) (lf 3490133) (lf 3557187603))) (node (node (lf 112710479126669) (lf 46734143692805) (lf 1071983720075411622) (lf 105563719991326)) (node (lf 118757323341960) (lf 1695823) (lf 1144050661371723990) (lf 118757323341960)) (node (lf 1532079) (lf 9076798001593970114710) (lf 3277083) (lf 1532079)) (node (lf 8120705077) (lf 69825498701911) (lf 3440993) (lf 8120705077)))) (node (node (node (lf 1204359) (lf 103916399665309) (lf 140202699612375) (lf 3359091)) (node (lf 7748434236364146507923) (lf 127007486189767) (lf 139104127590573) (lf 1867876)) (node (lf 990895282651873428) (lf 12396644407632502292496) (lf 2072701) (lf 990895282651873428)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 3309887) (lf 7449468967))) (node (node (lf 4764852231) (lf 69823350956091) (lf 123709958095056) (lf 3408255)) (node (lf 10537312389) (lf 12101532530700077023240) (lf 15973843120) (lf 125357748158536)) (node (lf 53330676293661) (lf 14295916691) (lf 14093884496544365527102) (lf 53330676293661)) (node (lf 1450159) (lf 53332555702301) (lf 3195211) (lf 1450159))) (node (node (lf 1122437) (lf 4362575905) (lf 129757741858980) (lf 1277980)) (node (lf 10671546515) (lf 7315529805) (lf 2056403) (lf 138553498501216)) (node (lf 126455515504774) (lf 990910679573102740) (lf 3416479) (lf 126455515504774)) (node (lf 12550824083) (lf 123709890863261) (lf 3424599) (lf 12550824083))) (node (node (lf 9961593105863934074886) (lf 125907840344261) (lf 57731273498697) (lf 125354929586206)) (node (lf 50029859676187) (lf 6375989319) (lf 16712122584) (lf 50029859676187)) (node (lf 7315267629) (lf 123709622509769) (lf 3522847) (lf 7315267629)) (node (lf 12685107355) (lf 69825498701855) (lf 3309923) (lf 12685107355)))) (node (node (node (lf 10000343173) (lf 106115557138589) (lf 122609976598687) (lf 3424633)) (node (lf 46732801122323) (lf 127008023109831) (lf 69826438291503) (lf 2080894)) (node (lf 86441664369572614550798358) (lf 123709085556937) (lf 1711436586065559612) (lf 86441664369572614550798358)) (node (lf 11879702671) (lf 9224371956933029675162) (lf 3506497) (lf 11879702671))) (node (node (lf 11208302727) (lf 11732417495893935505438) (lf 6913040483) (lf 85771570872336)) (node (lf 14295408773) (lf 7969930299079227113608) (lf 15839396016) (lf 139651399532616)) (node (lf 11611185285) (lf 1744981) (lf 1148555360443547838) (lf 11611185285)) (node (lf 11879686289) (lf 68725718556701) (lf 3342667) (lf 11879686289))) (node (node (lf 13490069641) (lf 106115624304816) (lf 1892455) (lf 117658213859356)) (node (lf 14429642887) (lf 14027432133) (lf 1728691) (lf 139653278580836)) (node (lf 96768164659336) (lf 1540278906820018198) (lf 3244303) (lf 96768164659336)) (node (lf 11363464594523139899412) (lf 139103053717661) (lf 3359067) (lf 11363464594523139899412))) (node (node (lf 927837190414786694) (lf 117111747289221) (lf 1621361843598295112) (lf 1474612)) (node (lf 120407194837147) (lf 14966989007) (lf 8523849851) (lf 120407194837147)) (node (lf 11879686309) (lf 16711885015) (lf 3162411) (lf 11879686309)) (node (lf 68723839311931) (lf 52232641437727) (lf 3457381) (lf 68723839311931)))) (node (node (node (lf 11074183301) (lf 139101174472861) (lf 53332689952801) (lf 3219847)) (node (lf 46732801122309) (lf 963883583378350214) (lf 16040911055) (lf 123158187999296)) (node (lf 999886538786652302) (lf 15101206729) (lf 139105000063164) (lf 999886538786652302)) (node (lf 12819226767) (lf 53332555816989) (lf 3227973) (lf 12819226767))) (node (node (lf 11208417415) (lf 140200686117039) (lf 1876069) (lf 105562780467216)) (node (lf 117110136348821) (lf 972891882211803272) (lf 811091) (lf 138552693194836)) (node (lf 15369281669) (lf 1531270608053633044) (lf 3162371) (lf 15369281669)) (node (lf 12953460881) (lf 139103322218715) (lf 3375445) (lf 12953460881))) (node (node (lf 42333143965709) (lf 1613893) (lf 13208364209916567371846) (lf 136349911810076)) (node (lf 14563860617) (lf 15906480325) (lf 16712130775) (lf 139654889193596)) (node (lf 11812503688) (lf 8191327264458147414166) (lf 3211543) (lf 11812503688)) (node (lf 103366241173652) (lf 53332690034775) (lf 3211615) (lf 103366241173652))) (node (node (lf 936845489248256136) (lf 1026937276964839556) (lf 1639370194458083372) (lf 125356405981236)) (node (lf 981886983952629915) (lf 13893165199) (lf 8523833403) (lf 981886983952629915)) (node (lf 12684992677) (lf 16711885013) (lf 3309867) (lf 12684992677)) (node (lf 68723839311917) (lf 123710025195735) (lf 3178861) (lf 68723839311917))))) (node (node (node (node (lf 141838207991812) (lf 106115557187765) (lf 123710025162911) (lf 3285391)) (node (lf 3422724115) (lf 56630687948871) (lf 16980484301) (lf 1736788)) (node (lf 121508719730843) (lf 53331750395977) (lf 17114816699) (lf 121508719730843)) (node (lf 8707709976289488437388) (lf 9150593986187843240136) (lf 3424565) (lf 8707709976289488437388))) (node (node (lf 1543577607) (lf 9298023808194401632412) (lf 1585320401323032608) (lf 3506557)) (node (lf 99516339626131) (lf 12101532530700077023300) (lf 140203773452495) (lf 116561655005256)) (node (lf 53328528793617) (lf 6107619411) (lf 1720444884832075870) (lf 53328528793617)) (node (lf 1369121227842879504) (lf 68725987057749) (lf 3457353) (lf 1369121227842879504))) (node (node (lf 1122439) (lf 1144019321196232862) (lf 13134550210374361710628) (lf 139647641436176)) (node (lf 47830836371463) (lf 14631420108) (lf 2023635) (lf 125359358771296)) (node (lf 11745419399) (lf 990910679573217428) (lf 3293443) (lf 11745419399)) (node (lf 1378133375302656018) (lf 139103322218709) (lf 3539285) (lf 1378133375302656018))) (node (node (lf 95118293049477) (lf 55531042086981) (lf 1108012517094375590) (lf 109961766567966)) (node (lf 14496743560) (lf 5436465223) (lf 2039929) (lf 14496743560)) (node (lf 12483674284) (lf 123709622509781) (lf 3326235) (lf 12483674284)) (node (lf 4228358203) (lf 53332690001951) (lf 3490145) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 139100906021045) (lf 122610245099679) (lf 3252619)) (node (lf 1220629) (lf 127008023060679) (lf 1135037413527748780) (lf 1884262)) (node (lf 990895282651824268) (lf 14027448521) (lf 68727732019293) (lf 990895282651824268)) (node (lf 7449600047) (lf 14967087323) (lf 3350935) (lf 7449600047))) (node (node (lf 2617434119) (lf 69823350956079) (lf 123709958062288) (lf 3441023)) (node (lf 12147990677) (lf 12101532530700077006856) (lf 130857723101360) (lf 126457259802696)) (node (lf 53330676293649) (lf 14698602707) (lf 140203773386943) (lf 53330676293649)) (node (lf 106114751783057) (lf 68725987057693) (lf 3244363) (lf 106114751783057))) (node (node (lf 13490004101) (lf 11806208975238779502624) (lf 125909249589412) (lf 105563585773596)) (node (lf 14429642899) (lf 6241755205) (lf 2056371) (lf 139653010145376)) (node (lf 11208532105) (lf 1761367) (lf 3449251) (lf 11208532105)) (node (lf 1482805) (lf 139103322218653) (lf 3473751) (lf 1482805))) (node (node (lf 87420906365063) (lf 125908377215173) (lf 66527500755017) (lf 136350046027806)) (node (lf 10404369013426366930962) (lf 7449731143) (lf 16712122584) (lf 10404369013426366930962)) (node (lf 4094009381) (lf 136904298930391) (lf 3211559) (lf 4094009381)) (node (lf 12819325083) (lf 69825364451415) (lf 3342691) (lf 12819325083)))) (node (node (node (lf 11074084997) (lf 139101174472885) (lf 140202699579551) (lf 3449251)) (node (lf 29139004465157) (lf 118211393151111) (lf 1648378493358686254) (lf 109964048269376)) (node (lf 86441664369572614550798350) (lf 14027432137) (lf 1711436585126035516) (lf 86441664369572614550798350)) (node (lf 12819226791) (lf 1810525) (lf 3522881) (lf 12819226791))) (node (node (lf 13355786375) (lf 106115691405471) (lf 194620404039779) (lf 86871082516496)) (node (lf 14295670933) (lf 936859236700815496) (lf 1007715) (lf 117661971955796)) (node (lf 15369347237) (lf 51132995510293) (lf 1148555359906676926) (lf 15369347237)) (node (lf 1450157) (lf 105181121531399715726917660) (lf 3391821) (lf 1450157))) (node (node (lf 13490069641) (lf 12953567420) (lf 61029942616135) (lf 123155772080156)) (node (lf 118208171532435) (lf 14832771277) (lf 1126035161941164210) (lf 138553901154406)) (node (lf 11812520100) (lf 1540282755446259734) (lf 3178773) (lf 11812520100)) (node (lf 103915996995749) (lf 9298167940976811344076) (lf 3391835) (lf 103915996995749))) (node (node (lf 927837191354310790) (lf 125908377182341) (lf 1941613) (lf 109963242962996)) (node (lf 120407060603027) (lf 16040730831) (lf 8389615707) (lf 120407060603027)) (node (lf 12685025453) (lf 123709622493385) (lf 3195179) (lf 12685025453)) (node (lf 68723570860085) (lf 69825364418591) (lf 3359079) (lf 68723570860085)))) (node (node (node (lf 13221666949) (lf 103915996946589) (lf 1585320401457348688) (lf 3375485)) (node (lf 10182836931262867980292) (lf 1035941177416278150) (lf 16040911023) (lf 125357211287616)) (node (lf 999903581552459926) (lf 1728595) (lf 139104999932092) (lf 999903581552459926)) (node (lf 16040583343) (lf 68725718605909) (lf 3227975) (lf 16040583343))) (node (node (lf 13355901063) (lf 140200686117023) (lf 59930162520133) (lf 109960827043856)) (node (lf 117110136283269) (lf 181425459019852) (lf 679987) (lf 139652204838996)) (node (lf 125906229502117) (lf 1531274456545656852) (lf 3187075) (lf 125906229502117)) (node (lf 1581233) (lf 123709890977949) (lf 3391829) (lf 1581233))) (node (node (lf 86321394720901) (lf 46734412161093) (lf 13208337187768711561254) (lf 138548935098396)) (node (lf 14563844233) (lf 13758931085) (lf 17114783975) (lf 14563844233)) (node (lf 163831125229612) (lf 9076798002144061571222) (lf 3227927) (lf 163831125229612)) (node (lf 99517749035156) (lf 69825498701915) (lf 3318163) (lf 99517749035156))) (node (node (lf 936845489248239752) (lf 1630279) (lf 1639378441399271468) (lf 126455917625396)) (node (lf 1286173) (lf 16040714383) (lf 17114833147) (lf 1286173)) (node (lf 15906218149) (lf 136904298930377) (lf 3326251) (lf 15906218149)) (node (lf 68723839311901) (lf 140202833862875) (lf 3309933) (lf 68723839311901))))) (node (node (node (node (lf 1106053) (lf 106115557187741) (lf 140202833862863) (lf 3342703)) (node (lf 1812127763) (lf 12027736546106405347334) (lf 16980484269) (lf 1753174)) (node (lf 103914386137229) (lf 53331750363153) (lf 16846119099) (lf 103914386137229)) (node (lf 1433647) (lf 1794139) (lf 3506485) (lf 1433647))) (node (node (lf 1543626759) (lf 9298010295745849426076) (lf 1013431976714764496) (lf 3359103)) (node (lf 117108525670547) (lf 12101424440460528091144) (lf 140203773452463) (lf 117661166649416)) (node (lf 53330676293663) (lf 14430150867) (lf 1720444884831944766) (lf 53330676293663)) (node (lf 12953460911) (lf 53332555767837) (lf 3490121) (lf 12953460911))) (node (node (lf 13490004103) (lf 1581121) (lf 13134568226422339960868) (lf 86871887822876)) (node (lf 1252017190627065862) (lf 5436448837) (lf 2023603) (lf 126458870415456)) (node (lf 15503581351) (lf 972894631594852500) (lf 3326211) (lf 15503581351)) (node (lf 12550840499) (lf 123709890928797) (lf 3359063) (lf 12550840499))) (node (node (lf 918828891648401540) (lf 11953940561512800755716) (lf 1108016365720617126) (lf 116558836432926)) (node (lf 14496727176) (lf 6376005711) (lf 25233924200) (lf 14496727176)) (node (lf 3288703013) (lf 119311441764553) (lf 3522845) (lf 3288703013)) (node (lf 4228341811) (lf 69825498701903) (lf 3514795) (lf 4228341811)))) (node (node (node (lf 1409359877) (lf 139100906021021) (lf 140202699612319) (lf 3375481)) (node (lf 29139004465171) (lf 118210990497927) (lf 1957999) (lf 2031736)) (node (lf 1302559) (lf 15101206735) (lf 1711436586065690716) (lf 1302559)) (node (lf 11879702695) (lf 16846135515) (lf 3375425) (lf 11879702695))) (node (node (lf 4764917767) (lf 69823350956063) (lf 123709823844560) (lf 3506559)) (node (lf 14295474325) (lf 119310502125765) (lf 130857723101360) (lf 136352864600136)) (node (lf 1351717) (lf 14430134419) (lf 1148555360443678942) (lf 1351717)) (node (lf 12953460911) (lf 68725718556749) (lf 3260747) (lf 12953460911))) (node (node (lf 13490004101) (lf 106115691421873) (lf 1062975421309026468) (lf 109961632350236)) (node (lf 10671546503) (lf 7315497029) (lf 1859795) (lf 126459138850916)) (node (lf 11879637129) (lf 1540282755446358086) (lf 3514795) (lf 11879637129)) (node (lf 4094074901) (lf 139103053717709) (lf 3490135) (lf 4094074901))) (node (node (lf 96217938927759) (lf 117111478853765) (lf 66527500738633) (lf 138549069316126)) (node (lf 87421711769747) (lf 7449731087) (lf 2040024) (lf 87421711769747)) (node (lf 7315234853) (lf 15101272279) (lf 3309863) (lf 7315234853)) (node (lf 9224227824150620029082) (lf 52232909938719) (lf 3375461) (lf 9224227824150620029082)))) (node (node (node (lf 13221568645) (lf 106115557073053) (lf 1843297) (lf 3506553)) (node (lf 46731190509573) (lf 127008023044231) (lf 1648386740299874350) (lf 116561118134336)) (node (lf 86441664369572614550765582) (lf 15101206733) (lf 139104127525053) (lf 86441664369572614550765582)) (node (lf 11745419407) (lf 53332555817045) (lf 3547567) (lf 11745419407))) (node (node (lf 11208351879) (lf 140200686117051) (lf 15504023779) (lf 98965710602256)) (node (lf 99516339626117) (lf 972888033719779464) (lf 1007699) (lf 126458065109076)) (node (lf 12148056197) (lf 1531274456545771588) (lf 1148553160883421374) (lf 12148056197)) (node (lf 106114751766673) (lf 105181121517887267174711324) (lf 3178833) (lf 106114751766673))) (node (node (lf 1646729) (lf 12953567408) (lf 61029942616103) (lf 125354795368476)) (node (lf 963857191810515078) (lf 15906513101) (lf 17114800375) (lf 139653412798566)) (node (lf 11141415048) (lf 122609976533143) (lf 3227925) (lf 11141415048)) (node (lf 103915996881045) (lf 9298167940976811278492) (lf 3178845) (lf 103915996881045))) (node (node (lf 792713258540826760) (lf 954875284611965060) (lf 68726792429645) (lf 116560312827956)) (node (lf 102815008776339) (lf 14027448463) (lf 8389615675) (lf 102815008776339)) (node (lf 11879686285) (lf 15101272277) (lf 3244331) (lf 11879686285)) (node (lf 35738221977645) (lf 105785658228184424664121374) (lf 3457383) (lf 35738221977645)))) (node (node (node (lf 13221798021) (lf 139100905971885) (lf 1585320401457348640) (lf 3391869)) (node (lf 10537312403) (lf 1646665) (lf 17114718415) (lf 126456722931776)) (node (lf 8191210140077751713934) (lf 5839167571) (lf 1139548160517701820) (lf 8191210140077751713934)) (node (lf 16040452239) (lf 51133398294557) (lf 3375433) (lf 16040452239))) (node (node (lf 13356032135) (lf 140200551866527) (lf 59930430971973) (lf 116557896908816)) (node (lf 7822230220957683957892) (lf 1695949) (lf 1666398938913718322) (lf 126458199326806)) (node (lf 1026919682631049348) (lf 121510599237829) (lf 3195139) (lf 1026919682631049348)) (node (lf 1450129) (lf 139103053766869) (lf 3424597) (lf 1450129))) (node (node (lf 95117487743109) (lf 55530505183301) (lf 1108016365720846534) (lf 98966650126366)) (node (lf 10067542152) (lf 15906611405) (lf 17114783959) (lf 10067542152)) (node (lf 1433773) (lf 9076770979996205891734) (lf 3326231) (lf 1433773)) (node (lf 846776247694688404) (lf 53332690034719) (lf 3375457) (lf 846776247694688404))) (node (node (lf 1204243) (lf 47834058006599) (lf 16980484325) (lf 138550545711156)) (node (lf 51129237069845) (lf 1712209) (lf 16980599003) (lf 51129237069845)) (node (lf 12684992653) (lf 15101272265) (lf 3211569) (lf 12684992653)) (node (lf 68723570810925) (lf 123710025195679) (lf 3211631) (lf 68723570810925))))) (node (node (node (node (lf 1204357) (lf 139101174472891) (lf 123710025097375) (lf 3482023)) (node (lf 10403111059) (lf 118211393167559) (lf 15906480301) (lf 1835104)) (node (lf 990878240020267148) (lf 12396576851988690042896) (lf 1144052860663316666) (lf 990878240020267148)) (node (lf 7449485359) (lf 6376104027) (lf 3178813) (lf 7449485359))) (node (node (lf 2617368583) (lf 1564735) (lf 123709958095064) (lf 3383707)) (node (lf 117110136283283) (lf 12101532526851584983048) (lf 16040960209) (lf 123158724870216)) (node (lf 53328528777233) (lf 14698586323) (lf 1720444884026638398) (lf 53328528777233)) (node (lf 11879702673) (lf 68725987057741) (lf 3162443) (lf 11879702673))) (node (node (lf 9731907717) (lf 35738356260897) (lf 129757741859012) (lf 98966515908636)) (node (lf 1252047976952643590) (lf 6241787981) (lf 2056419) (lf 136354475212896)) (node (lf 15503515783) (lf 990909030104334484) (lf 3350935) (lf 15503515783)) (node (lf 12148170899) (lf 139103322218701) (lf 3408215) (lf 12148170899))) (node (node (lf 918828892453707908) (lf 117111747322053) (lf 66527500755045) (lf 123155906297886)) (node (lf 32437673631771) (lf 7449747535) (lf 2040054) (lf 32437673631771)) (node (lf 3288702989) (lf 14564384981) (lf 3359007) (lf 3288702989)) (node (lf 12819341499) (lf 53332689936415) (lf 3539297) (lf 12819341499)))) (node (node (node (lf 4630683653) (lf 106115557138605) (lf 140202699579599) (lf 3408249)) (node (lf 46731190509587) (lf 127007083520135) (lf 69826438291535) (lf 2064508)) (node (lf 34636696870935) (lf 14027448465) (lf 1711436586065690684) (lf 34636696870935)) (node (lf 12819243183) (lf 14832853147) (lf 3408193) (lf 12819243183))) (node (node (lf 10134560903) (lf 69823216705567) (lf 1859683) (lf 3539327)) (node (lf 12147925125) (lf 972891882211819716) (lf 15973613744) (lf 138551887888456)) (node (lf 12148121765) (lf 14698569875) (lf 1148555360443678910) (lf 12148121765)) (node (lf 12953460909) (lf 51132995575837) (lf 3293515) (lf 12953460909))) (node (node (lf 1187977) (lf 106115624304816) (lf 129757741613220) (lf 116558702215196)) (node (lf 14429708439) (lf 100344827939109294114897932) (lf 1859763) (lf 138553766936676)) (node (lf 11879620745) (lf 1540282755446358038) (lf 3383707) (lf 11879620745)) (node (lf 33538661720085) (lf 121510330736797) (lf 3539287) (lf 33538661720085))) (node (node (lf 113810124972175) (lf 125907571875973) (lf 1621361843598311524) (lf 139648580960286)) (node (lf 102815008792731) (lf 14027448519) (lf 2056315) (lf 102815008792731)) (node (lf 7315365933) (lf 14564384969) (lf 3326247) (lf 7315365933)) (node (lf 1548349) (lf 69825364418639) (lf 3391845) (lf 1548349)))) (node (node (node (lf 13221601413) (lf 139101174472877) (lf 53332690051153) (lf 3187075)) (node (lf 46732801187861) (lf 1035945575865450695) (lf 17114718439) (lf 117660629778496)) (node (lf 87421577519247) (lf 14027432081) (lf 139105000063196) (lf 87421577519247)) (node (lf 16040452263) (lf 68725987057755) (lf 3178821) (lf 16040452263))) (node (node (lf 13355835527) (lf 106115691307167) (lf 15436906723) (lf 1179664)) (node (lf 117108525670533) (lf 972891882211819656) (lf 1007667) (lf 136353669906516)) (node (lf 15369412773) (lf 1531274456545771540) (lf 9408965512754617893054) (lf 15369412773)) (node (lf 12953460909) (lf 123709890978005) (lf 3293521) (lf 12953460909))) (node (node (lf 24740957921293) (lf 12953551024) (lf 61029808365639) (lf 126454307012636)) (node (lf 10134659209) (lf 14832738501) (lf 16712130791) (lf 139654620758136)) (node (lf 11812520072) (lf 9076798002144061571270) (lf 3326229) (lf 11812520072)) (node (lf 103366241173668) (lf 1826911) (lf 3277149) (lf 103366241173668))) (node (node (lf 936828446616682632) (lf 1026932878649892996) (lf 68726792429613) (lf 123157382692916)) (node (lf 837756402579759250) (lf 14966972615) (lf 8523833435) (lf 837756402579759250)) (node (lf 15906250925) (lf 14564368585) (lf 3260715) (lf 15906250925)) (node (lf 68723839311925) (lf 105785658223678075989245982) (lf 3260777) (lf 68723839311925)))) (node (node (node (lf 7231862348606289805445) (lf 139100905971869) (lf 12986944728738600452128) (lf 3416479)) (node (lf 12147925139) (lf 57729796874311) (lf 17114718383) (lf 136352327729216)) (node (lf 18144022470673) (lf 6107603027) (lf 139104060407996) (lf 18144022470673)) (node (lf 1450033) (lf 68725718605853) (lf 3408201) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 140200551768223) (lf 13134568226422340206660) (lf 136349106503696)) (node (lf 1237015) (lf 1794253) (lf 2056439) (lf 136353804124246)) (node (lf 1368103) (lf 121510330671253) (lf 3227907) (lf 1368103)) (node (lf 12953460881) (lf 121510733455517) (lf 3473749) (lf 12953460881))) (node (node (lf 95118293082253) (lf 55531042054213) (lf 1108016365720846502) (lf 1294366)) (node (lf 14496743572) (lf 15906480269) (lf 16577781975) (lf 14496743572)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3244315) (lf 1532077)) (node (lf 103366241058964) (lf 53332690001999) (lf 3408225) (lf 103366241058964))) (node (node (lf 1543675923) (lf 56630687899719) (lf 15906676941) (lf 1572928)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 16980598971) (lf 85837127663781805736280084)) (node (lf 15906349229) (lf 16711950553) (lf 3309875) (lf 15906349229)) (node (lf 68723570810909) (lf 123710025162959) (lf 3244399) (lf 68723570810909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3236dc27f0699 0x77a141c28307be 0x149205ac0b5026a 0xc741a746dd89e2) (w 0x8d411c81628dbf 0x1b8625a8524846b 0xd5a371c61f0bdd 0x1712372c4dd081e)) (q (w 0x16762ce86e78c4e 0x177c374c61f0c39 0x130c264852c8dd7 0x11f400d82768993) (w 0x13f428b83410686 0x13ec28b46ed864e 0x1bc618e83368ddf 0x1bce06784dd06b5))) (q (q (w 0x186c37ac6270c49 0x13c41f985110a4a 0xd64261835e8def 0xd7e1ff828706b3) (w 0x2ec37cc26d0689 0x19f423e86788df7 0x1bf625f85168cfb 0x8ce119823702c5)) (q (w 0x8de1bc83810d45 0x8dc35683770d6d 0xe041bf86a6846f 0x1b1c1be86ac8d4f) (w 0x189c30646a78d4e 0x13ec28d46c78c4a 0x1c0605983428dff 0x1c0e2e286270b71)))) (q (q (q (w 0x12f62a786090979 0x1bfa304c6190b51 0x189c2ee47058426 0xce2312c6250e0f) (w 0x177c20f47098e06 0x12e4221441f8a92 0x1c3630f85ba8e17 0x11f4223470f8bbe)) (q (w 0x1a4c1bb86948e23 0xd3438385c48e27 0x1c5614584628e0f 0x16ea2f1c5e50bc5) (w 0xa2c1ae441f883e 0x1c6627885228e2f 0xcea38dc6130b79 0x99c1a0441f883e))) (q (q (w 0x1c7e27d85188e3b 0xd62390c12f02c5 0xddc3414723851a 0x156406247258d02) (w 0x191c059864e8e4f 0x1ca626281d88c8f 0x10b2395c1bb04ad 0xdf4329472d8632)) (q (w 0x2cc341472f8c9a 0x11f428f47318ce2 0x15e42ed85ae8e67 0x13a239ac15b0576) (w 0x71c0ec44e989b2 0x2a39cc0a70e6f 0x8ec12a473b851a 0x56c2a3857a8e7b))))) (q (q (q (q (w 0x1cfe19283428af7 0x146a3a0c03d02a9 0x104c3794743843e 0x156e305855a8de7) (w 0x191c05580ad0ce9 0x19d61e883428c8f 0xb4615a82d1056d 0x58a2aec5470ab9)) (q (w 0x187c2c0417182e2 0x1d16241851e8b03 0x1d1e1b783810d7d 0x1d1c35683710d49) (w 0x17c430385be8d4b 0xd223a3c4430672 0x29613383cf014a 0x18423a4c5e50b81))) (q (q (w 0x1c34307474b8c26 0x1c8e1fc87228e9b 0x14922f9c6270be5 0xf1c212474f89ee) (w 0x1d4e23e84a88ea3 0x90a2bcc57902b5 0x1d0a3aac1e70326 0xb5c16147578796)) (q (w 0x10b417b838b0eb3 0x3cc1c8438b8856 0x1d3427240f3865e 0x1d760dd82548eb7) (w 0x3443afc0cb0015 0x1d8e0dd81568ec3 0x18823b2c21904ad 0xeac28847678c26)))) (q (q (q (w 0x1dae1c684d28ed3 0x3923b6c2730689 0x1414269476f8152 0xaec30485fc8a0b) (w 0x184c2e447718926 0x16823bac62b0ee7 0x13ec29645a18c26 0x15d4305853e8eef)) (q (w 0x8740b147798006 0x11cc287477b8416 0x1bae37585108efb 0x182c2d5477f8846) (w 0x1e0e1f0834c8f03 0x836106822102c5 0x1512110c6250a49 0x71c04445458a8e))) (q (q (w 0xcd425c843e8a8f 0x17be2a485bb0bde 0x17323c2c6e70c35 0x13bc29245cd8bca) (w 0x91c36e44ef844e 0x186c315841d0a22 0x17242a7854b0bba 0x13c418e834d0b8a)) (q (w 0x13c428642478746 0x1e1e27e84d28a9f 0x1e261d28097066d 0x14423c5c4d709cd) (w 0x1c1c20e478d89e2 0xbbc24382c28e0f 0x10723c7c4af0952 0x140c0b146eb8dd6)))))) (q (q (q (q (q (w 0x16962f285a48f23 0x95c12a82150465 0x1e4e12f83348bcb 0xcec3cac71b0c41) (w 0x112c23982590a1a 0x12d419b47978892 0x153431085c10a22 0x15362c185850a96)) (q (w 0x14fe2a0853f0005 0x15062a585bd066d 0xc7419b87030f05 0x12bc16a848a8a97) (w 0x97c33c448b8952 0x15ec30245838ce6 0x1a2412f86808b7b 0x1816166850c8b83))) (q (q (w 0x56a3ccc14502c5 0x15d40ad47798ef2 0x1e6e3ca83368aeb 0xaea3cec4b3087d) (w 0x80c0b145ab8b56 0x86c10481628f3f 0x1e8625a85108437 0x15242dd861d066a)) (q (w 0x103407883908a93 0x5e40ec40f18a02 0x168e30385a2881b 0x14922ddc4890891) (w 0x14e4001461d896e 0xe9420e45398a76 0x91e1f082468a77 0x1e0a3d1c4fb0a5d)))) (q (q (q (w 0xe9432447a5863a 0x124c11485bc8f4f 0x1ea629185250316 0x222139c2730895) (w 0x8f429b47ab81da 0x25c1d2854a8a6f 0x1ebe1b884ea8f5b 0x13b23d8c38109d5)) (q (w 0x10415447b38702 0x7fc09086ea8f6b 0x62c2de84928f6f 0x1b740b781f305ce) (w 0x1434288841b0a46 0x184c30d85dd0c56 0x1e942e285c90c4e 0x16f61f083a309e2))) (q (q (w 0x172605f804101b9 0xfdc15d86090bb1 0x14de281853687ef 0xd42304c05501c9) (w 0x83c3cf4613817e 0x1ee61bf84ec8f3f 0x1eee28987950669 0xc941a247bd84be)) (q (w 0x1f0631385ec8f7f 0x1f0e1f9822d0a49 0x1f1625782d50951 0x14a20cac19500e5) (w 0x13a2294c4590966 0x1b403c436b86d6 0x13a61d8833680db 0x39e07380e90e69))))) (q (q (q (q (w 0x816102821502c5 0xec43cdc79b0a21 0x124439a47c789e2 0x16741534491891e) (w 0x1f2601880e28b3b 0x10b23e5c1ad04a9 0x1f3e1e387cd8622 0x8ca3e8c4730a31)) (q (w 0x1f4e1298257036e 0x10aa2fac6070be9 0xffc21547d5861a 0xeec21347d7861a) (w 0x1c0c19a43bb87f2 0x1b641f9866c8e07 0x181c2f8466d8d82 0x38c00880de8be3))) (q (q (w 0x1b0605581de8c0f 0x7623ecc18d04a9 0x22c3edc51b0996 0x1f7619a83390726) (w 0x4b426587d10889 0x18423e8c1df03b2 0x184627285110ece 0x1b9c306476789e2)) (q (w 0x9fc27283530fbf 0x1f8e1d887668fc3 0xd3a363c6c709c9 0xc743f2c4e50fbe) (w 0x7b607781ec8fcf 0xcda3f4c6c70db9 0x14623a6c4e50e9a 0x1f042e247eb88fa)))) (q (q (q (w 0x9fc12f83510886 0x63c0b845c58862 0x1f06059834482e3 0x118a3f6c4cf03ad) (w 0x133c0ed47ef89b6 0x1fce19287c08fe3 0xa3fac319095d 0x15c07345458a8a)) (q (w 0x15e08f80ff0202 0x1bda073c3f906b1 0xec428840ff845a 0x1bde1d88512823f) (w 0x1fde18e875b09d1 0x1392206c40d03b5 0xec407f47f98c1e 0x16542c947fb83f6))) (q (q (w 0x9fc218845a8b27 0x1f0c3ba834e8ffb 0x14ba3bac4f107e6 0xc6415b47ff8f22) (w 0x200e11982549003 0x201610b820702c5 0x892403c09709d1 0x1172404c15d02c2)) (q (w 0x16542b4480b886a 0xdee1bd84ec8ad3 0x1922406c4f10f85 0x1e42407c68f03f6) (w 0x204629a8531093e 0x99415d87810b31 0x83c0db82568b33 0x58c11e85308f03))))))) (q (q (q (q (q (q (w 0x12fc29a48138f22 0x71c06a45338a66 0x65601a81948a6b 0x1fca1afc36906bd) (w 0x11a43fe47f386ce 0x1ede1d587b68ffb 0xa2a1c5430005 0x15c40ad40038a7a)) (q (w 0x15c62b9815a8a7b 0x70a0adc57702b5 0x169c15d41c38afe 0x15de2d482ba8ae7) (w 0xaea2bfc5ad0575 0x16c415d45a78b5e 0xb3e2d982ce8577 0xe222d4c5d10711))) (q (q (w 0x17ac21943898ba6 0x10ce2f484328b5b 0x16a22b3c6270acd 0x187c16745a98c4e) (w 0xe2630f8388859f 0x14f22b2c5950ac9 0x185c2b9453d8c2e 0xe30c80028ae7)) (q (w 0x15da2b8c6190ae1 0x182c2aa45778c32 0x1656305859a8aab 0x17da2cdc6030c01) (w 0x180c0ad45af8c06 0x15fe301857e82b7 0x150a2d8c5db0b6d 0x176c2d345438bb6)))) (q (q (q (w 0x158e2c585628b4f 0x155a2b7c58b0add 0xafc37645578b16 0x16ce23587e08b17) (w 0x11322dbc4690b89 0xae2226c51308e6 0x88a2e2c31904de 0x76c22481c50902)) (q (w 0x174609b87f103be 0x174e1fd84050585 0x140c206822303b1 0x71c0ed440d8996) (w 0x78433845db826e 0x17ae24b84a88bd3 0x1ddc298819b0481 0x8b434845f789f6))) (q (q (w 0x19a423686628c03 0x1a2423686808c07 0x185e18684248c17 0x110a30cc3290015) (w 0x22c25c81df025a 0x1c34371833b066a 0x189e27d85308c3f 0x6ae0da81ab02c5)) (q (w 0x1d3a376c227049d 0x132c28e474f87b6 0x14761ee841c8997 0x2220f6c1c503d9) (w 0x71c069c32d01a6 0x1072051c0a301da 0xe5419a47e18c4a 0xe541ed841c902b))))) (q (q (q (q (w 0x206626e8626902f 0x8ee348823b0cbd 0xcda40dc3950a39 0x177438686f50dc2) (w 0xb0a40ec41d0bbe 0x10ec25e481f8812 0x208e27f851a9043 0x1b9216ec2dd0a35)) (q (w 0x8bc2924825850e 0x8062c38200845f 0x1442208c41106b1 0x17e423d458789ea) (w 0x15cc2da447b8ae6 0xd5a413c3070b6b 0xd6a414c4df0516 0x161a415c32506ca))) (q (q (w 0x1e7428641f183e2 0x116a162c475058a 0x84432d479d805a 0xac3ce482d8426) (w 0x1e7624b84ae8057 0x20be11484f90a49 0x20c624b828b08b9 0x2a419c4310055)) (q (w 0xb5c1ea4835803a 0x12743bb4837868a 0x874242871e9073 0x169c2fd84789077) (w 0x20fe23984b0907b 0x2042420c1f90ef1 0x8d43ff4811846a 0x20a23ffc1b7035a)))) (q (q (q (w 0xada414c365064a 0xc4c16148438516 0xb5c13b48458616 0x29c423c343068a) (w 0x13fc28c4007800e 0x1f863f086dc9093 0x20643bb819b1025 0x126c232484b9076)) (q (w 0x1dec2428518909b 0x964153484f82c6 0xd0c3ac834490a3 0xf941ed85aa8eb3) (w 0x205618f881490a7 0x58a42ac3ab0839 0x1a3a42bc1b7035a 0x7bc2a448598746))) (q (q (w 0xa1c161485b8c3e 0x217e053800a90bb 0xad237dc3250df5 0xaba430c2d104f2) (w 0xcda431c2b7002a 0x219e20e88658e1e 0xe4c1d287430c91 0x21a6196800a8e87)) (q (w 0x189620e86250a45 0x1bbe24183cd0ddd 0x21ae24f823f0a5d 0x21b605c821b03b1) (w 0x97612e8475087d 0x10fe0d981a902c5 0x21be24b84ab0a6e 0x1ec035805b0015)))))) (q (q (q (q (q (w 0x17f424a406b80f2 0xf9e1f38420892b 0x20c2438c40906ad 0x12d4308483189ba) (w 0x21ce3a584e48c23 0x21de20e88758bc2 0x18523d7c4d90f5d 0x14ea43cc41d0bc6)) (q (w 0x664038487b8252 0x1d32038c11b0232 0x2bc072474d863a 0x11f428b487d8096) (w 0x220623584e490ff 0x1fe612f885b0ff1 0x1ffe26d84970ffd 0x21da3dbc4f10f6d))) (q (q (w 0xfa43db48838756 0x2216022800a8f6f 0x14ea443c0cd01c5 0x11f438f488990ea) (w 0x1e0411a82529117 0x1cde04f8736911b 0x392447c8750845 0x392448c0df005e)) (q (w 0x33c06f4893802a 0x225e3f8844a912b 0x9923edc21f0fb5 0x1b6a132c5390b2e) (w 0x11222cbc25f0e06 0x139a09dc4810276 0x1834272470389aa 0x226e1c988769133)))) (q (q (q (w 0x1fe244ec4350891 0x10d422347f988da 0x11cc17e84ac913f 0x886110841c9143) (w 0x139a0b6c16d08f5 0x1d1a23dc47d0dfa 0xc6425846fd84be 0x229612f833a9147)) (q (w 0x5c2453c3190855 0x5c612b825303d6 0x21ea454c0490edd 0x127c299487b87c2) (w 0x22b61ba87009157 0x22be05b826d0691 0x136c251828908b9 0x22ce09b81de9163))) (q (q (w 0x22d626d84970a59 0x1bce19283670de5 0xd72437c4db10dd 0x86428f48b789be) (w 0x22ee17e84289173 0x38245ec1bb0ec9 0x137c38b48bf80aa 0x5c60b881de8e2f)) (q (w 0x1462460c26b0689 0x122624484fb042e 0xd72461c37909d9 0x37a462c35b05ee) (w 0x13c06e48c786fe 0xd0c16b83449193 0x20de41b83429197 0xd12466c04901c9))))) (q (q (q (q (w 0x49420e48cf9126 0xd5c01d835a91a3 0xa4e14983588077 0xd72469c47d0891) (w 0x10c0ab435d8072 0xd9c056867491ab 0x8cc1274675864a 0x236605980dc91af)) (q (w 0x106a46dc3770c11 0x51c3f748dd85fa 0xac23f7c28f086a 0x12c246fc31104d2) (w 0x84c39548e18376 0xd7c39182c291c7 0x54c0c982548e47 0x11f442448e58352))) (q (q (w 0x239e0c784ac9093 0xffc149c0d10525 0x171602585c491d3 0x34414688df0e45) (w 0xca44604723808a 0x237e21a844a9183 0xe42475c1b904ad 0x14ca1c8c3fb0a02)) (q (w 0x1192476c2f105e6 0xea477c4df0516 0xcb438b48f18656 0xc5c030807a8e2f) (w 0x23d618584ae91e7 0x1db247bc4a10951 0xf8c20e476d8162 0xa6c1ab48f98242)))) (q (q (q (w 0x23f61f1870691f7 0x55247fc0ab0211 0x1d6c19a4901828e 0x2cc1b3873e9207) (w 0x241623684e48e7f 0x176a483c32b06b5 0xc6415c4909813e 0x230605088c09217)) (q (w 0x382486c0550571 0x220a487c0150036 0x15407149118242 0x101441c491386fa) (w 0x7b611e81ec9073 0x245604f80af0015 0xd641ad829510d1 0x7140eb486989be))) (q (q (w 0x6a40ab4917826e 0x136c22e4919828a 0x125c26d84649237 0x5640c68154923b) (w 0x116c0c48140923f 0x2642a2492188b2 0xe8c2a449238122 0xca40538546924b)) (q (w 0x151e0f38162814f 0x249e28d851702fe 0x6600c801102a1 0x21c626e832b10e1) (w 0x1da627881ff0ed1 0x10820fec1fd0a21 0x1c72494c3050246 0xb8c142471d8782)))))))) (q (q (q (q (q (q (q (w 0x16de18e85b685c7 0x24ae1d581fb0dd5 0x17fa37dc3650df5 0x11f444e492d8b2a) (w 0x125c26d87a2913b 0x24c616682a2925f 0x9d2499c0af03bd 0xf8429142d985b2)) (q (w 0xe8c378493589e2 0x24de18284228de3 0x122a426c1451099 0x8d43e54939892e) (w 0x1f2e44687810f3e 0x1cb2446c49d11e9 0xdf4304472d86fa 0x37402a838291eb))) (q (q (w 0x127c402438381be 0x1b60d3806c9277 0xed249ec2f10859 0x32c38b43b5858e) (w 0x24fe00e82748e2f 0x250624183150961 0x139a460c3771181 0xdbc38b494389b6)) (q (w 0x20ce23388328e2f 0x23fa2e2c37d0b89 0xef42c548ff8422 0x103627d840c8b17) (w 0x1192391c36f0e45 0x1a230c4610982 0xb1c16240078652 0x119626e884a858b)))) (q (q (q (w 0x212e15a801b10c1 0xe561ca83a10575 0x2e61e880b90fb5 0x87c27380ab0e51) (w 0x251621b84d28fb7 0x112416bc2d7127d 0x24fe23e847b088e 0x171c38687930d36)) (q (w 0x9fc1d2831d0f06 0x1a8434c86950d26 0xdfc1bc83810d3a 0x1a5c26084d709aa) (w 0x192c3d784e709da 0x10c00546998fb6 0x10c413f84588fb7 0x121410e851e88b3))) (q (q (w 0x2400280bc843b 0x15dc2ec83f4817b 0x176613f835087eb 0xd0a05dc0bb10bd) (w 0xab605d8347055a 0x217e26e832b06c1 0x1c341d686050669 0x3c42046058dd2)) (q (w 0x1c3419b83350a22 0x154c04d48418dd2 0xdd407245398a72 0xc14093888e8aa7) (w 0x9340ac49478756 0x12409a81df0eba 0x6ec0a8424d8166 0x76c0e3800b0072))))) (q (q (q (q (w 0x9de13b83468ebb 0x1f2c28382bf071a 0x23521c6c2030426 0x2512283c0390376) (w 0x1e7c3e5891909c2 0x1d740e98367071a 0x9341bb837901b2 0x141c00541d38166)) (q (w 0x74e12681d30652 0x2c01c885702a1 0x3640e98909026e 0x3720e9c203049a) (w 0x24241c6c00b0086 0x13860e9824d0166 0x3e415f838f04ed 0x236207cc329014e))) (q (q (w 0x200c07c427783a6 0x215c13b80430016 0x80c10881d309c2 0xddc12680b3041e) (w 0x50c0a840f98e56 0x9de064800a83a7 0x235400542bf819a 0x53c072438f849a)) (q (w 0xe3c02a800689c3 0x3e4270813702ae 0x74c0b1438f8166 0x71c005804310ae) (w 0x77c0ed820f0406 0x3920e9c24d0166 0x74c07c80b30296 0x191207cc1d3071e)))) (q (q (q (w 0x18c20a5c633024e 0x52e0a581210246 0x14420e9c93d084d 0x5f42a341f983f2) (w 0x46408381090332 0xcc1ac41198236 0x13341a3411b805e 0x1084163841c82fb)) (q (w 0xde41b386be8407 0x108417e84ae849b 0xd660cf848d068f 0x13ac1c7c4d70d15) (w 0x163c1ac824a89c3 0x4942c285810bc6 0xd6611683e90a4e 0x3ac3c483710d65))) (q (q (w 0x44c3c18085049a 0x15a438686e7022a 0x10842f385df0bba 0x124c18082eb05da) (w 0x1d3c29386e109c2 0x2161f4852509f2 0x8de11b86db0d65 0x8da126c3951039)) (q (w 0x934276837906e2 0x124410185dd0dce 0x4940d18085091e 0x15ec0f0874f0dc2) (w 0x15842b885fd0afa 0x13e4293818702b6 0x59411683e90a4a 0xfa430e835903a2)))))) (q (q (q (q (q (w 0xde43414085845a 0xe042e0416589da 0xce41c9868f08f6 0x178c2c7870d083a) (w 0x1b84276824b0b22 0x49404281650dba 0x2a042c22d07d2 0x1a320d1c09d0152)) (q (w 0x1a2a042c1e1010a 0x151211bc68908ce 0x2340888113004a 0x44a046c09301fa) (w 0x3ac012c111004a 0xed404880939246 0x15cc2b185d5011a 0x108410182e70576))) (q (q (w 0x178c2c68567083a 0x784346408d8b22 0x150c2b6814081fb 0x93603f802b0283) (w 0x45404080270281 0x9e22a824d0222 0x20615d85630125 0x156407580c70221)) (q (w 0x24e29f80030abe 0x108410182e70101 0x173c37385690bba 0x17fa040c091012e) (w 0xbac14084930a7e 0xe52063c6db0f06 0x177420e842105ce 0x25c49180930ace)))) (q (q (q (w 0x11ba049c0990122 0xaa415285af04be 0x45407580230ac2 0x17842b485a1004a) (w 0xb9c24784210bce 0x4461f482eb05da 0xc0c12d82cf0bbd 0xe540b481670406)) (q (w 0x15842b1815b0afe 0x159c2ee83468283 0x4440a080eb004a 0x123437080c70126) (w 0x25c0c3819f09c6 0x149c04080990122 0x68439a40c787d2 0x4462108203104e))) (q (q (w 0xac22d80290229 0xcd4013826308e2 0x16bc2bf83950926 0x3ac2b085630b36) (w 0x15a438685f3004a 0x4442f385df0bba 0x1382012c187024a 0x24c3528025091e)) (q (w 0x24404b84e30966 0x1d3c29284f90132 0xfa43708527024a 0x1a40894025845a) (w 0x15d42b480eb0342 0x14fc2f385510abe 0xd3c175802d0222 0x1b8406380250f06))))) (q (q (q (q (w 0x2640488097030e 0x1d3c29284f90102 0x8b41f481250a4e 0x494046824b02ca) (w 0x13e43a786dd0a4e 0x21411683e90a4a 0x2c4005402581fa 0xa602a8158804f)) (q (w 0x18dc034c04f02b1 0xfa401486811252 0x83428d4029833e 0x12bc2738197097e) (w 0xe8c1d2868f0c92 0x13c0ab88c30d06 0xe4c1f489290c6e 0x1e94342408185fa))) (q (q (w 0x9ac3d8868309b2 0xf40a4815d027a 0x55c00e827b0f16 0xe0402a82b9056e) (w 0x108417e80810d02 0xa41f481cb083a 0x18b42f1862b0ee6 0x18bc2c9824b033e)) (q (w 0x1a34092822d004a 0x1354348402583c2 0x10c437e402989ce 0x135426b86d48103) (w 0x2362a282ba810b 0x24e17f827d0545 0x95a063c12910a9 0x24ec3d140eb840a)))) (q (q (q (w 0x44623a873481fb 0x4e0ab801302a5 0x42a089c36d0859 0x118208ac18102fe) (w 0x17403a41418f32 0xd320adc0470356 0x16b20b3c3ef04fa 0x5a613f82811246)) (q (w 0x14e2001c0030e4d 0xf642d5418180fe 0x96c046418787be 0x2c41bb8348833f) (w 0xcc14c41a184da 0x16ac2ca82848067 0x92e05885528357 0x372142c4db0a5d))) (q (q (w 0xe43e442a58152 0x32c05080e0859f 0x5ac0b7844085cf 0xbb606780dc82d7) (w 0xd72180c4c503ad 0xd660a48347807a 0x12421aec4f10a1d 0xf8420d4371872e)) (q (w 0xe5605680de86f3 0x21a21dac7950f25 0xa6a22ac0cf0c0e 0xe8c3fc4037806e) (w 0xc8c1f5834c88df 0x14f42fc447184fe 0xc262da830888eb 0x15e21d0c3a10845))))))) (q (q (q (q (q (q (w 0x181223dc22b0452 0xf2c45c44d9863a 0x138605583828797 0x382152c0490549) (w 0x97c38544eb8162 0x14e604c853e8a0f 0x1c622a1c02d0301 0x151e1f7834d05d6)) (q (w 0xece2bf85d70765 0x143a2a8c1e50385 0x1c14348450f89ea 0x136415d45538d1e) (w 0x15661f583ef09e2 0xabe1be8319055d 0x157e130827d0119 0x13be28d84ef04a5))) (q (q (w 0x2541ce83af0119 0x1a1c3ab8648811b 0x96c15d43af89f6 0x8be27c822e8ac3) (w 0x149417584f70575 0xbac1d945638a4e 0xece292852709ee 0x157c0b484f70979)) (q (w 0x24418e825f04b6 0x154417585a682d3 0x149e25b861d0a46 0x13e627c81e30a49) (w 0x154624b84351235 0x9f413f85a70865 0x192410c867e8acf 0xeb41cd85aa8ad3)))) (q (q (q (w 0x15c623e844e8adb 0x96433b82af0b05 0x15862b08334855f 0xcd41a6800f0a85) (w 0x183c306870d0dce 0x150e18e84e50fce 0x15ce12d82810abd 0x117a142c4970509)) (q (w 0x15d626d8435092e 0xaaa046c08f0119 0xa2bcc2c7001a 0x142c410457b80fe) (w 0x80629e82008a17 0x109229ec08d0671 0x1bfa212c37d0632 0x844395457d843e))) (q (q (w 0x1606045874c8aff 0x8ee0dd823b04a9 0x19fa2c1c75b0f25 0x1e04401423b8476) (w 0x160c35845858376 0x1d3418e808b11ea 0x85411a45838d96 0x6ec10ac25504ae)) (q (w 0x163e04b86488b1b 0x8e40dd80eb0ce2 0x1f2c3a681bb04aa 0x8ee11d83e30b06) (w 0x184a2c1c0551215 0x15440080e104f6 0x8ec33f459186fa 0x164e09b88968477))))) (q (q (q (q (w 0x94c12b81af0469 0x4cc2408448835f 0x17ac021814884a7 0x4cc240815902a6) (w 0x6ec33c82350b2b 0x165432a459b8472 0x8e40dd8205046a 0x95c12a859b012e)) (q (w 0x8e611d87cb0376 0x8ee0998481089d 0x165609b88e50f3d 0x22cc3f881ef0899) (w 0x8e4348444d826e 0x1240ac42398e9a 0x8e433f459b84ea 0x8d442b82548473))) (q (q (w 0x6be0d78217040e 0x22aa2d0c86b1025 0x16be3bd85ad847e 0x20ec2d084c503b2) (w 0x7142fb45a189f6 0x11cc43745b5898a 0x20cc0fd868b0a26 0xd4403f857b0136)) (q (w 0x170402a82b304f6 0xc7432f868f0d12 0x22c2c9800f04b2 0x15562aa81cb04b2) (w 0x7a015c02b1241 0x155200fc13500b6 0x1b9c374888f05fa 0x1c3419a860d0be6)))) (q (q (q (w 0x1d3418e84e50c1e 0x13c00f800a8aab 0x192431b80c9019a 0x1554094812b0706) (w 0x138c1a583310cbe 0x9643a6808b082a 0x1394307870d066a 0xf8c1eb8187063a)) (q (w 0x1134344401f8472 0x7c13181878d1e 0x964374874d0116 0x1394307870d066a) (w 0x1a4411c85e9063a 0x10e42c885c0803f 0x1d340458687030e 0x96430686e70dd2))) (q (q (w 0x1394307870d066a 0x7e00f8187863a 0x17a2131c37d117d 0x200200fc239003e) (w 0x197a226c37d00aa 0x1a443a6808b0b42 0x15561f1801f07ae 0x164634388f50b81)) (q (w 0x155621c85550116 0x1d322c1c37d0b05 0x10c422145558aaa 0x76c26d812d0d16) (w 0x168410585b50bee 0x155448145a18fa2 0x8fc3134555863a 0x76c3bd84c50b6a)))))) (q (q (q (q (q (w 0x16042e7c1371166 0x175612286910d12 0x17522ebc2fd0f69 0x7c11c83d70aaa) (w 0x58c031800a803f 0x42c08480ef01da 0x7c2f4823880c7 0x1a3c2be8648803f)) (q (w 0x7c1d283a30726 0x8e62d786fe81df 0x16941a885c90551 0xb9430686150dce) (w 0xfd434084e505d2 0x1a3c05583ad11ea 0xe1c18e83af0c92 0xb960778687003e))) (q (q (w 0xb941d882390d1d 0x7c1c983d70cbe 0x23fc10881708473 0x3bc34341718156) (w 0x4240f5824085cb 0x213424b821b0a66 0x176413d868b09b6 0x1a0418e80bf06a2)) (q (w 0x183437380ab11ea 0xaaa0b8c17109ca 0x2c48485c11176 0x37402080490086) (w 0x139430a85a502e2 0x192405588f50d02 0x7c1c983d70762 0x5c61728239021a)))) (q (q (q (w 0x4b42db84250d01 0x7ae2e781db0d12 0x544161818f11d9 0x9061c8814305aa) (w 0x30c218808d0e8d 0x7ac3448591025a 0xfc418e85cf03b6 0x136c34585b5075e)) (q (w 0xe4c37f820b0bee 0x7ae1eb810d003e 0x3dc21480430481 0x27c05781d50016) (w 0x1dec2fb84c303d6 0x1bfc07d85170416 0x1a3c2a984fb075e 0x3bc00f839307ae))) (q (q (w 0x5c41728239021a 0x8340d3807481df 0x16c083810b022e 0x3be077867080eb) (w 0x19fa031c20d00c5 0x78407bc6490b1a 0x6bc347410781de 0x41c1d8810d8cfe)) (q (w 0x1a4407781e1003e 0x3be04c857a803f 0xcdc20e81290a85 0x22c1c14107863a) (w 0xd2c198874d022f 0x1f9c05f841509c6 0x5c41d1810c82e3 0x127c25641a7803e))))) (q (q (q (q (w 0xb4c105877b087e 0x13ec24185170a32 0x1c340f0810683d7 0x139430a85e30c1e) (w 0x19242be8670820f 0xe941d183930d1e 0x78400f81a7020e 0x1f2c3384107834e)) (q (w 0x3b408c41a78cfe 0x83627983888233 0x10e41578509030d 0xb34279855f04ca) (w 0x2540fd85130a22 0xcdc19a807f0a86 0x9ec30786e90e1a 0x1834373834d005a))) (q (q (w 0x61e3f3831d09ca 0xd2c19884e10ca5 0x534257423989c6 0xbf406e8497123a) (w 0x1a0413f82ab0d16 0x604006826304f6 0xec4016808b0666 0x129422e400d817e)) (q (w 0x1a2c3f8821b09b6 0x192413f81371166 0x9ec13186810b82 0x9060558648829b) (w 0xc740068339029a 0x2fc11c83b1017e 0x18542d2860f0e1a 0x139430686e7069a)))) (q (q (q (w 0x61c1d887e7063a 0x164c2e0400d8ce2 0x1c3419a814d84b2 0x61e18e84e50c1e) (w 0x22d441c83fb0585 0x9fc0f5868b09b6 0x8e6347868109f6 0x61e05f8263030d)) (q (w 0x8e613d844d0471 0x61e3f38581030d 0x99633187930cd1 0x7c08381870d0d) (w 0xaae12c8582830f 0x16820c3c1870ce1 0x171c34486e30ba6 0x8e41a681eb10fe))) (q (q (w 0x1a3c27d831d029a 0x2fc1c9824504c6 0x340c386870fce 0x7ae00f8107034e) (w 0x9ec27287df0699 0x50c0a88191007e 0x7543bd800b0086 0x27c057868f0dfe)) (q (w 0xc743f380bf03d6 0x69c00681870726 0x14f2006c01f020e 0xe7418e827d0ae6) (w 0x360068670803f 0xfe006809701ed 0x43401f87f701ed 0x5c2006c00d03c2))))))))) (q (q (q (q (q (q (q (q (w 0x34348403f8746 0x3de2398440801b 0x41e22481ef0ef9 0x142c25e84570865) (w 0x148c27c850f03ca 0x6aa086c4f10dea 0x149c2b984bd08ae 0x62c01682310182)) (q (w 0x148c17585a70b12 0xc74373834d0dea 0x148c17585a7021a 0x1b9c37a8339069a) (w 0xeb41cd870d0dd2 0x1d343f3860f0c1a 0xc7427887e909ca 0xafc333410d801a))) (q (q (w 0x15fc32241878706 0x23d42c282650762 0x77c4598135030e 0x138c18e834b0662) (w 0x61e272860f0e1a 0x8443f185850c89 0xf841f9818703de 0x16143364187801a)) (q (w 0x34290834b11c6 0x15820d3c1870323 0x69a0d5c08d0a8a 0x159c25e41a78116) (w 0x1fdc120818683cb 0x3720c3c191034e 0x462066c043019a 0x23c0d541198192)))) (q (q (q (w 0x61c33f408f812a 0x215c40141878ce2 0x6463e98217040e 0x1bd427084ef0cb5) (w 0xe9430680bf105a 0xfc27287e70726 0xd2c198841502e2 0x93a01fc00d09c6)) (q (w 0x1dc20a7c1df029e 0x1d9c397839b04fe 0x53c0f782110fc6 0xd3438c82eb0316) (w 0x1b9c37a80dd01be 0x183c30680bf09b2 0x1fa427287e7044e 0xfc006831d09e2))) (q (q (w 0x238c347403f830e 0x53a01fc03f029f 0x61c01f808b021a 0x67a01fc6710cfe) (w 0x20c0e1410d84c2 0x7c42a7843b097a 0x13c400783330b32 0x87c3ee400f8b4e)) (q (w 0x77c3f881068107 0x153c12f8478820f 0xc74199800f03f2 0x13642d385fb0dd2) (w 0x23d4340400f89e2 0x246410d414f8d0e 0x4640058049016a 0x197c324868b019a))))) (q (q (q (q (w 0x1b9c0a785d907ae 0x26a05ac3e107e6 0x2d403f80c50002 0x3c19a83930762) (w 0xfcc386860d063a 0x15742ab83ef07d6 0xfc272860f0ab2 0x4dc0834001801a)) (q (w 0xce40a7829d0b82 0x1c3418e84f10002 0xf84272860f0dd2 0x20c3474001801a) (w 0x183c386831d0c92 0x8c153400f89ca 0x1834373828106a2 0x2340a786150b4a))) (q (q (w 0x139418e8333001e 0x400683ef07c2 0x8e14e814c8003 0x183c3868001066a) (w 0xf840a7831d09ca 0x8c0a74001801a 0x1c3418e80010672 0x341f084e50c1e)) (q (w 0x8e3fb86488003 0x170434781370ae1 0x22c19c8259053a 0x1394307870d063a) (w 0x1541be88868107 0x1a1c32f86810016 0x27c05780230106 0xf84000808b0156)))) (q (q (q (w 0x2102000c00d07e6 0x314115855b0ada 0x183c40684f10fd2 0xd3401686f5105e) (w 0x139430686e7063a 0x3a046c00d0fce 0xb40018261012a 0x1f9c03f808d069a)) (q (w 0x1834373831d02ce 0xfc000800d09ca 0x6042bc83b2801f 0x13dc086808f066a) (w 0x1c3400787c3045a 0x18542d286f50c1e 0x1fc046834d005a 0x1b9c18e81670fce))) (q (q (w 0x400684e50c1a 0x10541c1400f807e 0xd2c198800f00ff 0x43f380bf09c6) (w 0x13c41cd81e4801f 0x124005408d863a 0x197c06e80cd011f 0xe05f800300fa)) (q (w 0x8b4060801f0765 0x1fc0168003101a 0x1d3419c82cb04c2 0x138c1a58331001e) (w 0xd3437a860f0e1a 0x139430686e7063a 0xfc00087e7017e 0x8c0414003801a)))))) (q (q (q (q (q (w 0x1922007c08b0156 0x3c001402390f6 0x1a1c13186808007 0x43f38003017e) (w 0x138c1a5833100fe 0x3e00087e7017e 0x1f634389130d01 0x2ac01187e7017e)) (q (w 0x18542f18003001e 0x3401f84e50002 0x101c16140018ce2 0x3e0c8867e8007) (w 0x232011c1e10001 0xfe12f85730382 0x19fc03fc1bb0bc9 0x19241f9865f03c2))) (q (q (w 0x1394307870d100e 0x20e18e8001001a 0x20c3478023001d 0x20e00683f30cbe) (w 0x24404c853f0ad9 0x1f2046c339066a 0x2fc1cd83a3007e 0xbac04684f109b2)) (q (w 0xd3401686f50e32 0xfe18e870d0dce 0x13e404880990ef1 0xfc3b3833703fa) (w 0xd3438c802d0316 0x1c3437486e70dea 0x13943f3860f0c1a 0x3418e84f10fd2)))) (q (q (q (w 0xd3201fc0830002 0x19203ec27f0b3a 0xf2c08582df022a 0x124027867f0ad2) (w 0x19241c980dd03c2 0x1c3419c808b012e 0x13943f3860f017e 0x1a3c0418001063a)) (q (w 0x45c19c4065807e 0x1f9c30780bf0e1a 0xd2c198806509ca 0x19604184e3063a) (w 0x1a4c35788bd0c99 0x30c00f8568811b 0x197c1a684ef0182 0x3c38686e70dea))) (q (q (w 0x8c307860d0cfe 0x3418e84e50fce 0xfc34783930106 0x1a041558064803f) (w 0x22f4347401f803e 0x784032c67f0047 0x1a1c1d286490133 0x7e01f8001003e)) (q (w 0x158c25b810f0b51 0x96c0b38169021a 0x248c37a8091066a 0xcdc373834d005a) (w 0x2fc08b403f863a 0xd2c19887e70e9a 0xfc340826309c6 0x1b9c1a6802d01de))))) (q (q (q (q (w 0x183405f808b0e1a 0x13943f3874d0c1e 0x400f8083001a 0xb1c1514001863a) (w 0x7e05588f4801b 0x78c0c5816f0401 0x1b7438c85110a1a 0x219201fc4f10746)) (q (w 0x20e18e887b074a 0x116c259842f0f2d 0x2d609985ba8137 0x7ec1d883b50f19) (w 0x30e24d845e8183 0x7b2062c1bb0dd9 0x24da083c1630f22 0x21f415f410b8256))) (q (q (w 0x45625084ac821f 0x45e3bd85150352 0x58a0a6c21f0d81 0x4346414f8b76) (w 0x1543a0844c82cf 0x245c3f6814e82d3 0x5540ac818d0ef6 0x231c0668276829f)) (q (w 0xed4288416f8156 0xdfc454816e82e3 0x76c448853482df 0xdfc055816f118e) (w 0x6063dc816682df 0x13cc27a84770221 0x86c0b887bd030a 0x44605581df03de)))) (q (q (q (w 0x1b7433f81ef0189 0x13c41f080c102e2 0xfa060c3a3063a 0x250c34883e10f52) (w 0x12cc21884770d16 0x4440968443088a 0x24c314816701f6 0x1d24311885b0b3e)) (q (w 0xc743c985bf0be2 0x304014403f8746 0x216c314803f0c92 0x1a042e086870746) (w 0x60421c81670d1e 0x76c26284e6807f 0x30602487da8127 0x1eea088c7030db1))) (q (q (w 0x11241d1825908e6 0x1fc40f786870896 0x1a2409b88b302de 0x5be055831d0696) (w 0x59a0b8c1370125 0x26a0b7c03f02de 0x554345813f04fe 0x16e402185f31202)) (q (w 0x22c05784e90016 0x4dc48483b102e2 0xc7434086890c92 0x26e01f816702de) (w 0x4fe055821b03bd 0x1b241d2854b0221 0x2404369827f0f72 0x5c404580af0016))))))) (q (q (q (q (q (q (w 0x5540c6813f0cb6 0x4dc48480c102b2 0xfc04d86af0d9e 0xf40a4403f82ce) (w 0x59c3d9803e8137 0x36c48f877a807f 0x24c273830109da 0x36e27381668127)) (q (w 0x17b42f9824d0ff9 0x2042db8443012a 0xc7434586490862 0x59c26b812d04be) (w 0x1ca43bd8185043e 0x24c06d8681007e 0x149204ac167007e 0xf8437a869d018a))) (q (q (w 0x1b1425985b90106 0x1d1c19c80850cae 0x135c18e825f0102 0x7543dc84e70d02) (w 0x4b404a808b0156 0x1a240b3803f0126 0x30409b814e8103 0xfc04080859212)) (q (w 0xb6201fc1670f66 0x20622584490036 0x24e26084c503b6 0x7640ef81c50e41) (w 0x19c2062c21b012b 0xc3408b403f807e 0x113418c838a81b7 0x238c34c41178b06)))) (q (q (q (w 0x5be2eb84ae829f 0x5c61dc83c70585 0x1b7a0c3c12b060d 0xe8c1f0878d0f0a) (w 0x18840778540833f 0x91c012878d005a 0x3be1d181f7063a 0x67a0d3c3e311a1)) (q (w 0x165a077c1f701de 0x1c2436d419f863a 0x5220d5c31d04be 0x7060ac8155031a) (w 0x1bb2077c0ef0d21 0x11d423c41c383de 0x78e186803283ab 0x22820f2c3150859))) (q (q (w 0x24d4286841b091a 0x12c20f5c4f107c2 0x1c0c07741ed8626 0x60401f81670d0e) (w 0x1a02077c68f0cfe 0x1ee436141818f66 0x7de3dc868683e3 0x1ba42ee862d03d5)) (q (w 0x7ae2e386e70b9a 0xf8418e86db0d15 0xe8c3c581eb0302 0xa40b341eb8376) (w 0x3bc0fb81eb03f3 0x5bc0ab41eb82ce 0x3ac12a81930336 0x1eb42e5865b0b46))))) (q (q (q (q (w 0x1e2c369827f0db6 0x1ee436483e10376 0xfc18e87b30d5e 0x4440f5816701de) (w 0x1e8a075c1eb02ce 0x3be26d84a5047e 0x44643f84c711a5 0x80c0fa84910a51)) (q (w 0x94116881b045e 0x2a403a4025824a 0x7da03ac04f057e 0x59a0b7c16707c2) (w 0x1e2c34541eb83ee 0x18c036863683eb 0x1041c982fd060a 0x9fc03e83350546))) (q (q (w 0x172c2d185c70e1a 0x1702031c31d0db6 0x33403182590e22 0x139c324865f0982) (w 0x17743168025053a 0x172c37385cd0bea 0xc74345827f0db6 0x22c07581670f16)) (q (w 0x7ac0b7803f012e 0x940c08166804b 0x1a241c9887e804b 0x12fc13f81ab0a96) (w 0xf843c584e70d16 0x7ac0758167004a 0x960fc81670302 0x9fc3d680650c91)))) (q (q (q (w 0xa43c5868b0a12 0xa60c0803f03ee 0xfe34d88bd0ca9 0x954257819b1009) (w 0x18e20d82fd04ae 0xaca032c4890469 0x121411a407d84f2 0xe3c2348180819b)) (q (w 0x24fa014c4e70052 0x130419886cd0f66 0x1eb433c40eb89ae 0x1b4401f827f029e) (w 0x13b41c084d50d52 0x3ac2768381127e 0xa427384c10662 0x1a9c14e893e807f))) (q (q (w 0xa401f81f109da 0x139c26084e30662 0xfe24c84ae8053 0x125c49780cd0951) (w 0xa434640cd8ffe 0xb0c18584b08053 0x111c27e885704d2 0x12a423e813c81d7)) (q (w 0x1e6424d81530026 0x1cac10b8207100a 0x55a0a7c1cb0376 0x131c075416790ae) (w 0x3ae23e87eb1092 0x117a0a7c14f0d15 0x1540b3416f894a 0x81c10987990ce6)))))) (q (q (q (q (q (w 0x6ae0a7872b042e 0x53c0d588e30cf5 0xbbc46a8298829f 0x201424d84af0282) (w 0x81c10b87990376 0x1cac345834b0357 0x237a0a7c14f053a 0x12a20f5c26f0272)) (q (w 0x11f40f8c167032e 0x195442b8055100a 0x8641038509011a 0x1e243878062811b) (w 0x18e18e83e1074a 0x1fd4254847d0d85 0x7e602a8167032e 0x201442b80630d02))) (q (q (w 0x119c395808d040e 0x18e0a780290002 0x65c254847d0d11 0x16402b416782ce) (w 0x52c31d86630202 0xa0c0b3804f00aa 0x170c2dc85650dce 0x119c18e83a50f12)) (q (w 0x15e0c280970002 0x15c0fc81af0d61 0x423388570322 0x86410381ef100a) (w 0x119c3958063011a 0x15e0a780290002 0x154402885703e1 0x142402b86730cfa)))) (q (q (q (w 0x119c3958213040e 0x15e0a780290002 0x15c014846b0001 0x126c4024029829e) (w 0x212442b40578952 0xa6014867e80b3 0x136c0b1879902dd 0xfe185803e80c7)) (q (w 0x217a046c48502c5 0xd9c17341018812 0x59e2098464829f 0x45a083c21b020d) (w 0x100c22a411786fa 0x616234845882df 0x4620b7c36d02dd 0x130449f4119813a))) (q (q (w 0x8f442741af89ce 0x147c27f808c83e3 0x6bc344408d8a36 0x80623481f483f3) (w 0x80414e833103f1 0x1a340c08029004a 0xb8c4968492804b 0x3bc0f8892e83f3)) (q (w 0xb7438f40ef89f6 0x2563bd809483e3 0x18e21f878f00c5 0x80601285e90051) (w 0x312103c4530699 0x219a108c9190156 0x1a1c32f8743024a 0xf5c014831d01de))))) (q (q (q (q (w 0x1a4410084fb116a 0x15417b803281df 0xd2c04a8919109a 0x13ec45a808b0402) (w 0x8dc077869109b6 0x842077c0250002 0x20c305864900aa 0x3bc10086870002)) (q (w 0x182a014c0250052 0x404a891900aa 0x20e04580250402 0x3be02a89190129) (w 0x411b80830051 0xa61008085004a 0x20e3bd882302c5 0x84623684670d55))) (q (q (w 0x844354846b0d99 0xb0c144844c8423 0x84e1dc83c70c16 0x126c48c80330281) (w 0x1fd40f1421982c2 0x126c48c8141095e 0x87404181610352 0x804014834b0426)) (q (w 0x45c10880250002 0x9601480250002 0x131c3f580db0585 0x44446983b9078e) (w 0x8040148025026e 0xa619487aa804b 0x4f2041c27b10a1 0x4e0a9801302f6)))) (q (q (q (w 0xef406dc3cd0585 0x5060c781628223 0x9ca0c7c1e10d29 0xb0a09cc4350272) (w 0x74c2c581e3862a 0xdd41e1872d085a 0x8060f0867e83a7 0x84e1de83270681)) (q (w 0x1d8a10ec753046d 0x11f4009422b80aa 0x111a009c7990952 0x11f421a8733067a) (w 0x8e61de82c28463 0x8f60ae815f0485 0x3f610b823501f9 0x23210bc3fb1169))) (q (q (w 0x23dc0b1408d900a 0x131c27f80b5087e 0xc6c36d40b588fa 0xc0c1d48422846b) (w 0x906088808c847f 0xd4a126c1210ad1 0x1b6c13f84b90056 0x98e023800a84c3)) (q (w 0x95c12a81991009 0x6e4027819980f2 0x9ce0c8865e84cb 0x52a126c245049a) (w 0x9360c8824d11d6 0x197c07180b1057d 0x1c94090805511b6 0x1a2a13cc6490d02)))))))) (q (q (q (q (q (q (q (w 0x1d4464426184c2 0x6ec3b2824c80eb 0x1c4c135890c849b 0x9f623e88e10d26) (w 0xa0613583771219 0xc1417e82650c6d 0x18542f184210cfe 0x2464130428389ca)) (q (w 0xaec02780950ade 0x9431b86710e62 0xa0c0f085f30dce 0x108418282ff0406) (w 0x2e432442039132 0x78410183990ce2 0x80e43a841d0506 0x936101824d0cfd))) (q (q (w 0x2e432e80750c69 0x784323864907a2 0x93409281290256 0x247a03ac0250406) (w 0x1a0402a81a1027a 0x1a02046c08d02ba 0x3e404640b98502 0x178c33f841d0726)) (q (w 0x2e403a84e50c2a 0x18542f1842105fa 0x1a02046c07509ca 0x2fc3f240b980ea) (w 0x2cc38080e10636 0x2e41bb80550bd2 0x9e2046c89b011a 0x23434088db015a)))) (q (q (q (w 0x125203ac02500ea 0x6143fe85770312 0xf8c007865e811b 0x252007c1e100ea) (w 0x197c2d686710e62 0xf5c1f1800f004a 0x1d41f0869100ea 0xad40cb809a801f)) (q (w 0x87413580550ec6 0x114411b86810e4a 0x3c01281bb08d6 0xc4c10982c280eb) (w 0x1a4c13e826b0616 0x9403a87130d36 0x1d6007846b08ce 0x1ccc2c580b501b5))) (q (q (w 0x182c0d582310fd6 0x24641204095853a 0x2543408055007e 0x3c1a581bb0d16) (w 0x11b434d403f80ea 0x17a401f867e80eb 0x119c0428688807f 0x3ba04ac03f001e)) (q (w 0x1a2c042860b0166 0x3e04a803f001e 0xfe34e84670d35 0x21634e846b0d25) (w 0x16ca04ac32701e1 0x3c343409b87e6 0x2843ed400f83a6 0x4a40958630816b))))) (q (q (q (q (w 0x36e02584ea8173 0x2a077c4991015 0x7fc37540f190c6 0x4ac21040f98756) (w 0x64e0c987d88313 0xb0a0cbc3b9084d 0x35c14d80e781ce 0x74c0ab8013017a)) (q (w 0x5840ae88e306da 0x9540cd87650326 0xc540894013834a 0x4e00983c7017b) (w 0x4c06f88910ebd 0x64466401386da 0xdb40d281930026 0x661fc81968027))) (q (q (w 0x1f5c00988050e55 0x2174226401386da 0x4c1b680190f9e 0x2561df80948027) (w 0x35e25182911235 0x14402582770c65 0x18ec064826280a3 0x37c44880510cc6)) (q (w 0xf42ba405181ca 0xe5c15d41138aa2 0x1a14012868282c3 0x65e00086968327) (w 0x3c20d2c40f103d 0x137c38b836f068e 0xdb421540f18516 0x36165800c8357)))) (q (q (q (w 0xa6a048c0910a71 0xf043e641d385de 0x84e30883368407 0x6aa10ec6c70e31) (w 0xf141a441ab8802 0x9061db84268463 0x246a118c3750461 0x131c280850300c6)) (q (w 0xd12031c8b5092e 0x1db400540b18162 0xd9c1ad803b0196 0x762126c4cd0982) (w 0xec43fc42618166 0x12dc25d879a84c7 0xcd20e8c54d03a2 0x9de38686e30a0e))) (q (q (w 0x241a077c29101dd 0x2d406f42798816 0xb0a05ac2bf01c6 0x79213ec3cf077e) (w 0x9b405841e58782 0x8c605682308163 0x3941a180150c31 0x8c61e282311122)) (q (w 0xb0a0f6c48703d9 0x674039426d876e 0x90e0f38242833b 0x78a141c19b02c5) (w 0x10b41fc81e3861a 0x5fc1414289884e 0x5fe0f384b1095e 0xa243eb81e504d9)))))) (q (q (q (q (q (w 0xf5c375428386c6 0xe8c18e88668513 0xa9e18b82c28523 0x1660d6880500b1) (w 0x227a077c4df01dd 0x23c414d41ad88fe 0xbec0ce42ab90e2 0xc941b38356833b)) (q (w 0xace26e8776855f 0x44e2a881130531 0x1b9215dc0a1004d 0xb1e17982ef0992) (w 0x38a109c75b0425 0x12c44242cb819e 0xb3603782c28097 0xace24e840f0565))) (q (q (w 0xb661f282ff0835 0x22da16ec4dd1021 0x6fc03d42df852a 0x34e07a80d2837f) (w 0x14c4493819b0eed 0xbfc1f340f589f6 0x3e627880f885c7 0x5e00b82db04e9)) (q (w 0x5060f381730281 0xaa0b9c1291255 0x1b9c1a9834d0972 0xcbc3b5402b8be6) (w 0xb96197850485b7 0x2442173c32b0f0d 0xddc06d42e987c6 0xbae18982b881b7)))) (q (q (q (w 0x11f444f82d71139 0x117c0a2821a85af 0x20404988b30ba2 0x24c2179c435026e) (w 0x1ba4006854f0592 0x139430a85a50c1e 0x1b740c58718801b 0x34e0e480d28317)) (q (w 0x1c720adc15f02b5 0x103c163415f86e6 0x5060a0817e858f 0x8620bfc25f04ed) (w 0xdf415b421982ba 0x9d42c9427780aa 0x192405f82a50156 0x9dc3fd87750c16))) (q (q (w 0xcc4338865f0d22 0xaf40f08001063a 0xbc420282f7080e 0x174213ac0250d1e) (w 0x213421a813f0102 0x4dc23580930d16 0x9de338860b0d02 0xa9633881370c15)) (q (w 0xa64019814702aa 0x244a13bc277052e 0x171a087c37d021e 0x9ec12c834d0a92) (w 0xb0c18882d10572 0x197c07f869107f6 0x203c32483b1021e 0xdf43478671003e))))) (q (q (q (q (w 0xcc41a5827700aa 0x784000831d004a 0x3fe13a83d7048a 0x20424d80c50ba1) (w 0x11ac345843505e6 0x19c43058681054a 0x31612281e10662 0x7ae3f781eb0015)) (q (w 0x6340f581690291 0x242409b815502b2 0x18c11b416980aa 0x197c3fd869102d2) (w 0x19c400f810f0c92 0x31407f81e10d1e 0x7e33f8001004a 0x8ea062c1170c15))) (q (q (w 0x1a2a07fc1330b36 0x864087c68108d6 0xc3418a80ff02c6 0x95412b814103ce) (w 0x7c08b80c50376 0x7e00083310696 0x85a062c2690359 0x81c38c40ff8a02)) (q (w 0x6363ff879c82d3 0xe820d6c46d10e5 0x9bc22541eb8606 0x137c21a8714840f) (w 0x1374200803a842f 0x8ee1fe82408433 0x90619383b71159 0xcdc18f83210219)))) (q (q (q (w 0xeb4184410d8676 0x2b407242758736 0x11dc0b5835c84ef 0x62a0b5c6e90dc6) (w 0x9c41a4429787c2 0x4941f4822084e3 0xb041e94221845a 0xbfc210422d857a)) (q (w 0x106c164850c8533 0xc3c15342a5874e 0x1e403082cc854f 0xa9c0de804f00f6) (w 0xde17c803680c3 0x83c0dd85950915 0x1cac3cf82550336 0x1f520cdc1bb11c6))) (q (q (w 0xfec213420f880a 0x63618c818c854f 0xb7a15cc4350275 0x103433842c981a2) (w 0x1e2425a877e859b 0x108c2ef870d03fe 0x11444342df8746 0xbce1d1833685e3)) (q (w 0x140420480f30e75 0x7b60db81ec81e7 0xbde328801f0c9d 0x1b72109c1ff0425) (w 0x70c3b342f987d2 0xeac32741c38fd2 0x4400542fb8746 0xc1e1d383708603))))))) (q (q (q (q (q (q (w 0x3e2172c2e50585 0x5cc32440f9824e 0x94378868e8613 0xb0c13e8270861f) (w 0xc46067841084e3 0x24920ecc1d90ce1 0xc4e1d1861f03de 0x1e403b817500cd)) (q (w 0x1de0e482e480cf 0x5a637386f502d1 0x5d618e83a30669 0xc420e4c4b50c49) (w 0x9fc01542e5850e 0xc5618a87508623 0xc5e24f88e70a5d 0x19c214cc3df0531))) (q (q (w 0x102415540ab8156 0x71c33842ab8582 0x13cc1cb86ea838f 0xc6e16381aa8583) (w 0x19c2097c12f0ce1 0x76c33841d783ae 0x2ce059867083b7 0x19c20eec1dd0ce1)) (q (w 0x27c33841df83be 0x2be0578670813f 0x89209ac1350ce1 0x71433842258396) (w 0x8261048670838b 0x19c2105c20b0ce1 0x72c09e4137826e 0x87e10f8670827b)))) (q (q (q (w 0x19c210dc21b0ce1 0x1fcc338431f8f82 0xcbe3bd86708643 0x19c2199c7ed0ce1) (w 0x72c40443358fe2 0x28e05186708397 0x19c219cc5db0ce1 0x1c338416782ce)) (q (w 0xcf64368670800f 0x19c21a0c87d0ce1 0x29c3384347922a 0xd2637d8670814f) (w 0x19c21a6c73f0ce1 0x2ec33842ad855a 0xd4623786708177 0x19c21adc5b50ce1))) (q (q (w 0x4fc3384107820e 0x24e0498670827f 0x19c20a6c14d0ce1 0x1ce4338426184c2) (w 0x4ee09d867086bb 0x19c2120c2410ce1 0x98c33843719266 0x66e0cd867084c7)) (q (w 0x19c21bfc7370ce1 0xc4c33842b98572 0x1adc3c586b48627 0xaae1b682aa8707) (w 0x84a103c435040d 0x71426942138762 0xda442143878a06 0x71410481dc8713))))) (q (q (q (q (w 0x8261ba823083bb 0x8c619283651049 0x57a1c5c4b502e5 0xd7c073415f864a) (w 0x2c068828d06d2 0xd0c0af81a10142 0xd7a073c32506d2 0xf041db82c30196)) (q (w 0x46c180415f81ce 0x2a08dc33f0562 0xa1c192811b0df2 0x39c1b483ff0526) (w 0xf04161831902be 0x14b2073c0e7076e 0x46e26e85010812 0xd2c0afc00f0325))) (q (q (w 0x9434742938d1e 0x47e0ff811e8603 0x109a17bc2f70cb1 0x6ae20081ab05a6) (w 0x742194c329108d 0x49c16f433f825a 0x87c05581d8824f 0xa60e3802885bf)) (q (w 0x1a3a1afc0ab01c9 0xf521b4c64903fe 0xbbc161438f85a6 0x9ac22382b505aa) (w 0x12c19384cd06ee 0xad2025c2811182 0x1ecc346428180aa 0xc7c115820085ab)))) (q (q (q (w 0x11415a803d0096 0x2c16a826b06ee 0x23041bb804b0162 0x12e1828188808b) (w 0xa8a0c4c3e9045d 0xc02115c25b0606 0x244086422f8ff6 0x96e1e387448123)) (q (w 0xdc2135c3f90585 0x443df42a3826a 0x94e21a82528023 0x1a0a031c40100c5) (w 0x1e9c34142b590b2 0xc0e00f868485ab 0xc9e343831f8d06 0x2a0e4c1c910cd))) (q (q (w 0x10c071437186fe 0x76626781d88723 0xe6604f81c703b5 0x10721cdc7af0d19) (w 0xc021cec1eb07ee 0xa5c0ea417582ea 0x6240eac50d03fa 0x197c37486050c5a)) (q (w 0x1b6c03f85c70b9a 0xe8c18e868b033e 0x66c34883e109e2 0x1a040fb87030f16) (w 0x1f1a03fc7b30c92 0x1fc04b81ff063a 0x1fe38186910336 0x1fc0c4c7af0d09)))))) (q (q (q (q (q (w 0x1ec17a807280ff 0x11c0ae81b502b6 0x1ce1e480bc808f 0x1a0c03f83010311) (w 0x1a24022868080ff 0x1fe461807e817b 0x38a0adc0ad0411 0x53c005818981a2)) (q (w 0x82638b800a836b 0x1ffc177c2ef095d 0x44e2a884970226 0x103c06b84c71169) (w 0x60e0db818281af 0x7c20dbc36d0635 0x57c34241f189f6 0xa9c11d823c82bf))) (q (q (w 0xb9211ec3b706ea 0x91c18042a786de 0x2de05b8270848f 0x2c2101c3730405) (w 0xdb40d540b186ee 0x9c62de83008357 0xaaa148c2910601 0x1402342ab89ba)) (q (w 0x9d61d18274808f 0xa02172c3970a39 0xafc06e428186de 0xc6e0f3822485eb) (w 0x11021d0c39306f1 0x73c45243a58972 0xe8c386817f124a 0x8ac04641cf84be)))) (q (q (q (w 0x97e18c83888457 0x1c3437183a5066d 0x1e2c03f869c8713 0xea602a82b6874b) (w 0x92a135c3ff04d5 0x10c0c4424b8092 0xeb613e88ae8313 0xeb443883bf01e5)) (q (w 0x51c23040f38462 0x6f40ac428f851e 0xac61c782b0875f 0x42134c26905d5) (w 0xce40034011802a 0x560d98158800f 0x3f2023c05d008d 0xb4c18b405d89ba))) (q (q (w 0x120c0f88517065e 0x222c21b40fd89f6 0x120c02e871e8367 0xb74098815083e3) (w 0xfc026c1bb009a 0x120403e403f8422 0x102408082dd005e 0x24002873b0586)) (q (w 0x125c1474005894e 0x58c09781588013 0x4f2017c1430062 0xb1c257403182f2) (w 0x3ac16b407d893a 0x16423e80570e66 0x1660a280c280af 0xdc2061c3ff0c2d))))) (q (q (q (q (w 0x4dc22740eb8546 0x100410c88fa8203 0x1c8c005413189ba 0xaac161413d8b8a) (w 0xb0a0a1c1ab036e 0x79c112823d041e 0x85412b825503ca 0x5460dd83750336)) (q (w 0xb0a017c02f02a5 0x6ec3ce87c5061a 0x10aa07fc49701fe 0xc34136417986ea) (w 0xdd40bc81e5084e 0xe11d800282f3 0x1f5c1dd80730585 0x54c3aa825480e7))) (q (q (w 0x79400181bb04ae 0x229a001c37502f2 0x5e610185d306e6 0x5ec002814902a5) (w 0x63420082dd03da 0x12bc24f888d1146 0x562002c3190376 0x1a520a4c17702f6)) (q (w 0x43424153832e 0x4bc09f41778d06 0x134c10581b282f7 0x1024195835b0bee) (w 0xacc0b380fd0586 0x1a20c6c4dd09f6 0x1a2431b8137037a 0xd44447830500d3)))) (q (q (q (w 0x1a140c6868f0746 0x65e34081e10002 0x1a20c6c18d02bd 0x634340868f06a2) (w 0x43c0cb812b03c2 0xbc047815880d3 0x2ac09f81dd0352 0x1a0a047c1370732)) (q (w 0x1a6343867f00d2 0x1a400f86850286 0x5ec08340698d06 0x5ee090888e820f) (w 0x1a2204bc0970425 0x1a3c2c78065114a 0x19610a819b04a2 0xb54032805d0d1d))) (q (q (w 0x17603481bb042a 0x1d2430a88810d15 0x176343868100ba 0x66c23580970c91) (w 0x1a2c34081bb042a 0x1a0c0a1805d00d2 0x1a14087800080bb 0xc3a02ec68300ba)) (q (w 0x4d40054065839a 0x1a606880cb0382 0x38a00ac12f0029 0x17402a836f00d2) (w 0x434280698402 0x203c37b8648825f 0x1ba43d082f28287 0x8da0c6c3a30e1a)))))))))) (q (q (q (w 0x65e0978201011e 0xf5c1f1811d0cbd 0x22c0f381e90522 0x2e40e281db03ae) (w 0xd40de843f0072 0x1a140aa81590382 0x8dc09b80550d0e 0x4bc100805d032e)) (q (w 0x1a418f867f00d2 0x1541af40358d06 0xf40e0403986fa 0x14c0ac403d82aa) (w 0x102440840538372 0x223413481330586 0xe22034c4dd0376 0x223c30782fd107e))) (q (q (w 0x1a411b868909ca 0xb5432f812d0242 0xdbc0ac858f0c92 0x1a1c02a82150e7a) (w 0x1a601a81bb00ba 0x5642c78369067d 0x1a1c15a8055042a 0x1a141808025023b)) (w 0xd40dd805d00d2 0x1a4002830280d3 0x66c341803500ba 0x5806a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1144038014706000036),(2,140203169316985),(3,7969952816524252307508),(4,140203236335751),(6,38388007003775638369280070),(7,139102516093015),(8,972895731307323525),(9,139103322169537),(10,11610947636),(11,116561655931021),(12,1139534415481471191),(15,123703179010133),(17,12953297020),(18,16979255381),(19,117107988775046),(20,64381166666242057993084980),(21,124832438029156795909070918),(23,837766298721116212),(24,1026924629963341877),(25,963883583378350217),(27,126457260597391),(28,123708548292660),(29,9076798002144061571207),(30,126457193201800),(31,42373807884420794562975997546323583040),(34,15369674953),(35,869289846442696837),(37,12986944728737325260817),(38,77077212323185770685055109),(40,972858888204566544),(41,110513871945873),(43,1139537714687410369),(44,135255434215599),(48,119857439023249),(49,140203236532439),(50,12544222867120810598453),(51,62871669594184056575164548),(53,62870636590033325060661384),(54,936844940431990920),(56,67102983763327300746215558),(57,123709555400861),(58,8412580055267511181376),(59,9076816011044274528403),(62,1148536666665377968),(63,2040001),(64,8449626715836416032917),(65,12101960436988187844616),(66,8486403099393105141824),(70,7261414630130764430353781572075593),(71,15369216052),(72,983027153281842940166491512838),(73,9113723013288842002484),(74,1148538315798208669),(75,4612231011162609066013),(76,86319985270837),(77,38387859348748909282582550),(79,10000425012),(81,968361341596360756),(82,7969952819276588228755),(83,959351393092788276),(85,10537312308),(87,10000310324),(88,117112082866309),(89,14295408692),(90,118761551290500),(91,8043753310768690602117),(92,702640713217089569),(93,117107988676660),(94,14295007304),(96,1196169),(97,1013430876934693071),(98,127008962617545),(99,12987070831177568362525),(102,140204712976577),(105,968376734893375635),(107,140203236450511),(109,117111478468741),(115,123709488275657),(117,12617564212),(119,127008962699471),(120,8523364151436378710183),(121,77077101647232625978974365),(122,1148557009710989532),(123,13135149190774271000612),(124,38388006895683748143276049),(126,1148557009710850100),(127,140203236532417),(128,129757741613108),(131,1148513573162688564),(133,12986944727637813633041),(134,102762089251001896586608646),(135,126457259958377),(136,139103053717710),(137,9408879935014238224577),(138,1062963875161702575),(139,1843401),(140,999920074226901139),(141,140203706245335),(142,42374254087525531754506032379561943093),(143,14020088513048594522141),(147,37782510914157413711192081),(152,631418941572179510276503748808),(154,11074052148),(155,15369281588),(156,127008962683013),(157,125909249400884),(158,1031448024156020882),(159,95668518756404),(160,13960208573),(161,114857250725033189806088257),(164,15906218120),(165,711654512695975969),(166,139099228053556),(167,118211795378312),(168,1148556458545815745),(169,7896161332229927927872),(173,15101239453),(175,16980295801),(176,15053106167432971141196),(178,2039892),(179,1148557007630098484),(180,1022576860456655824562393112658),(181,126035202730826948493983789),(182,4575283472122610548773),(183,127008694263967),(184,139103322218702),(185,4612235510914549817373),(186,1531277205459083332),(187,117661972242536),(188,140202833780937),(189,36573843403009610880376861),(190,1022438075987951764),(191,126034354072506568654004260),(192,2039880),(193,8707732500884695056524),(194,13208364209366677250121),(195,831925025839625061987854589985),(196,14497276039),(197,1720444885033271343),(198,15385147560759206051860),(199,954868682239672373),(200,16980123807),(201,16980295892),(202,113260906135695),(204,9334989356134210609288),(205,1581108),(206,131402243891334),(207,31133566520768538924982345),(208,120960574890117),(209,10537312390),(210,140202699579596),(211,12986944727638753157151),(214,231455318646857),(215,1139547610292060360),(218,972895731307315332),(223,936854835097075848),(224,126454844162182),(225,477898052586255840997830017116),(226,12550823988),(227,12013690932),(228,314470019017617731374547206164),(229,1135011021691519029),(231,1032479775533247790653549125685),(232,37782326446705681499455508),(233,1035942826683719814),(234,4259959583221098882871378770835945927666516021),(235,103366039732276),(236,124807187431476),(237,97867541938228),(239,103365100077108),(241,15101280465),(245,12986944723789791436832),(248,1148557007630475457),(250,2039910),(251,2039904),(252,274853519318478454370626551814),(254,14020088513049064284205),(256,12885893173),(258,106115557081245),(259,1040457421494190213),(260,1040449724912550020),(261,139100906020916),(262,126035128804232467466305562),(264,1035953272043544681),(266,140200685994141),(267,1040457422434017446),(269,103915527053364),(270,4686036011203483730014),(271,139100905775156),(272,4686022487209253806111),(277,32704756629011106798439131865541730463507066462278),(278,1135030266232471759),(279,4685864854623413854237),(280,1148536116775346377),(281,106115691282591),(282,12618523262569866256457),(283,126459139006569),(284,1139532216055480524),(287,12986944719391476154397),(288,123709756710964),(289,1144019321397559454),(291,4685909891720541683777),(293,15101239429),(294,1031449124137525461),(297,15504023725),(301,139103322087612),(302,107599010100150317097787465),(303,1040455223410761864),(304,117110606282804),(305,37783396429933295929032733),(306,139102181138577),(309,123710025162956),(312,38387158345452511361024053),(313,16980123678),(314,4612104899927413997584),(315,118761551274120),(316,9076784491345179041942),(318,121510330744989),(320,118210990489796),(321,15101255893),(322,140204511649982),(324,67402226679026490905428000),(329,8322490455),(331,14093884498192760496175),(332,12986944724889437282336),(337,12617556020),(338,114860939934234693262360653),(339,118211393167519),(342,66498779337646440899985460),(343,1108007568553976006),(344,41875225674211459761850737610986848392),(345,140204712845519),(346,138552692973661),(348,127008962355252),(349,14295408774),(351,10671546500),(352,4612122919274396745760),(354,114861087508177387602452557),(356,1040450275608510599),(357,118761685508232),(358,9408969986661927780404),(359,14496882823),(360,972890232944377992),(362,116558702321757),(364,12987079838376689000521),(365,9076816019291618295955),(367,139100167577652),(369,12986944720490987782175),(370,12987070831177366765599),(371,9335160511064878801074),(372,37783396443450692820262941),(374,118208171507848),(375,130855776870576),(376,118760745984135),(378,87421107634308),(379,9150598488138068492316),(380,14093884498192760291359),(381,954848891298914397),(384,8322211925),(387,314474553005990655443782287404),(388,5755947168027521040449),(391,1531277205459083284),(392,124832438029156795909070921),(393,1032479775533247790653549084724),(394,1139534415682797773),(397,9298019304593834606645),(400,118211795779636),(403,117661972242528),(404,68916741670850387210559620),(407,139100905914420),(409,124807187562548),(410,124805576818740),(414,959364588843016244),(416,118760745771060),(419,10000318516),(420,968391031362986036),(422,120960709206068),(424,37783396429939893804277812),(428,74357424381469331744473255),(429,77078356052838589326934068),(430,117110606028852),(436,138548934582325),(437,16711950551),(444,12987079838376689066064),(445,16711950537),(447,12617670708),(449,116556286443604),(451,9408947487359112798260),(453,4612122919273859915805),(454,82473305391236),(456,14496743559),(458,118761551274134),(460,11007057972),(461,1761400),(462,479138509933236508706874387477282523709470),(464,12987503193234671853648),(466,16710942784),(468,118761216090310),(470,7969952819826344042629),(471,11007041672),(527,240188780772708476631948460052),(543,1523889),(560,130857387475110),(568,12618144960200965808201),(573,1819524072808636460),(584,38387490413869084560539692),(613,1139540462862303411),(667,9408947493956987871391),(669,12986944728738130296861),(675,115465033918169381509677135),(679,1711437685778645084),(695,3350823),(698,140203236565158),(699,216060075294796),(707,1711436584052031547),(710,17114341533),(711,85767611654165),(721,3481929),(722,3514697),(725,217709342736460),(728,3318097),(729,4464575988282216226838),(736,125357748035653),(742,3514711),(748,12618036865013211799574),(753,3514721),(759,126034501659974905484714052),(761,3383655),(768,139642339319839),(769,8412616104406569263134),(770,15385147574503101579341),(772,14497161364),(773,125357748330601),(776,4612231011163079073852),(826,139102651064477),(851,119305065463880),(878,1720444885033271358),(879,1540282755446382614),(881,3416421),(883,3383639),(884,3416445),(887,140204712829133),(889,140202162692255),(890,3383679),(897,2089209),(899,29319919527919614859722784),(902,3416405),(909,3449173),(914,14563311688),(920,9999908916),(925,968384434159108228),(926,140200685994143),(933,3449209),(937,139104194699440),(940,8043753310768959438996),(943,118207634522244),(944,14429642884),(947,4686036011203080978492),(948,14020097521897922011165),(951,118757793005701),(952,4095636601008770613294),(953,3449175),(965,2040039),(966,1711437685778513980),(969,12544240884268099321929),(974,140203236393136),(978,12618144956902162473030),(979,85768417288277),(983,2040023),(985,2040009),(987,4686035998005518393373),(988,2040033),(994,15973589168),(1008,38388006895683750760792096),(1009,38388007003775638906044445),(1012,4686036011203080994878),(1030,14093884498192089227295),(1031,138548934615101),(1032,1148553159809441964),(1034,1531277205727518788),(1035,12987079838376621940768),(1036,1148557008100319422),(1039,1148540514956067020),(1044,1040453574143418569),(1045,9076798001594171465878),(1048,1148544913740849353),(1050,108312969494662),(1051,623989487689483388551901184148),(1054,4021840617514677665836),(1058,14631444681),(1059,68916741670855888258367620),(1061,68916741666347340694462600),(1065,1783495277937418316),(1070,981902929958609095),(1072,68916741666347340694356100),(1080,1148538315999994054),(1083,4464580493531580956704),(1084,1697910392141611040),(1088,206716307038281),(1089,37783396443450693290033181),(1092,36573843403010710727557149),(1095,4464580493531446640672),(1097,118760477458565),(1098,118761685508244),(1106,12544240884268099248148),(1112,1148544913740783817),(1118,16980123805),(1119,118760745910420),(1121,2040021),(1122,9076770979996205965462),(1125,972894631594926228),(1126,14496727173),(1127,972894631594459269),(1129,139103590695076),(1131,869298093988085919),(1134,1585381974309847132),(1140,1013428677844263047),(1143,1071983719337238694),(1145,923334691171475592),(1148,12986944727638752878621),(1150,29319845718422572299976735),(1154,206716307021897),(1159,118760477474949),(1164,15503581320),(1165,1148548762367180998),(1166,140203236311206),(1172,12986944728737324982289),(1178,14093884498193632993367),(1180,9408974511706863960236),(1184,139103322087600),(1187,37783396443450691880722449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717448,get4 s2717448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x117c23182950339 0x9bc1044035832a 0x85c0a3828b0502 0x3c4438884480bb) (w 0xa2c24b88ef06de 0x302034c831099a 0xb0a064c0e50192 0x35e24b811b01ae)) (q (w 0x408e81130c15 0x1f1406b868f0d0a 0x140dd8497019a 0x1410080ff0402) (w 0x3c61a88688819b 0xacc07e811b0585 0x58c0e281da81ff 0xae409b80590102))) (q (q (w 0x1a04078811b886a 0x3fc34780690d0e 0x1406684db092e 0x17c0d8807a80d3) (w 0x51410d81d880bf 0x3c624b891d1236 0x1a408ec3010d09 0x6563058176825f)) (q (w 0x1406684db0236 0x58c03b800a832f 0x31410380591162 0x136c21a82b9026e) (w 0x23f432f40778012 0x3c4083824904f6 0x10f404581430a26 0x1c343748175061e)))) (q (q (q (w 0x31618e83a30a12 0x41c1eb80c70c91 0xe8c0d3865f0a6e 0x31c06285de818f) (w 0x15400a891902c6 0x1dc344849709b6 0x140cb81770d0a 0x3160978069019a)) (q (w 0x1d6349811b00e9 0xf5c1f185370cc1 0x144c0f780ea818f 0x1c343748175087a) (w 0x3ae34d80090746 0x372078c09f0015 0x171c1a780bf068e 0x24640b180c701d6))) (q (q (w 0x125c26d8055002a 0x1d403b8009063a 0x4bc062869702a6 0x1a4066800509b6) (w 0x1f1406b40098d0e 0x22034c1bb092e 0x1a12004c0cd0336 0x2400f800500c6)) (q (w 0xe1c0b140098d06 0x1de0cd867e80eb 0x206415980fd103d 0x7cc2c340c589ba) (w 0xacc11c80f4818f 0x392066c4dd0dde 0xec003800b0022 0xc9426e83670166))))) (q (q (q (q (w 0x19fc00481e10023 0xabc0c4829a81af 0x29442e40eb86ce 0xd941d680f30e76) (w 0x11c03340a58462 0xdc0e982bd009e 0xabc0c480eb0c6e 0x1a04324894706ce)) (q (w 0x163434784dd1022 0x243798009019a 0x134065873a806f 0xd94415835706b2) (w 0x2044343815d006e 0x2419284dd0402 0x11e0348200806f 0xb6c41b4037806e))) (q (q (w 0x2ec05282ad038e 0xec1ab84370e76 0x13741b280450692 0xdc00880cd064a) (w 0x233400540118012 0xd9c16480b3000e 0x440048829064a 0x11411b4007806e)) (q (w 0x46004800701ae 0x1204099824d0891 0x137440880090422 0xd6401f875e806f) (w 0xd94022882b0076 0x914408815d006e 0x2419284dd0022 0xde0238011800e)))) (q (q (q (w 0x10d415c814500e9 0x20a401b860b0aea 0xc9426e80070022 0x10fc03e40078012) (w 0x4c424e852d0a06 0x13741b180e7064a 0x1e004800700c6 0x78433f81f10d1d)) (q (w 0x1c20784090586 0x53c01380e48023 0xb0c1e6834c804f 0x24003840f0812) (w 0x1d7a008c0110d1e 0xde1b38395016e 0xd9c0a5804f004d 0x9c4418648804f))) (q (q (w 0x241b38189042a 0x1004343841307ae 0x4414e810f000e 0xee10080690376) (w 0xc941b380b31195 0x103c20482c30076 0xac201dc009000e 0xfe06d81a106aa)) (q (w 0x2a01dc03b0d01 0x99c02a814f007e 0xd9c0c480370076 0x102416184010012) (w 0x442848007081e 0x153c0fe883c800f 0xde00386908023 0x1a8201dc7a7111d)))))) (q (q (q (q (q (w 0xfe36c81e1117a 0x11e003888f0746 0x24401081a301b9 0xb0a026c3dd0b56) (w 0x19bc1ce806f070a 0x1e402d8761009a 0x13c0de88f300f6 0xc1417f84170c86)) (q (w 0x1c1a5804705fa 0x178c0f5860f0e1a 0xfa023c4e50c2a 0x107418282ff04ea) (w 0x18542f180470842 0xfe00386bb09ca 0x11e44783a30131 0x1b40b1809d01a5))) (q (q (w 0x13c0de805f00d6 0x8a026c6610c72 0x229419b84b50022 0x139430786e90e1a) (w 0x16c0df402387ca 0xbb406e86330ec2 0x3b4116807080bf 0x30431987610232)) (q (w 0x22c02f804f0092 0x78402688bd0046 0x105442980910042 0x7ac40b860f0e1a) (w 0xf5c27286150bc6 0xc1420b82fd07ca 0x8e01f83e9008e 0x1d8406e810504ad)))) (q (q (q (w 0x190402781bf00b6 0x19fc01fc1bb117a 0x18542f1842105fa 0xbfc13a81e109ca) (w 0x8c210841d060a 0x1a0c27286150bc6 0x9cc10040238d02 0x13c40e78010808f)) (q (w 0xf94272860f0dd2 0x11c347401187b6 0xec20b801107d2 0x139430a85e303d6) (w 0x196a008c023006e 0x9d4318864b04ca 0x78417e830505fe 0x44210853b083a))) (q (q (w 0x8c27286150bc6 0x19940c8818e8023 0x1ba43b486b907d2 0x1c35d84e50c1e) (w 0x66434a403b8c9e 0x18f402781bd03c2 0xec21082fd060a 0x1da435c86150bc6)) (q (w 0x1aec272860f0dd2 0x8c008864f000e 0x7840c886928023 0x222435783e90cc6) (w 0x1a8c358864d012e 0x4600380230022 0x2a408680210015 0xad2010c08b013a))))) (q (q (q (q (w 0x784011c67f117a 0x22426283608077 0xaa419680ed04f6 0xbb406780410182) (w 0xf5c20c83e90cbe 0x6ec0e1803e808f 0x106c17e83050cfe 0x183c3868021008e)) (q (w 0x18542f182d90b4a 0x4401d803709ca 0x86341868103c2 0x25c09082730d1d) (w 0x840f086490cfe 0x113a008c6830022 0x12040998183002e 0xfa432f801791ae))) (q (q (w 0x81412782270fc2 0x137c21a868f00b2 0x43c33f81bb117a 0x78400880230c16) (w 0x178c46e4021806e 0x18dc316804f00f2 0xd41f481230dba 0x10d407784df0cbe)) (q (w 0x89c00b860b021e 0x1a3c02c8205049e 0x6ec45e84df086a 0x8c305810f0cfe) (w 0x84008803703c2 0x19fc02b868e802f 0x13c09386368043 0x1c6c19d81590542)))) (q (q (q (w 0x7fc0e88621025a 0x19fc0dd80210ed2 0x43c324858f05aa 0x78401b86810c16) (w 0x463418011002e 0x137407a86ef0349 0x6406182c2802f 0xdb40394021862a)) (q (w 0xacc08880168047 0xd613c82c2802f 0x38c44a80a10181 0x233c423403b819e) (w 0x37c04e80c0807f 0x3043b7404781c6 0x11e02380cb0ec2 0xdbc18582870751))) (q (q (w 0x15e1b688e8809b 0x12a202dc37704ed 0x6ec24b89390292 0xeac1c5870680bf) (w 0xaec07240638252 0xe4415d80de80cf 0xfb4074820c80d3 0x1b603f86a080d7)) (q (w 0x1a52037c07f0d35 0xf64160407180fe 0x1d60b2868c80e7 0x23203cc3290015) (w 0x8aa03dc3d907be 0xf641ef85f30b46 0x1e4c0cf85b90b7e 0xe94037827f08d2))))))) (q (q (q (q (q (q (w 0x1be18083a3063a 0x181431680c703a9 0x13c42e385cd0dd2 0x1a34381806d0f4a) (w 0x1a1418083a3063a 0x1ba036c0750736 0x1b421c819f07c2 0xe8c34683a504fe)) (q (w 0x1d41cd86850602 0x1be0fa868c80db 0x1f613f82470d21 0x1d4036868500de) (w 0x7dc34687030736 0x61c20d406d8d1a 0x1b40c0406f883a 0x1d60f0806d8d1a))) (q (q (w 0x1a1203fc4df0d15 0x1c35e4037806e 0x20c0be40898daa 0x1a3a041c45f08c2) (w 0x2435d409182be 0x2661d38160812f 0x154342825f0d0d 0x84204ec06d0c16)) (q (w 0x1b404e86c5022e 0x95418d8256813b 0x95a050c1bb02b6 0x5bc0dd82550486) (w 0x1c03a867f014b 0x137c21a805900da 0x1a2c342809d0d0e 0x95c018800280b3)))) (q (q (q (w 0x97a001c1bb0496 0x72c12b403180aa 0x1c01181bb014a 0x1b4284820100da) (w 0x1a3c009867e813b 0x1a1403a809d014b 0x7fc3f186b4813b 0x8c36986570506)) (q (w 0x22403a869d0026 0x1a1402c806d013a 0xc33f40138d0e 0x1d419385210d0e) (w 0xe03680130696 0xdd432f824b0169 0x19fc0a8869080b3 0x25c007806d012e))) (q (q (w 0x1a1c036801f0006 0x802001c0750026 0x1b400782530142 0xc9c00986870006) (w 0x1a2c03680130696 0x4e04a80608007 0x19fa00fc05f0d21 0x1634348405f80ea)) (q (w 0x182c0bd406180be 0x1cf408982fd0cbe 0xd2c0dd86910f3a 0xeac03684510006) (w 0xc02f80610c92 0x7c33f406188a2 0x1d4030804500aa 0x3c347806d001e))))) (q (q (q (q (w 0x7e036803700da 0x422030c2f100cd 0xd4c043829f0742 0x3740a380bf01aa) (w 0x24a431b804f02ae 0x178c12982330cbe 0x18ac316860b0ee6 0x93c11386dd0fd2)) (q (w 0x7c1f0806d0696 0x1a040dd84510006 0xca033c05f015a 0x126c0a2846105de) (w 0x192403382051232 0xce02f81bb0696 0x55c06e81470575 0x4e40dd82bf009e))) (q (q (w 0x1d9c305865f0c6e 0x1edc1d581ff01f2 0x7c1f0806d0066 0xce02f84510006) (w 0x197c17882bb00a1 0x16c32487b701f2 0xcc14e837700aa 0x1144001801f07c2)) (q (w 0xce036800f0d1e 0x1a12028c37700c1 0x11c32440338066 0xd9c01d865f0f6e) (w 0x1144001803300c3 0x20d40ac401f803e 0x231406581bb0182 0x1a3c1a283430222)))) (q (q (q (w 0xc940c4807f0576 0x114400f803306ce 0x144200fc0750cfe 0x186c2dc803380ca) (w 0x7c004869080cb 0x7c341406780da 0x1c34374803280eb 0xa7c34040338746)) (q (w 0xe8c01985df06f2 0x19c138868f09e2 0x1d400084510006 0x9603a802500da) (w 0x62c2a3802d03f1 0x18a436f8379126a 0xad401985c70bbe 0xc741f0868f09e2))) (q (q (w 0xa740c9868304e2 0x7c2288003004a 0xd2012c68500ce 0xb61b780cf054e) (w 0x52c16a858f083d 0xfa402f80530ede 0x7417e802d0cbe 0xa0416882b704b2)) (q (w 0xa2c4308683006e 0x441b7805d00aa 0x7c012834b00fe 0x7603684510006) (w 0x192432f83ab11f1 0x178c0dd858d0e7a 0x7e03684e50c2a 0xf5c3088393084d)))))) (q (q (q (q (q (w 0xda405f85b30bb2 0x1a1c1ba858d00d2 0x139430686e7003e 0x1a2c08786910d02) (w 0x17c036800f003a 0x1a1a00fc06d0122 0x19240bc806d05d2 0x1b434882370cbe)) (q (w 0x16c028801d008a 0x1b4048801f00aa 0x11c42bb401f8d0a 0x3401586e70ad6) (w 0x87413f860d091e 0x1a2c087868109ca 0x3600e806d07c2 0x2fc340809b00b1))) (q (q (w 0xc343837500d2 0x244036801f001a 0x1edc324400380da 0x45c343400d8cbe) (w 0x7c028805b001a 0x1b4048800300aa 0x1434840038d0a 0x16036801d0006)) (q (w 0x192006c01d0d15 0x5dc15a831d02d2 0x1b41f0800d0d06 0x1427885090006) (w 0x244001806d064e 0x11c001c68500da 0xc9405881b4800b 0x4841f488890d06)))) (q (q (q (w 0x1416586490cbe 0x1c348836f00aa 0x21e2006c06d0006 0xd0c27283e90726) (w 0x19d415d80270cbe 0xd9c19281890076 0x1c348800d0022 0x4200fc06d0006)) (q (w 0x7c347800d00c2 0x1b400180070d22 0x1a3c2468752801b 0x4841f487b70392) (w 0x163c32482d50cbe 0x6ec34180050596 0x8dc05e836f00aa 0x34233846b021e))) (q (q (w 0xc003869100be 0x3600e868b00da 0xc00682830d0d 0x220408b86808023) (w 0x1a0c08f86210e96 0x1427886490022 0x34343836d014a 0x17c12286910d16)) (q (w 0x1b40018007003a 0x61423884908007 0x4dc19a88d2800b 0x1a3c00180b30006) (w 0x23c09d8222800f 0xc014400d8006 0x76c0e2800c8023 0x66c09b833503be))))) (q (q (q (q (w 0xc00385090166 0xc8c1cf806a800f 0x1dc42358310801b 0xa5c04c83970ade) (w 0x24d4152841d0532 0x1bd430786e907c2 0x13c430a85e30c1a 0x7e0d4802e803b)) (q (w 0x6c0d4802f01e1 0xccc19a832f0416 0x4dc23e88d30202 0xb3c0e0401b8006) (w 0x4dc02e805502aa 0xd82012c36f0006 0x7bc04084cd0512 0x2e40e281d703b6))) (q (q (w 0x56401e81bd087e 0x46c17d804301a2 0x23c01281370126 0x9e00184f1000e) (w 0xa600580490381 0xa401380370dad 0xe6401280930236 0x1a3c0018137000e)) (q (w 0x632013c6850036 0x42c0ed85df0116 0x6f421f863f038a 0x46c014804302b2) (w 0x196401281fb0d5a 0x1adc1d1808f0732 0x1a3c013800909ba 0x1a1409b80070036)))) (q (q (q (w 0xebc31c40278006 0x192c01489470086 0x23c1cc8693010a 0x4dc049811b0336) (w 0xae3478003000e 0xcbc105801f0051 0xac46983330732 0x1c01280930236)) (q (w 0x9c3428003026e 0x7c0cd869e803f 0xc2200fc003004e 0x1a44012c3e109e2) (w 0x24047801b0d1e 0x1a34001801f000e 0x6ba00fc00300ee 0x7c34780070f66))) (q (q (w 0xa63d9801e804f 0xf8404780630c9d 0x1c435186bb04fe 0x1a1427180070706) (w 0xae00187030f5e 0x1dc345807d0d01 0x1ebc34287030056 0x7c01480270f16)) (q (w 0xc0ef401f8006 0xa6001809e804f 0x712015c003015d 0xc10f402d8006) (w 0xce0018730805f 0xc8201ac0030435 0xc197403b8006 0x11e00180a2808b)))))))) (q (q (q (q (q (q (w 0x59a028c0030599 0xc19e40538006 0x176001834080b3 0xd3202fc003014d) (w 0xc1ad40618006 0x196001813e80c7 0x532033c0030125 0xc13040698006)) (q (w 0x1b6001835c80d7 0x98a038c0030165 0xc12040758006 0x1fe001831280fb) (w 0xb7a040c0030155 0xc09b40858006 0x226001819a810f 0x4d2045c00306fd))) (q (q (w 0xc1cc40938006 0x23e001808e812b 0xa8a04cc00301f9 0xc01c409b8006) (w 0x5600180148073 0x3fa04ec0030189 0xc03b409f8006 0xe001811a80ef)) (q (w 0xafc005802901bd 0xa02ec2f100ba 0x19c2734003800e 0x2861bd8087000e) (w 0x19c001810f0ecd 0x1924407813d0762 0x6c047868f012a 0x1a340038683010e)))) (q (q (q (w 0x1dc00f868706d6 0x6e050868c8007 0x1a1c0038003064e 0x2400d4003803e) (w 0x1c34380030d22 0xb40b14003803e 0x6e04b86b6800f 0x1c4192804d007d)) (q (w 0xc0308111003f 0x9f41b3801e805b 0x1e3200fc00300c2 0x180417c403f901e) (w 0x1bd432f804d8a42 0x1841c9803f0c36 0xb4347801f00ee 0x1a0c343868506ce))) (q (q (w 0x243c45f8846803f 0x1c401d8367019e 0xe32016c003064a 0x1a402380810126) (w 0xb4341403f819e 0x11e1bb805c805b 0x7e00f802d0d09 0xbc09680f70995)) (q (w 0xe4c16a8069010a 0x149420e868f0966 0x49430083e9009a 0x183c37186890a42) (w 0x18542f1860d0dea 0x212a016c00309ca 0x384014802b0e76 0xa6001836f00aa))))) (q (q (q (q (w 0xb64094823f02d9 0xb5432485ef02fe 0x205403f868f007e 0x33c01485c10d02) (w 0x1c342f1802d0cbe 0xcc4272860f0c2a 0x392015c0030d12 0xa2c1b780551096)) (q (w 0xcc401582370c16 0x7e3438003003e 0x1a32015c0c101b9 0x7e342867f003e) (w 0x1c40058093004d 0x24c005402780da 0x1ebc044801e805b 0x1c02c401f8d0a))) (q (q (w 0x1a32003c919002a 0xbe00f80158526 0xc1c00285b100dd 0x17cc2f182a508f6) (w 0x123c374816b0dce 0x183c30686150452 0x10c427287e9043a 0x1a2427883e108ce)) (q (w 0x7427240058006 0x18dc30586810256 0x1a2c003804f00aa 0xf840b986490006) (w 0x24c17a401d89e2 0x88448c865f00ca 0x65434582b500aa 0x20427885090696)))) (q (q (q (w 0x1400e80250006 0x7c017868d0cfe 0x59200ec8c3000b 0x7c002834b023a) (w 0x197c1c0805c804b 0x1a02017c4f10442 0xc344868b033e 0xe8c3c583e1005e)) (q (w 0x7400f867f0d06 0x211a002c005004a 0x224002401d89a2 0x32c01640058d0e) (w 0x154014828d007a 0xdb407383190752 0x9606480de803f 0x2a014c0030d11))) (q (q (w 0x26c04582c300ae 0x661b6801904b6 0x45200fc031003d 0x1140b88515061a) (w 0x844a0826a805b 0x6402281a9005a 0x8c002401986da 0x6600c80048043)) (q (w 0xc9401d8893108d 0x1a0403a80330d06 0x1a3c1b6801f0c92 0x84002868d0006) (w 0x18aa00cc0190052 0x64342401f835a 0x641b586848033 0x20340484019800a)))))) (q (q (q (q (q (w 0x92010c34b0cbe 0x172011c37500e2 0x1822012c6ad0d4e 0x19aa016c37300e2) (w 0xc9c35b822f004a 0xa74016803905ee 0x96002834b082a 0xa4010801f0d01)) (q (w 0x14011868d0032 0x1a3200fc019004a 0xd2c20a801f064e 0x143dc80050032) (w 0x15402d400580ee 0x7e00280368033 0x1434280170dad 0x1a3c00a8005006e))) (q (q (w 0x1ac04d801c802b 0xc0401b40178006 0x7600280150036 0x14ac161806305cd) (w 0x27c04e82b30132 0x114421b824509ba 0x14c00280030dae 0x6c08e801d0dae)) (q (w 0x56002868f002a 0x18da00ec01f0d19 0x1a4403d80130096 0x232009c0050cbe) (w 0x1409282e505c6 0x64340825d0026 0x185437185f30bc6 0x1a1c272860f0c1a)))) (q (q (q (w 0x6c00a843102b6 0x7401484670002 0x2343404013800a 0x17cc32f82c5008e) (w 0xf8c1ef86e30dd2 0x223c43b860f0c1a 0x4a41d584e500e6 0x1d6200cc00508ce)) (q (w 0x23417083f1046a 0x3437385f304ba 0x2414307860d0dc6 0x8c32f802d0d02) (w 0x64343837500fa 0xcc0098649101e 0x6c00a85090862 0x7401484670002))) (q (q (w 0x440154001800a 0x4346400d8102 0x1600286908003 0xcc14e87250c11) (w 0x4600280090662 0x40c33186030105 0x36402f8145001a 0x9c03c800b006a)) (q (w 0x1c02080490086 0x136c0048071092e 0x13c003400b8006 0x178c1f1804b0c6e) (w 0xc34489050c2a 0x185434385a50016 0x1a04324890502b6 0x7c00086890d16))))) (q (q (q (w 0xc00880050012 0x125c0de84aa800f 0x144c31b82fd08e6 0xeac0948947111e) (w 0x504142400b83f6 0xdd403e801703c6 0x144374800b0d0e 0x1a0448280330c1e)) (q (w 0x3ec344868b0c16 0x3c3478011000e 0xcc40008245003e 0x1a3400180050012) (w 0x438180048003 0x890cfe 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h76 h80 h81 h91 h116 h120 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2717448 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1521,Z2414,Z3822⟩,⟨(R u1 Z411 1),Z1774,(R u120 Z2792 120),(R (R Z4053 u27 27) u91 91)⟩,⟨Z697,Z2020,(R u121 Z3143 121),Z697⟩,⟨(R u85 Z1112 85),(R u76 Z2269 76),Z3564,(R u85 Z1112 85)⟩⟩,⟨⟨Z88,Z1546,(R (R Z2460 u44 44) u64 64),Z3876⟩,⟨(R u76 Z489 76),Z1830,(R u120 Z2842 120),Z4078⟩,⟨Z781,(R u57 Z2074 57),Z3211,Z781⟩,⟨Z1196,Z2340,Z3654,Z1196⟩⟩,⟨⟨Z141,(R Z1600 u91 91),(R Z2563 u58 58),Z3916⟩,⟨Z525,(R u101 Z1895 101),(R u121 Z2936 121),Z4131⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R Z2164 u122 122),Z3322,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u57 Z1245 57),Z2366,Z3713,(R u57 Z1245 57)⟩⟩,⟨⟨Z288,Z1727,(R Z2643 u116 116),Z3966⟩,⟨(R (R u76 Z615 76) u92 92),Z1958,(R Z3050 u91 91),(R (R u76 Z615 76) u92 92)⟩,⟨(R u85 Z1066 85),Z2222,Z3446,(R u85 Z1066 85)⟩,⟨(R u28 Z1407 28),Z2388,Z3760,(R u28 Z1407 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1532,Z2420,Z3833⟩,⟨Z455,Z1797,Z2797,(R (R Z4057 u27 27) u91 91)⟩,⟨(R Z720 u80 80),(R Z2035 u56 56),Z3158,(R Z720 u80 80)⟩,⟨(R u21 Z1142 21),Z2299,Z3611,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1557,(R (R Z2485 u80 80) u128 128),Z3882⟩,⟨(R u76 Z496 76),(R Z1843 u44 44),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4106⟩,⟨Z793,(R u121 Z2100 121),(R Z3237 u59 59),Z793⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2344,Z3663,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R u28 Z1618 28),(R (R Z2589 u116 116) u122 122),(R (R Z3945 u27 27) u91 91)⟩,⟨(R u76 Z539 76),(R u37 Z1908 37),(R u121 Z2940 121),Z4139⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2169 u122 122),Z3331,(R (R Z988 u81 81) u91 91)⟩,⟨(R u121 Z1280 121),Z2370,Z3719,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z323 u5 5),Z1750,Z2650,Z3973⟩,⟨Z622,(R u37 Z1969 37),(R (R (R Z3101 u92 92) u122 122) u128 128),Z622⟩,⟨(R u21 Z1080 21),Z2254,Z3467,(R u21 Z1080 21)⟩,⟨(R u85 Z1481 85),Z2392,Z3773,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1538,Z2426,Z3860⟩,⟨Z469,Z1808,Z2824,(R (R Z4064 u27 27) u91 91)⟩,⟨Z747,Z2048,(R (R Z3181 u58 58) u64 64),Z747⟩,⟨(R u85 Z1158 85),Z2325,Z3618,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1574 u27 27),(R u57 Z2490 57),Z3896⟩,⟨(R u76 Z500 76),Z1866,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4113⟩,⟨(R u84 Z921 84),Z2117,(R Z3260 u128 128),(R u84 Z921 84)⟩,⟨(R u84 Z1220 84),Z2348,Z3670,(R u84 Z1220 84)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z1654 u92 92) u128 128),Z2594,Z3951⟩,⟨(R u76 Z547 76),(R u101 Z1932 101),(R u121 Z2944 121),Z4147⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z2194 u44 44) u59 59),Z3385,(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1313 u58 58),Z2374,Z3733,(R Z1313 u58 58)⟩⟩,⟨⟨(R Z349 u69 69),Z1756,(R (R Z2673 u20 20) u56 56),(R (R Z4034 u27 27) u91 91)⟩,⟨Z648,(R u101 Z1986 101),(R u57 Z3106 57),Z648⟩,⟨(R u85 Z1103 85),(R u76 Z2259 76),Z3517,(R u85 Z1103 85)⟩,⟨Z1504,Z2400,Z3780,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1542,Z2444,Z3868⟩,⟨Z479,(R Z1813 u97 97),(R u120 Z2838 120),Z4070⟩,⟨(R Z772 u80 80),(R u120 Z2054 120),(R (R Z3206 u122 122) u128 128),(R Z772 u80 80)⟩,⟨(R u85 Z1169 85),Z2333,Z3635,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1588,Z2541,Z3903⟩,⟨Z504,(R Z1870 u116 116),(R u57 Z2926 57),Z4122⟩,⟨(R u84 Z925 84),(R (R Z2141 u44 44) u58 58),Z3317,(R u84 Z925 84)⟩,⟨(R u84 Z1225 84),Z2358,Z3707,(R u84 Z1225 84)⟩⟩,⟨⟨Z262,Z1712,(R Z2615 u59 59),Z3958⟩,⟨(R u76 Z600 76),(R u101 Z1937 101),(R u121 Z3028 121),Z4167⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2218,Z3424,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2383,Z3752,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R Z404 u80 80),(R Z1763 u97 97),(R (R Z2776 u53 53) u56 56),Z4042⟩,⟨(R Z668 u69 69),(R u101 Z1997 101),(R u57 Z3118 57),(R Z668 u69 69)⟩,⟨(R u85 Z1107 85),(R u76 Z2265 76),Z3524,(R u85 Z1107 85)⟩,⟨Z1515,Z2409,Z3810,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1527,Z2415,Z3823⟩,⟨(R u1 Z414 1),Z1782,(R u120 Z2793 120),(R (R Z4054 u27 27) u91 91)⟩,⟨Z707,Z2022,(R u121 Z3144 121),Z707⟩,⟨Z1128,Z2270,Z3566,Z1128⟩⟩,⟨⟨(R u1 Z90 1),Z1550,(R (R Z2461 u44 44) u64 64),Z3878⟩,⟨Z491,(R Z1839 u44 44),Z2849,Z4103⟩,⟨Z786,(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64),Z786⟩,⟨(R (R Z1205 u20 20) u56 56),Z2341,Z3656,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z1605 u91 91),(R Z2565 u58 58),Z3917⟩,⟨Z530,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2937 121),Z4133⟩,⟨(R u84 Z968 84),(R Z2166 u122 122),Z3325,(R u84 Z968 84)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2367,Z3715,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z290,Z1729,(R Z2644 u116 116),Z3969⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u37 Z1959 37),Z3052,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2250,Z3449,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z2389,Z3762,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1533,Z2421,Z3854⟩,⟨Z459,Z1799,(R Z2804 u117 117),(R (R Z4058 u27 27) u91 91)⟩,⟨(R Z723 u80 80),(R u120 Z2043 120),Z3166,(R Z723 u80 80)⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3613,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1562,(R (R Z2486 u80 80) u128 128),Z3883⟩,⟨(R u76 Z497 76),(R Z1844 u44 44),(R u120 (R Z2908 u116 116) 120),Z4107⟩,⟨Z797,(R u121 Z2102 121),Z3257,Z797⟩,⟨Z1216,Z2345,Z3665,Z1216⟩⟩,⟨⟨(R u76 Z182 76),(R Z1630 u64 64),(R (R Z2591 u116 116) u122 122),Z3946⟩,⟨(R u76 Z542 76),(R u37 Z1910 37),(R u121 Z2941 121),Z4140⟩,⟨(R u84 Z1018 84),Z2170,Z3333,(R u84 Z1018 84)⟩,⟨Z1288,Z2371,Z3721,Z1288⟩⟩,⟨⟨Z331,Z1752,Z2655,Z3978⟩,⟨(R Z643 u5 5),(R u37 Z1970 37),(R (R (R Z3102 u92 92) u116 116) u122 122),(R Z643 u5 5)⟩,⟨(R u21 Z1081 21),Z2255,Z3500,(R u21 Z1081 21)⟩,⟨(R u85 Z1487 85),Z2394,Z3774,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1539,Z2427,Z3861⟩,⟨Z476,Z1809,(R (R Z2829 u53 53) u56 56),Z4067⟩,⟨Z748,(R u120 Z2049 120),(R (R Z3184 u58 58) u64 64),Z748⟩,⟨(R u85 Z1166 85),Z2329,Z3619,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1582,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3897⟩,⟨(R u76 Z501 76),(R Z1867 u116 116),(R u57 Z2923 57),Z4114⟩,⟨(R u84 Z922 84),Z2135,(R Z3261 u128 128),(R u84 Z922 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2353,Z3672,(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2600,Z3952⟩,⟨Z551,(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R Z2195 u44 44) u59 59),Z3412,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1319,Z2376,Z3735,Z1319⟩⟩,⟨⟨(R Z352 u69 69),Z1758,Z2753,Z4038⟩,⟨Z651,(R u101 Z1987 101),(R u57 Z3111 57),Z651⟩,⟨(R u85 Z1104 85),Z2260,Z3519,(R u85 Z1104 85)⟩,⟨Z1507,Z2401,Z3784,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1543,(R (R Z2456 u44 44) u64 64),Z3873⟩,⟨(R Z480 u12 12),(R Z1814 u97 97),(R u120 Z2839 120),Z4071⟩,⟨(R Z773 u80 80),Z2064,(R (R Z3207 u122 122) u128 128),(R Z773 u80 80)⟩,⟨(R u85 Z1170 85),Z2335,Z3645,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1589,Z2547,Z3906⟩,⟨Z505,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),Z4123⟩,⟨Z927,(R (R Z2143 u44 44) u58 58),Z3318,Z927⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2359,Z3708,(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z284,Z1723,(R Z2618 u59 59),Z3959⟩,⟨(R u76 Z606 76),(R u101 Z1938 101),(R u121 Z3036 121),(R u76 Z606 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2219,Z3425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2385,Z3756,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z405 u80 80),Z1765,(R (R Z2777 u53 53) u56 56),Z4043⟩,⟨Z671,(R u101 Z2000 101),(R u121 Z3132 121),Z671⟩,⟨(R u85 Z1109 85),Z2266,Z3525,(R u85 Z1109 85)⟩,⟨Z1516,Z2411,Z3816,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1529,Z2416,Z3825⟩,⟨(R u1 Z417 1),(R Z1788 u33 33),(R u120 Z2794 120),(R (R Z4055 u27 27) u91 91)⟩,⟨Z714,Z2029,(R u121 Z3150 121),Z714⟩,⟨Z1129,Z2276,Z3569,Z1129⟩⟩,⟨⟨(R u1 Z99 1),Z1551,(R Z2482 u128 128),Z3880⟩,⟨Z492,(R Z1840 u44 44),Z2850,Z4104⟩,⟨Z787,(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64),Z787⟩,⟨(R u84 Z1213 84),Z2342,Z3658,(R u84 Z1213 84)⟩⟩,⟨⟨(R u76 Z176 76),Z1606,(R Z2567 u58 58),Z3940⟩,⟨(R (R Z533 u12 12) u27 27),(R u37 Z1906 37),(R u121 Z2938 121),Z4134⟩,⟨(R u84 Z969 84),(R Z2167 u122 122),Z3327,(R u84 Z969 84)⟩,⟨(R u121 Z1268 121),Z2368,Z3716,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1735 u33 33),(R Z2645 u116 116),Z3970⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u37 Z1960 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R u21 Z1077 21),Z2251,Z3458,(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),Z2390,Z3763,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1536,Z2424,Z3858⟩,⟨Z465,Z1800,Z2806,(R (R Z4062 u27 27) u91 91)⟩,⟨Z724,(R u120 Z2045 120),(R (R Z3179 u58 58) u64 64),Z724⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3614,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1563,(R (R Z2487 u80 80) u128 128),Z3885⟩,⟨(R u76 Z498 76),Z1846,(R (R u120 Z2909 120) u128 128),Z4111⟩,⟨Z883,(R u121 Z2106 121),(R Z3258 u128 128),Z883⟩,⟨(R u120 Z1217 120),Z2346,Z3666,(R u120 Z1217 120)⟩⟩,⟨⟨(R u84 Z183 84),Z1634,(R Z2592 u122 122),Z3949⟩,⟨(R u76 Z543 76),(R u37 Z1911 37),(R u121 Z2942 121),Z4141⟩,⟨(R u84 Z1021 84),(R (R Z2191 u44 44) u59 59),Z3337,(R u84 Z1021 84)⟩,⟨(R u28 Z1300 28),Z2372,Z3722,(R u28 Z1300 28)⟩⟩,⟨⟨Z334,Z1753,Z2661,Z3979⟩,⟨Z645,(R u37 Z1974 37),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z645⟩,⟨(R u21 Z1083 21),(R u76 Z2256 76),Z3505,(R u21 Z1083 21)⟩,⟨Z1496,Z2395,Z3775,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1540,Z2435,Z3863⟩,⟨Z477,Z1811,(R (R Z2830 u53 53) u56 56),Z4068⟩,⟨Z749,(R u120 Z2051 120),Z3204,Z749⟩,⟨(R u85 Z1167 85),Z2330,Z3620,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1583,(R u121 Z2516 121),Z3901⟩,⟨Z502,(R Z1868 u116 116),(R u57 Z2924 57),Z4117⟩,⟨(R u84 Z923 84),(R (R Z2138 u44 44) u58 58),(R Z3262 u128 128),(R u84 Z923 84)⟩,⟨Z1222,Z2354,Z3689,Z1222⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2601,Z3953⟩,⟨(R Z564 u91 91),(R u101 Z1934 101),(R u121 Z3026 121),Z4153⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2214,Z3415,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1331,Z2379,Z3742,Z1331⟩⟩,⟨⟨(R Z400 u80 80),(R Z1760 u97 97),Z2770,Z4039⟩,⟨Z656,(R u101 Z1988 101),(R u57 Z3112 57),Z656⟩,⟨(R u85 Z1105 85),(R u76 Z2262 76),Z3521,(R u85 Z1105 85)⟩,⟨Z1511,Z2406,Z3789,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1544,(R (R Z2458 u44 44) u64 64),Z3874⟩,⟨(R u76 Z486 76),Z1818,(R u120 Z2840 120),Z4072⟩,⟨Z776,(R u57 Z2067 57),(R Z3209 u122 122),Z776⟩,⟨(R u85 Z1171 85),Z2336,Z3652,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1595,Z2553,Z3907⟩,⟨Z510,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4126⟩,⟨(R Z934 u81 81),Z2154,Z3319,(R Z934 u81 81)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2361,Z3710,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z285,Z1724,(R Z2641 u116 116),Z3964⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u101 Z1939 101),(R u121 Z3037 121),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u85 Z1060 85),Z2220,Z3430,(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),Z2386,Z3758,(R Z1339 u122 122)⟩⟩,⟨⟨Z406,Z1770,(R u120 Z2790 120),Z4048⟩,⟨Z678,Z2011,(R u121 Z3137 121),Z678⟩,⟨(R u85 Z1110 85),(R u76 Z2267 76),Z3546,(R u85 Z1110 85)⟩,⟨Z1518,Z2412,Z3820,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1530,Z2417,Z3830⟩,⟨(R u65 Z443 65),Z1796,(R u120 Z2795 120),(R (R Z4056 u27 27) u91 91)⟩,⟨(R Z719 u80 80),(R Z2034 u56 56),(R Z3155 u117 117),(R Z719 u80 80)⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),Z3598,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1553,(R (R Z2484 u80 80) u128 128),Z3881⟩,⟨Z495,(R Z1842 u44 44),(R u120 Z2888 120),Z4105⟩,⟨Z792,(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64),Z792⟩,⟨(R u84 Z1214 84),Z2343,Z3661,(R u84 Z1214 84)⟩⟩,⟨⟨(R u76 Z178 76),Z1609,(R (R Z2588 u116 116) u122 122),Z3944⟩,⟨(R (R Z536 u12 12) u27 27),(R u37 Z1907 37),(R u121 Z2939 121),Z4138⟩,⟨(R u84 Z972 84),(R Z2168 u122 122),Z3328,(R u84 Z972 84)⟩,⟨(R u121 Z1271 121),Z2369,Z3718,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z298 u69 69),Z1749,Z2649,Z3972⟩,⟨Z621,(R u37 Z1961 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z621⟩,⟨(R u21 Z1079 21),(R u76 Z2253 76),Z3460,(R u21 Z1079 21)⟩,⟨(R u85 Z1475 85),Z2391,Z3764,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1537,Z2425,Z3859⟩,⟨Z466,Z1801,Z2823,(R (R Z4063 u27 27) u91 91)⟩,⟨Z736,(R u120 Z2047 120),(R (R Z3180 u58 58) u64 64),Z736⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3615,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1569,Z2488,Z3886⟩,⟨(R u76 Z499 76),(R Z1865 u116 116),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4112⟩,⟨(R u84 Z920 84),(R u121 Z2109 121),(R Z3259 u128 128),(R u84 Z920 84)⟩,⟨(R u84 Z1219 84),Z2347,Z3668,(R u84 Z1219 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z1653 u80 80) u92 92),(R (R Z2593 u116 116) u122 122),Z3950⟩,⟨(R u76 Z545 76),Z1931,(R u121 Z2943 121),Z4146⟩,⟨(R u84 Z1027 84),(R (R Z2193 u44 44) u59 59),Z3341,(R u84 Z1027 84)⟩,⟨Z1305,Z2373,Z3724,Z1305⟩⟩,⟨⟨Z335,Z1754,(R (R Z2669 u20 20) u56 56),Z3980⟩,⟨Z647,(R u101 Z1985 101),Z3105,Z647⟩,⟨(R u21 Z1085 21),(R u76 Z2258 76),Z3506,(R u21 Z1085 21)⟩,⟨Z1500,Z2399,Z3776,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1541,Z2437,Z3866⟩,⟨Z478,(R Z1812 u97 97),(R u120 Z2837 120),Z4069⟩,⟨Z761,(R u120 Z2053 120),(R (R Z3205 u122 122) u128 128),Z761⟩,⟨(R u85 Z1168 85),Z2332,Z3632,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1587,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3902 u27 27) u91 91)⟩,⟨Z503,(R Z1869 u116 116),(R u57 Z2925 57),Z4121⟩,⟨(R u84 Z924 84),(R (R Z2140 u44 44) u58 58),Z3263,(R u84 Z924 84)⟩,⟨(R u120 Z1223 120),Z2356,Z3694,(R u120 Z1223 120)⟩⟩,⟨⟨Z261,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2606,Z3954⟩,⟨(R u76 Z593 76),(R u101 Z1936 101),(R u121 Z3027 121),Z4166⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2217,Z3420,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2382,Z3746,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R Z401 u80 80),(R Z1761 u97 97),Z2771,Z4041⟩,⟨(R Z665 u69 69),(R u101 Z1995 101),(R u57 Z3117 57),(R Z665 u69 69)⟩,⟨(R u85 Z1106 85),(R u76 Z2264 76),Z3522,(R u85 Z1106 85)⟩,⟨Z1513,Z2408,Z3797,Z1513⟩⟩⟩,⟨⟨⟨Z87,Z1545,(R Z2459 u64 64),Z3875⟩,⟨(R u76 Z488 76),Z1824,(R u120 Z2841 120),Z4076⟩,⟨Z779,(R u57 Z2070 57),(R (R Z3210 u122 122) u128 128),Z779⟩,⟨Z1182,Z2339,Z3653,Z1182⟩⟩,⟨⟨Z139,Z1599,(R Z2562 u58 58),Z3915⟩,⟨Z512,(R u101 Z1891 101),(R u121 Z2935 121),Z4130⟩,⟨Z936,Z2161,Z3321,Z936⟩,⟨(R u120 Z1228 120),Z2362,Z3712,(R u120 Z1228 120)⟩⟩,⟨⟨Z287,Z1726,(R Z2642 u116 116),(R (R Z3965 u27 27) u91 91)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u101 Z1941 101),(R u121 Z3039 121),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u85 Z1062 85),Z2221,Z3445,(R u85 Z1062 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2387,Z3759,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z1773,(R u120 Z2791 120),(R (R Z4050 u27 27) u91 91)⟩,⟨Z694,Z2016,(R u121 Z3138 121),Z694⟩,⟨(R u85 Z1111 85),(R u76 Z2268 76),Z3560,(R u85 Z1111 85)⟩,⟨Z1519,Z2413,Z3821,Z1519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
