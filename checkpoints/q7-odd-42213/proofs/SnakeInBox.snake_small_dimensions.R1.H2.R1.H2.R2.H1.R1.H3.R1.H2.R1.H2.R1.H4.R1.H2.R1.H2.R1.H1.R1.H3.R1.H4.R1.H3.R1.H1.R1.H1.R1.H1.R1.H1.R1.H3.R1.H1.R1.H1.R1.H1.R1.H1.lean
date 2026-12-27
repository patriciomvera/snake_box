import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2734702 : Store4 := (node (node (node (node (node (lf 155653) (lf 1532079) (lf 123709890928797) (lf 3391845)) (node (lf 13892722831) (lf 846776247694688404) (lf 1974501) (lf 1277980)) (node (lf 10268893331) (lf 1630279) (lf 1139548160517701820) (lf 10268893331)) (node (lf 10805813401) (lf 14295916691) (lf 3244331) (lf 10805813401))) (node (node (lf 9463472261) (lf 7449485359) (lf 12913288357382577635406) (lf 3457393)) (node (lf 7748434236364146507923) (lf 1531963) (lf 62129856897103) (lf 139650057355316)) (node (lf 7896026202252887867526) (lf 1794255) (lf 3187075) (lf 7896026202252887867526)) (node (lf 29140078338053) (lf 120960574963860) (lf 3350935) (lf 29140078338053))) (node (node (lf 4765048839) (lf 62125695672361) (lf 53332555735073) (lf 3539325)) (node (lf 46732801187861) (lf 1564735) (lf 1657386792527724592) (lf 123159530176596)) (node (lf 1270064576834265106) (lf 6376005711) (lf 3178761) (lf 1270064576834265106)) (node (lf 30239724216359) (lf 6241869907) (lf 3162443) (lf 30239724216359))) (node (node (lf 9740061023700435124228) (lf 3691405331) (lf 1603340847750594596) (lf 139647641436176)) (node (lf 99516339626117) (lf 1144019321196298414) (lf 8389615707) (lf 126459138850916)) (node (lf 10403111055) (lf 62128917192721) (lf 3391773) (lf 10403111055)) (node (lf 1384489) (lf 68725987057693) (lf 3473751) (lf 1384489)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 139103053717661) (lf 3539301)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 1941613) (lf 126454307012636)) (node (lf 12282175639) (lf 56630687883271) (lf 1720444884831944766) (lf 12282175639)) (node (lf 15100813465) (lf 1744981) (lf 3391797) (lf 15100813465))) (node (node (lf 11074117765) (lf 12819243183) (lf 15101321431) (lf 3359091)) (node (lf 46730922074131) (lf 16845873339) (lf 62129856700463) (lf 126456051843126)) (node (lf 18143619768329) (lf 6241787981) (lf 3252619) (lf 18143619768329)) (node (lf 10773348923201055662084) (lf 1761367) (lf 3473729) (lf 10773348923201055662084))) (node (node (lf 11208351879) (lf 7583703081) (lf 1585320401457250336) (lf 3441023)) (node (lf 86321931657363) (lf 8523341879) (lf 811091) (lf 138552693194836)) (node (lf 981886983818403986) (lf 7449862223) (lf 3244301) (lf 981886983818403986)) (node (lf 56627600613383) (lf 9224371956933029675162) (lf 3293515) (lf 56627600613383))) (node (node (lf 84122371432581) (lf 12550856883) (lf 130307497435301) (lf 1245208)) (node (lf 6641530511650192507012) (lf 175926021586976) (lf 17114833147) (lf 138553901154406)) (node (lf 999903581619568790) (lf 123709085556881) (lf 3309861) (lf 999903581619568790)) (node (lf 1333091880732508196) (lf 105181121531399715726983244) (lf 3277149) (lf 1333091880732508196)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 69825498701915) (lf 3457383)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 68727060930637) (lf 100066832859176)) (node (lf 118209782161559) (lf 118211393151111) (lf 2089213) (lf 118209782161559)) (node (lf 123705863938193) (lf 1531274456545771540) (lf 3522869) (lf 123705863938193))) (node (node (lf 13221798021) (lf 12819226767) (lf 17114587355) (lf 3187075)) (node (lf 15944596496389) (lf 139100906021045) (lf 140203773255855) (lf 1753174)) (node (lf 1261025489527685128) (lf 7315497029) (lf 3326211) (lf 1261025489527685128)) (node (lf 99517145063557) (lf 1540278906820018198) (lf 3178821) (lf 99517145063557))) (node (node (lf 13356032135) (lf 97318390276241) (lf 15101305041) (lf 83572547584016)) (node (lf 117108525670547) (lf 11732696719070832541742) (lf 2056403) (lf 126458199326806)) (node (lf 121508719763613) (lf 16040714439) (lf 3293463) (lf 121508719763613)) (node (lf 10847144907794660253702) (lf 53332555816989) (lf 3391829) (lf 10847144907794660253702))) (node (node (lf 756683911430455428) (lf 169328347856932) (lf 1612349146651181094) (lf 125354526933016)) (node (lf 47830433718291) (lf 55531042021381) (lf 1144052860663316666) (lf 47830433718291)) (node (lf 1318945) (lf 1728595) (lf 3326247) (lf 1318945)) (node (lf 11342766217) (lf 105181121531399715324264476) (lf 3375457) (lf 11342766217)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 69825364451415) (lf 3285391)) (node (lf 10134659219) (lf 104465887019158) (lf 13429734148748914294828) (lf 131952670539816)) (node (lf 12282159239) (lf 126457663250566) (lf 2072801) (lf 12282159239)) (node (lf 55528357437477) (lf 121510330785989) (lf 3473719) (lf 55528357437477))) (node (node (lf 2617319431) (lf 62125695688745) (lf 17114587343) (lf 3416479)) (node (lf 46730922074117) (lf 139100905971869) (lf 62129856716849) (lf 1966192)) (node (lf 87971199107220) (lf 14832738501) (lf 3457285) (lf 87971199107220)) (node (lf 125906229502117) (lf 118211594469526) (lf 3211591) (lf 125906229502117))) (node (node (lf 22541666164743) (lf 3691421747) (lf 15436906723) (lf 116557896908816)) (node (lf 117108525703317) (lf 12819292335) (lf 1728691) (lf 126458870415456)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 3424537) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 68725987057749) (lf 3539285) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 1071983720075411622) (lf 139648178307096)) (node (lf 47832446984211) (lf 117111747289221) (lf 208915598884956) (lf 47832446984211)) (node (lf 2214797329) (lf 6107619411) (lf 3457321) (lf 2214797329)) (node (lf 483373) (lf 121510733455517) (lf 3490145) (lf 483373))))) (node (node (node (node (lf 141838207991812) (lf 12483674284) (lf 123709890863261) (lf 3424613)) (node (lf 113811198713999) (lf 103366241058964) (lf 1876137) (lf 116558702215196)) (node (lf 100615582834835) (lf 56630687948871) (lf 2089087) (lf 100615582834835)) (node (lf 10805813393) (lf 14698602707) (lf 3309867) (lf 10805813393))) (node (node (lf 10000343173) (lf 4228243495) (lf 123710025195735) (lf 3482023)) (node (lf 1220629) (lf 4228341787) (lf 62129856897071) (lf 1490998)) (node (lf 1253401) (lf 14631420108) (lf 3195139) (lf 1253401)) (node (lf 55528894341157) (lf 117112082825364) (lf 3375425) (lf 55528894341157))) (node (node (lf 10134560903) (lf 3288702993) (lf 1585320401457348688) (lf 3359103)) (node (lf 46732801122309) (lf 4228341815) (lf 1007715) (lf 125358553464916)) (node (lf 10537361555) (lf 7449747535) (lf 3211529) (lf 10537361555)) (node (lf 56628003282983) (lf 6376087635) (lf 3195211) (lf 56628003282983))) (node (node (lf 84122371432583) (lf 12282405043) (lf 1603336999258325028) (lf 85772107743256)) (node (lf 117108525670533) (lf 21475344432) (lf 8389615675) (lf 131956697071716)) (node (lf 14966841487) (lf 12396716465226540220432) (lf 3522845) (lf 14966841487)) (node (lf 26940786663461) (lf 68725718556749) (lf 3490135) (lf 26940786663461)))) (node (node (node (lf 9798992004) (lf 3020201997) (lf 9298167940976811278492) (lf 3359079)) (node (lf 7674566190327676371080) (lf 1396149973036711974) (lf 68727060930661) (lf 131951865233436)) (node (lf 14429659287) (lf 1468220762757849094) (lf 1720444884026638398) (lf 14429659287)) (node (lf 15100813457) (lf 51132995624981) (lf 3424565) (lf 15100813457))) (node (node (lf 13221601413) (lf 12819226791) (lf 15101321423) (lf 3391859)) (node (lf 29139004465171) (lf 12819325083) (lf 69826438291535) (lf 131953610063926)) (node (lf 18143619751945) (lf 7315529805) (lf 3260675) (lf 18143619751945)) (node (lf 10773348927599370608644) (lf 52232641372183) (lf 3506497) (lf 10773348927599370608644))) (node (node (lf 13355835527) (lf 7583703057) (lf 1585320401323032608) (lf 3473791)) (node (lf 99516071190675) (lf 8523341871) (lf 811059) (lf 139652204838996)) (node (lf 1286173) (lf 14027448519) (lf 3178773) (lf 1286173)) (node (lf 56628540203047) (lf 1810525) (lf 3342667) (lf 56628540203047))) (node (node (lf 92918464454789) (lf 12282388627) (lf 1892455) (lf 116558433779736)) (node (lf 7822122132367603810436) (lf 21475229728) (lf 16980599003) (lf 139653412798566)) (node (lf 999903581619568782) (lf 132506252353681) (lf 3326245) (lf 999903581619568782)) (node (lf 1333088032240467976) (lf 105180088500219139439820828) (lf 3293533) (lf 1333088032240467976)))) (node (node (node (lf 2483101701) (lf 12684992677) (lf 53332690001999) (lf 3539303)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 68727060930605) (lf 1376296)) (node (lf 12282159251) (lf 127007486173319) (lf 2089201) (lf 12282159251)) (node (lf 123705863905425) (lf 1531270608053633044) (lf 3359031) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 140202699579599) (lf 3219847)) (node (lf 29139004497941) (lf 139100906021021) (lf 1080995317645164718) (lf 1835104)) (node (lf 1261025489527668744) (lf 7315628109) (lf 3350935) (lf 1261025489527668744)) (node (lf 125906229469349) (lf 1540282755446259734) (lf 3227973) (lf 125906229469349))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 15101304993) (lf 85771570872336)) (node (lf 117110136283283) (lf 12819325111) (lf 2056371) (lf 131955757547606)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 3326231) (lf 6936696433977169445004)) (node (lf 100617059377319) (lf 68725718605909) (lf 3424597) (lf 100617059377319))) (node (node (lf 9887797121270329483268) (lf 169328347856916) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 30238247673863) (lf 1459212463857246212) (lf 2072701) (lf 30238247673863)) (node (lf 2214830105) (lf 5839167571) (lf 3375401) (lf 2214830105)) (node (lf 11342749833) (lf 123709890978005) (lf 3408225) (lf 11342749833)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 69825364418639) (lf 3309935)) (node (lf 14161191059) (lf 100617260679318) (lf 139104127393965) (lf 139649252048936)) (node (lf 14429642887) (lf 745549) (lf 1974497) (lf 14429642887)) (node (lf 29139809902597) (lf 117112149942421) (lf 3506487) (lf 29139809902597))) (node (node (lf 4764803079) (lf 3288719377) (lf 1843297) (lf 3441021)) (node (lf 46732801155093) (lf 139100905906333) (lf 1657386792662171728) (lf 2064508)) (node (lf 84122707067016) (lf 15906480325) (lf 3514795) (lf 84122707067016)) (node (lf 125906229436549) (lf 122060220711062) (lf 3227975) (lf 125906229436549))) (node (node (lf 22541666164741) (lf 3959857203) (lf 1876069) (lf 123154966773776)) (node (lf 99516071190661) (lf 140200551833775) (lf 137454121795762) (lf 131956428636256)) (node (lf 12819112087) (lf 53331750412305) (lf 3490073) (lf 12819112087)) (node (lf 127005875298439) (lf 53332555767837) (lf 3359063) (lf 127005875298439))) (node (node (lf 112710479126669) (lf 103366241173668) (lf 1892581) (lf 92369446043676)) (node (lf 47832446984199) (lf 125907840311429) (lf 1711436586065690716) (lf 47832446984199)) (node (lf 53328528744465) (lf 5839151123) (lf 3522857) (lf 53328528744465)) (node (lf 163831125229612) (lf 139103053766813) (lf 3514795) (lf 163831125229612))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 139103053717709) (lf 3457381)) (node (lf 13892706439) (lf 1499191) (lf 1974441) (lf 123155772080156)) (node (lf 118207768879251) (lf 47834057990151) (lf 1720444884832075870) (lf 118207768879251)) (node (lf 15100813469) (lf 14430134419) (lf 3326251) (lf 15100813469))) (node (node (lf 11074084997) (lf 7449468967) (lf 15101321435) (lf 3506545)) (node (lf 15944596496403) (lf 12819341499) (lf 69826572574799) (lf 116560447045686)) (node (lf 18143619768341) (lf 1679437) (lf 3219847) (lf 18143619768341)) (node (lf 55528894275589) (lf 990909030104334484) (lf 3408193) (lf 55528894275589))) (node (node (lf 11208302727) (lf 7583703085) (lf 1585320401457348640) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 8523341883) (lf 1007699) (lf 126458065109076)) (node (lf 12550643867) (lf 6375989319) (lf 3227913) (lf 12550643867)) (node (lf 30239321546759) (lf 16846135515) (lf 3244363) (lf 30239321546759))) (node (node (lf 92918464454791) (lf 12550840499) (lf 1603340847750348836) (lf 98966247473176)) (node (lf 117110136348821) (lf 21475344416) (lf 8523833435) (lf 139653278580836)) (node (lf 855771900466610318) (lf 123709085573265) (lf 3178789) (lf 855771900466610318)) (node (lf 26940786663433) (lf 68725718556701) (lf 3539287) (lf 26940786663433)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 1826911) (lf 3408231)) (node (lf 7674638247921714299016) (lf 1396149973036711958) (lf 62129722662989) (lf 138548935098396)) (node (lf 100615582834823) (lf 1468229558850871302) (lf 17114587327) (lf 100615582834823)) (node (lf 88521223381137) (lf 51132995510293) (lf 3473717) (lf 88521223381137))) (node (node (lf 11074183301) (lf 11745419407) (lf 140202699612375) (lf 3252619)) (node (lf 46731190509587) (lf 9224227824150620029082) (lf 69826438291503) (lf 139650191573046)) (node (lf 1261025489527685140) (lf 5436448781) (lf 3293443) (lf 1261025489527685140)) (node (lf 99517413531813) (lf 1540282755446358086) (lf 3522881) (lf 99517413531813))) (node (node (lf 11208417415) (lf 97318524493969) (lf 15101321437) (lf 3506559)) (node (lf 117108257235091) (lf 69823216705591) (lf 679987) (lf 123159664394326)) (node (lf 10478164982626875818004) (lf 14027448463) (lf 3211543) (lf 10478164982626875818004)) (node (lf 56628540137479) (lf 53332555817045) (lf 3211601) (lf 56628540137479))) (node (node (lf 92919001325701) (lf 1482805) (lf 61029808136231) (lf 117657945423896)) (node (lf 1237015) (lf 1613893) (lf 16980598971) (lf 139654083887216)) (node (lf 999903581619536014) (lf 1080987069898670284) (lf 3227943) (lf 999903581619536014)) (node (lf 1333091880732508168) (lf 105181121531399715726983196) (lf 3211615) (lf 1333091880732508168)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 69825498701911) (lf 3309933)) (node (lf 1543675923) (lf 105015642742935) (lf 68726792429645) (lf 117659019165736)) (node (lf 14429642899) (lf 127008023044231) (lf 2089185) (lf 14429642899)) (node (lf 1351717) (lf 12544200348022960848916) (lf 3408183) (lf 1351717))) (node (node (lf 1105927) (lf 16040452239) (lf 14967038159) (lf 3375485)) (node (lf 46731190542357) (lf 103915996946589) (lf 1974385) (lf 1867876)) (node (lf 720660063086346376) (lf 15906513101) (lf 3416479) (lf 720660063086346376)) (node (lf 125905424130181) (lf 122060220809414) (lf 3293509) (lf 125905424130181))) (node (node (lf 1122313) (lf 1080961229026328744) (lf 1013431976714698912) (lf 100065222246416)) (node (lf 86321931657349) (lf 140200551866551) (lf 1859795) (lf 139652339056726)) (node (lf 8117288054694580748428) (lf 16040714383) (lf 3375385) (lf 8117288054694580748428)) (node (lf 100616656707719) (lf 68725718605853) (lf 3473749) (lf 100616656707719))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 1612349146650951718) (lf 131951596797976)) (node (lf 47830433718279) (lf 1459221259950268420) (lf 1711436586065690716) (lf 47830433718279)) (node (lf 53328528777241) (lf 6107603027) (lf 3408169) (lf 53328528777241)) (node (lf 792726454291169416) (lf 123709890977949) (lf 3440993) (lf 792726454291169416)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 12913153249393756520526) (lf 3375473)) (node (lf 12013723795) (lf 104465886920854) (lf 1957999) (lf 1474612)) (node (lf 14429905047) (lf 181425459019852) (lf 139654890127584) (lf 14429905047)) (node (lf 55528894308389) (lf 121510330671253) (lf 3522871) (lf 55528894308389))) (node (node (lf 2617434119) (lf 7583703087) (lf 53332690051153) (lf 3473789)) (node (lf 29139004465157) (lf 1135011022429913260) (lf 1657386792662171696) (lf 2080894)) (node (lf 87971199107208) (lf 1695823) (lf 3547567) (lf 87971199107208)) (node (lf 1026915284316102788) (lf 999917328870719638) (lf 3293511) (lf 1026915284316102788))) (node (node (lf 22541666230281) (lf 3557187603) (lf 59930162274341) (lf 125353990062096)) (node (lf 117108257235077) (lf 17114325175) (lf 2056315) (lf 138553498501216)) (node (lf 14966595735) (lf 62128917192781) (lf 3522841) (lf 14966595735)) (node (lf 819750800968704134) (lf 68725987057741) (lf 3408215) (lf 819750800968704134))) (node (node (lf 9731956871) (lf 103366241173652) (lf 1974503) (lf 98966515908636)) (node (lf 10256632912558071889926) (lf 125908377182341) (lf 208915598770268) (lf 10256632912558071889926)) (node (lf 6509830169) (lf 14430150867) (lf 3162411) (lf 6509830169)) (node (lf 1433773) (lf 123709890928845) (lf 3539297) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 3288703013) (lf 121510330736797) (lf 3506533)) (node (lf 927837190414786694) (lf 34638307680295) (lf 131956832239784) (lf 125354795368476)) (node (lf 10268893319) (lf 56630151012359) (lf 1720444884832075838) (lf 10268893319)) (node (lf 10805780625) (lf 981902380739747986) (lf 3375413) (lf 10805780625))) (node (node (lf 13221568645) (lf 11879702695) (lf 123710025162959) (lf 3539313)) (node (lf 29138736029715) (lf 12685107355) (lf 69826572574767) (lf 123157516910646)) (node (lf 13745439023113) (lf 5436448837) (lf 3227907) (lf 13745439023113)) (node (lf 10773132750418941878276) (lf 120960574849172) (lf 3440961) (lf 10773132750418941878276))) (node (node (lf 13355786375) (lf 3288670225) (lf 12986944728738600452128) (lf 3408255)) (node (lf 83418980732527781374738436) (lf 4228309039) (lf 1007667) (lf 131955623329876)) (node (lf 14698127515) (lf 7449731143) (lf 3293449) (lf 14698127515)) (node (lf 56628540153895) (lf 16846151899) (lf 3260747) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 12148170899) (lf 15369543845) (lf 100065759117336)) (node (lf 117110136283269) (lf 175926021586976) (lf 8523833403) (lf 131956831289446)) (node (lf 999887088542466190) (lf 132505178595473) (lf 3227941) (lf 999887088542466190)) (node (lf 10920688686960707141640) (lf 68725718491165) (lf 3178845) (lf 10920688686960707141640)))) (node (node (node (lf 872488965) (lf 11879686309) (lf 53332690034775) (lf 3424615)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 62129722662957) (lf 139648446742556)) (node (lf 118207768879239) (lf 127008023109831) (lf 1148555359906676926) (lf 118207768879239)) (node (lf 123705863938201) (lf 1531274456545771588) (lf 3506485) (lf 123705863938201))) (node (node (lf 13221666949) (lf 16040452263) (lf 14967070935) (lf 3449251)) (node (lf 46732801122323) (lf 103916399665309) (lf 13503521126143398363182) (lf 1736788)) (node (lf 1261021641035644936) (lf 6241755205) (lf 3318163) (lf 1261021641035644936)) (node (lf 95119098552453) (lf 1540282755446358038) (lf 3547567) (lf 95119098552453))) (node (node (lf 13355901063) (lf 132503030849681) (lf 15101321377) (lf 3539327)) (node (lf 99516339626131) (lf 69823216672815) (lf 1666398938913718322) (lf 125358687682646)) (node (lf 10478164982626875768844) (lf 14966972615) (lf 3277079) (lf 10478164982626875768844)) (node (lf 10846928735012546469894) (lf 68725987057755) (lf 3375445) (lf 10846928735012546469894))) (node (node (lf 92919001391241) (lf 29140480991253) (lf 1612349146651181126) (lf 123155503644696)) (node (lf 30238247673875) (lf 55531042086981) (lf 17114816699) (lf 30238247673875)) (node (lf 999903581216882830) (lf 1080978823360118928) (lf 3309863) (lf 999903581216882830)) (node (lf 1333091880732491784) (lf 105181121517887267174711324) (lf 3318163) (lf 1333091880732491784)))) (node (node (node (lf 2483134469) (lf 15906218149) (lf 69825498701903) (lf 3211631)) (node (lf 5570224147) (lf 104465887019174) (lf 68726792429613) (lf 125355600674856)) (node (lf 118209782145171) (lf 117661570228358) (lf 2072817) (lf 118209782145171)) (node (lf 29140078370853) (lf 1531274456545656852) (lf 3424567) (lf 29140078370853))) (node (node (lf 1543577607) (lf 3288719401) (lf 17114587351) (lf 3391869)) (node (lf 29138736029701) (lf 139100905971885) (lf 62129856946225) (lf 1884262)) (node (lf 720660063086346376) (lf 14027432077) (lf 3449251) (lf 720660063086346376)) (node (lf 99517413499013) (lf 122060220809366) (lf 3342661) (lf 99517413499013))) (node (node (lf 22541129293831) (lf 1466419) (lf 6913040483) (lf 1179664)) (node (lf 99516339658901) (lf 17114325179) (lf 1859763) (lf 125359358771296)) (node (lf 8117414157133615939732) (lf 8781650092566125265038) (lf 3408153) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 53332555767885) (lf 3490133) (lf 127005875314855))) (node (node (lf 95117487743109) (lf 1387137825643986964) (lf 15503777959) (lf 138548666662936)) (node (lf 47832447000599) (lf 125908377247941) (lf 208915598884972) (lf 47832447000599)) (node (lf 6509830173) (lf 5704933395) (lf 3424553) (lf 6509830173)) (node (lf 385069) (lf 139103053766869) (lf 3473761) (lf 385069)))) (node (node (node (lf 78582687194285503361908741) (lf 4228259887) (lf 12913288357932669026382) (lf 3408241)) (node (lf 14161207443) (lf 855784546461073558) (lf 69826572574823) (lf 123157382692916)) (node (lf 118209782145159) (lf 1695949) (lf 3162371) (lf 118209782145159)) (node (lf 55528088969221) (lf 120960574963908) (lf 3211583) (lf 55528088969221))) (node (node (lf 4764917767) (lf 3288703017) (lf 53332690051105) (lf 3506557)) (node (lf 46731190509573) (lf 1135011022429847708) (lf 1657386792661942320) (lf 117661971955796)) (node (lf 87971199090824) (lf 5436465223) (lf 3383707) (lf 87971199090824)) (node (lf 1368103) (lf 6376104027) (lf 3342663) (lf 1368103))) (node (node (lf 9739988966106397196292) (lf 3959873587) (lf 1603340847750594628) (lf 131951059927056)) (node (lf 117110136316053) (lf 17114325167) (lf 8523849851) (lf 139653010145376)) (node (lf 14966841505) (lf 53331750395921) (lf 3277083) (lf 14966841505)) (node (lf 1035923583082487942) (lf 53332555702301) (lf 3424599) (lf 1035923583082487942))) (node (node (lf 11745239183) (lf 99517749035156) (lf 1892521) (lf 100066027552796)) (node (lf 10256777044238822162438) (lf 125358017388676) (lf 16980353213) (lf 10256777044238822162438)) (node (lf 6509830161) (lf 14698586323) (lf 3195179) (lf 6509830161)) (node (lf 1532077) (lf 139103322218709) (lf 3375461) (lf 1532077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bbe18184130759 0x1bc603180690015 0x3840db82b50505 0x1bce1318298836f) (w 0xeba37ac4df0a11 0x131428446f786e6 0x1bee31c86008df3 0x176c1d946fd8c3e)) (q (w 0x1bfe09885550a7e 0x964380c0bb04e5 0x1c1632285da8e07 0x1554383c6450b25) (w 0x964096828d0e13 0x18e431b470b8176 0x13d4387c5f30e1b 0x21a389c4450e23))) (q (q (w 0x3dc0964087846a 0x1c5e24f85068e2b 0xebc38cc7050aa9 0x1424263828c8e37) (w 0x14ec324859b0e3b 0x1c7e2ef85e30a6e 0x2a390c4cd075d 0x13441d0472381a2)) (q (w 0x1c9e1b983908e4b 0x2a394c10b076d 0x1cb6065872b81b6 0x18d4397c6450c85) (w 0x404083800a8e63 0x1cd6386861e8e67 0x9ca39bc4bb09ea 0x1cee26687398166)))) (q (q (q (w 0x158239ec1890279 0xe822b0c5f30c72 0x19142e7473f81be 0x18e42d247418bb6) (w 0x1d1631985c28e87 0x190c3a3c6450be1 0x133a3a5c4490e93 0x80a314c53f0c52)) (q (w 0x18bc2c5474d85be 0x184431185e08e9f 0x1d4e16e829c8ea3 0x17423aac2dd0531) (w 0x1d662f987578c72 0x176a3adc7550cf1 0x1d761d687478e8e 0x16ac3afc5fb0bf1))) (q (q (w 0x16223b1c4490ec3 0x1d6c33347658e86 0x1d9e31785d28eb7 0x14123b4c429076d) (w 0x6b4101476b898a 0x1dbe16485088edb 0x18d23b8c6450b45 0x153407e47738c8a)) (q (w 0x1dd638385a28a9b 0x5923bbc2e90516 0x144435e41658302 0x1dee06f869c8ef3) (w 0x15423bec6450c39 0x17c4224452f8a5e 0x160c2f785c88aa3 0x9f23bfc1fb063a))))) (q (q (q (q (w 0x1e0e069878184ce 0x16123c2c0d30015 0xe822c2c1fb0a66 0x1be41d6478786fa) (w 0x1e2e26584628f13 0xe82394c4370e51 0x101c191478d8812 0x14cc2a9478f87f2)) (q (w 0x1e4610782028aa7 0x163a3c9c6390b11 0x9d43cac5d70bf6 0x188c2ea47978726) (w 0x118c1c987998c0a 0x1e763ac844a8f37 0xa723cfc2b904f9 0xb5410147a183a6))) (q (q (w 0x1dc63b8864285ab 0xe5a3d1c76505d5 0x17ec2eb479d8f3a 0x1e9e21483ba8f4b) (w 0x14223d4c6450c15 0x136414d47ab89ca 0x1ebe26683928f5b 0x190a2c1c58303f5)) (q (w 0x1df628386438efa 0x1c5a3d8c3390645 0x1be41d747b38ee2 0x43c082800a8f6b) (w 0x1e7e131879e8f6f 0x40e08681030015 0x1dd417247b98d5a 0x1d3e3a7863a8f77)))) (q (q (q (w 0x18ea3dec4370d79 0x1d3c27c47bf8c5e 0x1e123e0c2790e9f 0x1f0e34e878581ce) (w 0x67412487a304f1 0x374066800a8f47 0x1f1e3b282728f8b 0x1f2626f87310edd)) (q (w 0xa2c3e5c7070c69 0x1f3626f82c909f2 0x2a3e7c2c90515 0x1f4e06a87d18192) (w 0x1eee16487bb0515 0xb943eac7430c6d 0x162431c85748faf 0x92413881e90fb3))) (q (q (w 0x35409f47db833a 0x15dc31785a68fbb 0x1f863e382ea8fbf 0x2a3a7c74f04e1) (w 0xedc01787e38132 0xf141e3839f0742 0x1d1430b43c586fa 0xb2c30bc4af063a)) (q (w 0x177e31785de8fcb 0x165a3f3c3ad0c92 0xa2c2cbc6490c5e 0x18b429347e98a12) (w 0x1fb600185810fd7 0x15da3f7c2b70405 0xac43f745778c5e 0x17123f7c27d0563)))))) (q (q (q (q (q (w 0x1fae18e80030fd6 0xc29185250a99 0xf7438884428a4b 0x1c3c27c454d8922) (w 0x1db63b6827e8e23 0x9c23f8c1130015 0x18b42e247f384b2 0x1fde26184608feb)) (q (w 0xeb23fcc26304fd 0xb243bb47fb882a 0x51c1fd83c88eef 0x1ff616482e88793) (w 0xa2a3ffc4cb0515 0x1ec045480184b2 0xacc15d820280f7 0xaee0ce84628567))) (q (q (w 0x5b40b382ab05c1 0x14c6299853085c3 0x18041c784c908bd 0x80a299c5350ba2) (w 0x9fc13e82d30426 0x2a300c2630de6 0x110a401c0e1019e 0x1c1431a48058ebe)) (q (w 0x178e2fd85e2900f 0x33c3c048098b36 0x202e0ce81e88f03 0x13e2406c2690405) (w 0xeb42ed853f0c6a 0x14fe1ec84df06e6 0x112a407c2c91001 0x1d84172470f8e1e)))) (q (q (q (w 0x1d742224811888a 0x204e3eb84f88ebb 0x9cc40ac76505c9 0x1c463888444902f) (w 0xba240cc7470889 0x13bc101481b8492 0x207e3ea84f6903b 0x2024147482185d6)) (q (w 0x208e24984f69013 0x157225bc4b709ed 0x10bc1db455d8a7a 0x209e0768130904b) (w 0x19f2414c3610891 0x1d9c31d467d816a 0x13e426283909057 0x14ec31d85d7105b))) (q (q (w 0x14ee2c5858f0a6e 0x149e29485270005 0x14a629b85d30721 0x13e4139863b099a) (w 0x1d043fd458b8a76 0x14fa417c3730722 0x122c35c453f882a 0xb2440d48318d6a)) (q (w 0x1a4c35186b902fa 0x20ce02e81309037 0x13d241ac0bb0b15 0x203414c48378662) (w 0x98c13d483983b2 0x15ee29e857a9077 0x2a2cec53d0b39 0x514101483d84ce))))) (q (q (q (q (w 0x210629e8590907f 0x7ea421c2f10d69 0x6e441d47ed8fda 0x211e28986bc908b) (w 0x14ee263853b04e5 0xf6441ac8350176 0xf6441a86689093 0x16062c081fa9097)) (q (w 0x213614582c10a1d 0x13d4427c82b0721 0x14dc31d84fc90a3 0x130c22f45378ba6) (w 0x17162e2831c8ba7 0xabe15a82af0405 0x1db2429c7d509f9 0x13e23b6c4d30552))) (q (q (w 0x174431b838f098a 0x188c31048558a6a 0x130442bc5f70c43 0x18e42ab48598896) (w 0x924405485b8b12 0x217e05a868090bb 0x16b4260853d0c4d 0x2186016827c8a7b)) (q (w 0x9d2431c21304f9 0x145c35c48658176 0x19f605d867c90cf 0x147c290854100c1) (w 0xd8432b48698006 0x21b6217832290d7 0xab2437c5a705d1 0x1e8c35a4145828a)))) (q (q (q (w 0x21c62638508855b 0x1c2409848738f9e 0x1d5c2ab48758522 0x148428f800290ef) (w 0x14d42e883908a3f 0x21e604f84da8a43 0x11122bcc6230af1 0x5d4222487b87b6)) (q (w 0x21fe40483b090fb 0x13e2440c2dd0a1d 0x21dc0964883898e 0x3cc09848778722) (w 0x221e0a38322910b 0x169c2acc62f0ab1 0x1fea445c12d1113 0x1fea40cc4151032))) (q (q (w 0x1d0c2e8488d86e6 0x1d0e12482ea8ba3 0x1ac2447c259051d 0xfdc1914891882a) (w 0xe8c1d083391127 0x224e2028892912b 0x112244bc37d076d 0xdf444a44b98972)) (q (w 0x98c3f74317862e 0x9c00547ef83ba 0x22661c0800a912b 0x2a44dc5f10889) (w 0x2224098489d8062 0xb24409489f85d6 0x2dc09948a189be 0x229603c808e9147))))))) (q (q (q (q (q (q (w 0x162431b888304e5 0x1d1c22445358a6a 0xbf41d345898766 0xe0413584da8c6f) (w 0x3440a180a0914f 0x22ae3b0844a9153 0x22b62fd860708c9 0x244044833706d9)) (q (w 0x19163228572866f 0x61c09e45938b26 0x205640a8270915f 0x1c42458c48b09e9) (w 0x17b2459c3e102ee 0x10843a2c31d0e8a 0xa9e15382bc8843 0xb9a15ec06d0015))) (q (q (w 0x16ac17548b58496 0x112c2fc85fb116f 0x22e612382ea8bf3 0xafa45dc63f1161) (w 0x99c15e42138426 0x22f60848298857b 0x105445fc4df0edd 0xba43ba82909183)) (q (w 0x230e17683a68eeb 0x1af2462c34b08a9 0x222c17548c785ba 0x23261be83a29117) (w 0x162a465c17305d5 0x132c23048cd87ca 0x16443018275119f 0x190431d85af0c5e)))) (q (q (q (w 0x1df63be84bc8b23 0x1412468c4c908dd 0xf941c848d3893e 0x190e32184be91ab) (w 0x180a46bc62f0c91 0x236627b87bf8f7e 0x20ea46dc4270769 0xed2430c26310c2)) (q (w 0x2a46ec3830846 0x19142ed48df822e 0x1bdc3a083908bb7 0x238602e86568e83) (w 0x11c427b87730c15 0x13e23b9c4570916 0x213e26f83e5109e 0x9ea471c7510761))) (q (q (w 0x23960ff8265037a 0x239e02780510535 0x23a625584ad0efd 0x4f2475c4c908e5) (w 0x127c3b948ed808a 0x9413f48ef89be 0x12f2478c0db027e 0x130c23748f38dfa)) (q (w 0xe5441584fa91eb 0x23de17784951057 0x117a301c62f0c05 0x235c30747998f32) (w 0x1846311861091af 0x13da305c6450c15 0x22b42eb46458916 0x11dc14d45d78916))))) (q (q (q (q (w 0x188c30248ad8772 0x4f401181388c0b 0x9f4152821291f3 0x35c141421384fe) (w 0x23f60ec829691f7 0xa0a475c8eb0761 0x1b1247fc023004a 0x1e42480c6c7093e)) (q (w 0x37c1d147918452 0x14c629880029207 0xb52482c1db0535 0x80415f42d585b6) (w 0x241e0dd827e8403 0xa6a484c22f052d 0x242e13186f30456 0xb9e17387710a15))) (q (q (w 0x242c101490d893e 0x115c23844ed89da 0x218e431827e921f 0xa72488c2491219) (w 0x197a489c1bf0582 0x4fa48ac249048e 0x16bc2d6491788a6 0xa74116816c8b5b)) (q (w 0xb54379491985b2 0x247610782549237 0x13e2300c90b0c01 0x124044491f89be) (w 0x140754921808a 0x13414b49238012 0x249e46b850a924b 0x183a2ebc5d70725)))) (q (q (q (w 0xffc1d0460f8c5e 0x24a606088d48c5f 0xe8a3a0c3730e81 0x42409c492b804e) (w 0xc743fa85b2925b 0x122c24887f585ea 0x24c60848754925f 0x8540de493384c6)) (q (w 0xd5404342158052 0x233606088cc810f 0xa47bc3e311ed 0x148c001452d8a5a) (w 0xe29580028a47 0x7ea00fc539003d 0x15fc0fd452b8afa 0x14e62e0831c83f7))) (q (q (w 0xc722bec5c30639 0x172418e457f8b8e 0xc762e5831c8b83 0x133e31c862b099d) (w 0x156a00fc623003d 0x16bc2b1455b8bf6 0x14ae318852a8ac7 0x148a29cc6310a71)) (q (w 0x18cc0fd45238c66 0x15f6319857c83f7 0x159a2a2c62d0a89 0x18b42b645678c5a) (w 0x16be31685b28adb 0xa2d9c62d0b75 0x18642bf40038c32 0x151e2f785468aff)))))) (q (q (q (q (q (w 0x16f22dac5ef0b69 0x17bc2f545bb8bde 0x14b62f7852c8b7b 0x15aa2e0c5ef0b81) (w 0x16842b8456b8b42 0x168641c829c8ae3 0x170e0ce878b04e1 0x171e12e825b0fd9)) (q (w 0x172613c82730336 0x9fc43180250379 0x1e4c37d85c28b97 0x17ae29a85a48b87) (w 0x210430188cf04e1 0x122c27b86410c76 0x167414645ef833a 0xa5a30cc64f0bf7))) (q (q (w 0xafc13e46238426 0xafe26984ef10c6 0x1dfa277c2d50531 0x118423182090662) (w 0x98c0d8827e8c57 0x18c644c873e8c5b 0x1182319c71f0ded 0x130c2c686398c0a)) (q (w 0x122c0ce85ef04e2 0xa6a2f7c5ef098e 0x1dba3c5c11f1242 0x8c4044483989ce) (w 0xb413d42318452 0x23964728265126b 0x67c49bc5b105e5 0xd64230845f0a72)))) (q (q (q (w 0x130c27083d907ba 0x188432284fd0982 0x16942d486fb0e1a 0x24e6124848b05d6) (w 0x1c3423084c309e9 0xdd43f5493b8df6 0x233c146493d86ee 0x12341ae8858927f)) (q (w 0x250e0be89389283 0x9ca4a2c0591279 0x1ebe3c987570f5e 0x1fb229dc53b0b15) (w 0x9f22c5c1c30392 0x149a472c26511ca 0x6642c1494781de 0xa2416681e91293))) (q (q (w 0x10443d5494b859e 0xd641ae831c8f57 0x105c246831c929b 0x1eac4a684490982) (w 0x3bc298852d1296 0x4cc096805b00b2 0x253e05881329297 0x153e001854f01fd)) (q (w 0x7ee0fd859f05a1 0x1fb20a2c2650289 0x7ac145819f04be 0x10bc1c183c885a3) (w 0x45405043c989d6 0x33c0a18267070a 0xe4402d89448143 0x167e1ed80b50266))))) (q (q (q (q (w 0x2e405480f30a61 0x4b24a2c1330262 0x14c24a8c0ef0152 0x25144a9c05b00b2) (w 0x105c18e495192a2 0x2534225844907ae 0x1d24222495592a2 0xf3420887ab12af)) (q (w 0x1234252831c92b3 0x17dc31084c1097e 0x17de4a88955129a 0x14c412f80ef0519) (w 0x6640e281c10b0a 0x25460f781ed033e 0x255607782610519 0x25464aa895312a1))) (q (q (w 0xf344a9c4110889 0x1cbc37c839092b7 0x11142f985f10eae 0x257e216832292bb) (w 0x25642d385590bed 0x258603e816c8bef 0x254a4a0c3d71281 0x83c0de495387a2)) (q (w 0x258e01882fe841f 0x11ca4b2c5ad05d5 0x3941d04967838e 0x25ae07383a092d3) (w 0x14b2436c43510d9 0x127c237496d814a 0xd64225496f88ae 0x167e4a083db0b3e)))) (q (q (q (w 0x25824a0c1c5051d 0x1e404449618236 0xd74225497180fa 0x251e079894692e7) (w 0x167438ec72f0e39 0x112a4bac5fd0be2 0x137c322497787b2 0x122c1ec893a92f3)) (q (w 0x25f621a83ba92f7 0x2a4bfc4e309f1 0x237a4c0c1150236 0x8842834983823e) (w 0x15f42e64985843e 0x6c232436386c6 0x125417785328b9b 0x16c05c81328a67))) (q (q (w 0xe5c177893c930f 0xd2423749898722 0x115c22f498b868a 0x17360cf85cc931b) (w 0x17a405480a507dd 0x263e2e2857f0a4e 0x264616284e70a11 0x14124c9c33308bd)) (q (w 0x265620b84490686 0x13da4cbc2c505c9 0x16444245d38ba6 0x2a404b8390910b) (w 0x82610484fc812f 0xa7a4ccc2c10a11 0x10341dd499b823a 0x139c283499d8602)))))))) (q (q (q (q (q (q (q (w 0xe8c19c840a933f 0xcae195877e9343 0x268e11b823f0b05 0x26962d1872f0a11) (w 0x269e4bf87d5132d 0x1f7e17487df03d9 0x7a4d4c1c1058e 0xcb40cf805b0b9a)) (q (w 0x22142258527064e 0x1574301875f12aa 0x18ec31e863f0b3a 0x1dfc24a84f50c82) (w 0x7e11b823f0b02 0x13d44a884950639 0x169c383870d0aee 0x7c17485a30b4a))) (q (q (w 0xb2426f84170822 0x16b4172401f934e 0xcb64d282e4833f 0xe3a2e6c9910efd) (w 0x169c172437586ea 0x1cbc28549518ab2 0x269629689a29323 0xba42d187070e39)) (q (w 0x269e3df845e8e3b 0x26ae24a832709ea 0x21824d6c3010775 0xf1400584f10552) (w 0xedc26d811f022e 0x98c1be85170a26 0x60c03c878a878b 0x24002825301d6)))) (q (q (q (w 0xa6c16981df0406 0x474379890b0c02 0x48c23e8459078a 0xf1613188e103c2) (w 0xf1c27882a911c9 0x144c23e845909b6 0x1a02154c37d0a2e 0x94c1ed808900f2)) (q (w 0x58c051820312ba 0x1af416082d302be 0x1d54379890b0c02 0x103415486af023a) (w 0x1540f08263078a 0xce417f416391c2 0x34c129c3a10746 0x60c0454007800e))) (q (q (w 0xc8404083670816 0xd9e3eb891e8553 0x13cc154847d0631 0x145c35d42a98876) (w 0xce401582a9078b 0x2c07383a10746 0xedc1da804f000e 0x255c37a42a986fa)) (q (w 0xf1e1ec82c9003e 0x211a1a0c3410889 0x1c244aa43c7878e 0x1abc1e383c489e3) (w 0x1ad447080550552 0x25544d242a98d46 0x16b42ce899705d2 0xf1e16486f50c9e))))) (q (q (q (q (w 0x103421b86bd078a 0x16c0b186a30552 0x2544099416380b2 0x1bcc30082c10146) (w 0x6f2154c6a3023a 0x1c42384c83b10c2 0x1ec41d1478b89be 0x58c15447b18742)) (q (w 0x78c4ca862a8553 0x131c265825f0382 0xa3414887ab05d2 0x155c37d86bd0592) (w 0x169c2aa872f0e0e 0x3b409885590bea 0x144c35a837d076e 0x18ae2ce86128beb))) (q (q (w 0xb923ebc3e11025 0x10442e04813903e 0x8dc4d4481f882e 0x105c20885c491cb) (w 0x118c0cc82d092a3 0x132c2ce857b0df6 0x14243f4864f0c8e 0x149c278813085a3)) (q (w 0x17d435744f1928e 0x1fa22fac2a902c6 0x25442c084e704be 0x3cc17882ef09e2) (w 0xf6400f44f190ea 0x131c3dd401f878a 0x8fc278801f05a2 0x3cc07788e50fbe)))) (q (q (q (w 0x193a00fc2c910ea 0x7c35e42d1833e 0x2e41e3401f8a26 0x11f435b43c792ba) (w 0x7e00f84f1838e 0x1ad243ac9910be1 0xaa40b185f5003e 0x17d616487bc803f)) (q (w 0x21ce383872f10e5 0x28c1e587870d5d 0x15542f88133088a 0x10342fa87bd10e6) (w 0x7c154816309e2 0x13c63b0844482c7 0x17c422283d90789 0x17d620682c910e6))) (q (q (w 0xb241e283d9078d 0x1ef42fa81c5081a 0x7e154801f02c6 0x1a040ca82b51075) (w 0x15dc3af859f03d2 0x169c2d587570ab2 0x6fc17482030b4a 0x242c14d82c105a6)) (q (w 0x98c124811d0de6 0x209c14d41638d5e 0x1f7c2d381bf0ab2 0x22741d142a985d2) (w 0x47c00580e70ff2 0xdf40038487115a 0x1ae4351816304c6 0x58e00f81e10d6a)))))) (q (q (q (q (q (w 0x11ca1e3c9430d75 0x259422b81c70c26 0xf1c18b830f0d6e 0xc04027800b01ce) (w 0x1ad412483b5076e 0x252a18bc37d000e 0x15642bb86210ebe 0x16a42d580a30e5e)) (q (w 0x206c3d885a30b4e 0x7843de842f086a 0x1ad435c8249050a 0x1ae4357831706fa) (w 0xf1e28883c6862f 0x1af22cfc5110d75 0x17dc40d43c7878e 0x92414281e10592))) (q (q (w 0x1ae418b83c70d72 0x7e00f81630d6a 0x112a0b1c3d90889 0xf84222431786be) (w 0x17d6269827e878f 0x23a00fc17d003d 0x1c1c146424f849e 0x214c17545f78b46)) (q (w 0x21ba40dc4930ec3 0x168c17448278ab2 0x1c76164871c90a7 0x1f7a3bac1c70ee9) (w 0x1d641c847df838e 0x9f2437c4450eb3 0x85c2804873926a 0x137c3d982e891cb)))) (q (q (q (w 0x24d61c2800a8f67 0x1d2622287490a09 0x23f24a1c4df0a09 0xabc13e494b85b2) (w 0x7c358495781ca 0xcee19d82fe803f 0xc2a4aec98b0891 0x16d430a430b8082)) (q (w 0xe3a4c5c49905ea 0x13144c8c6070f4a 0xc9c24a89ab08be 0xd061a0844a932f) (w 0x269616381cb0515 0x14b44a381cd051d 0x11ba4d4c5830b02 0x25741a1c343067e))) (q (q (w 0x244010808e92bb 0x23e12182ea8043 0xed2048c1d3052d 0x2e41cb49ab885a) (w 0x127423849af85e2 0x13e426e84c30a1e 0xff41f983229363 0x21ee0bb887a9367)) (q (w 0x191a4dac0d704f9 0x137c3be49b7899e 0x114005477d8916 0x26ee1ff83a69373) (w 0x20aa4dec621097d 0xe52415c4c30992 0x117c26286070f4a 0x1da21cac82b09f6))))) (q (q (q (q (w 0x11409d44fb8216 0x13141d747698536 0x122c4d384fc9057 0x11143a383ae934f) (w 0x26fe08883b68e8f 0x2a4e0c069027d 0x1a408149c380c6 0x4443d683b8938b)) (q (w 0x23e44dc813c938f 0x27261b084c09373 0x2166125836110b1 0x272e1db834f0631) (w 0x4f24e6c3850772 0x18c0c389cf820e 0x274e24f850a93a3 0x112a2a4c5670a91))) (q (q (w 0x4ea4eac4bf10ae 0x4f24ebc05501da 0xf2c3a349d9821e 0xc423381bc93b7) (w 0x277e3df84fc93bb 0x278609c8043027d 0x278e38884c50e8d 0x279628f85b105e9)) (q (w 0x6f2387c70f09f9 0x1dfa4f3c27f10c6 0x14241a384a709ce 0x1c1439783ad0a16) (w 0x354034813493d3 0x1fc113808893d7 0x8ce119890893db 0x44c484c1190015)))) (q (q (q (w 0x27c61be83b893df 0x249613189250de5 0x27ce1d9875108dd 0x21123a8c75108e5) (w 0x3844834845856a 0x27de08c829a93eb 0x1d1a4fcc45708c1 0x27ee1e7840f06f2)) (q (w 0xe42104c20905d5 0xec21e1c3bf0786 0x96413949fd81ee 0xe7c01783a093ff) (w 0x1f7603687dc805f 0xa0c13e82671139 0x280e059812c9403 0xe92502c17d0259))) (q (q (w 0xf6c1cb4a079402 0xb2438f4a09816a 0x12dc2834a0b882a 0x21ee20a887a896f) (w 0x1ca2506c79504e5 0x109c4624a0f86fa 0x28461a6816c918b 0x1402509c0c104e5)) (q (w 0x21043044a158812 0xedc1a783b8942f 0x28662028786869f 0x286e0c3806f0269) (w 0xce61d083390745 0xeda4d0c9a10741 0x17dc1724a1d8866 0x288612382e8943f))))))) (q (q (q (q (q (q (w 0xeda511c2c90a0d 0xeea512c3b5009e 0x2892513c11b0622 0x1bf425d4a2986fa) (w 0xb2414646fd88be 0x16743e74a2b84b2 0xb92517c613145b 0xe041d04a3182e6)) (q (w 0x28d60b9812c9467 0x1152506ca0d0725 0x28aa51bc403030a 0xe0c5124a3981ee) (w 0x28f612484be9477 0xb9251fc74b0a15 0x37c3c34a4182ee 0x2916085813a9487))) (q (q (w 0xeda412c3831049 0x9ac14d4a478706 0x1da608687689493 0xc62525c18f0271) (w 0x75c14d4a4d80a2 0x294606f827e949f 0x271a529c1890271 0x1fe24e3c045008e)) (q (w 0x1c841474a558366 0xabc16b814494af 0x24d20a2c203103a 0x20761dd83b7062a) (w 0x1fb249ac0d50015 0x269414782c3012a 0x10fc3f44a598516 0xb2426f87bb0f9a)))) (q (q (q (w 0x296e181888c8f9b 0x297619983bf0639 0xb3e16682cf0efd 0x297e13180e504fd) (w 0x298605780c30a61 0x522531c3d910a9 0x1c8414642ab8556 0x2996382870701ee)) (q (w 0x13dc00c853114b9 0x299e13884f904e6 0x29a6016802303e9 0x26aa2e3c5c704e5) (w 0xaac0b349ab8706 0x29ae08883ba8557 0x159c07d89410351 0x159e2c185810a5a))) (q (q (w 0x12ca536c20d09f9 0x9c211ac23506aa 0xd56386879314da 0x1c42536c33f0619) (w 0x8445344a6f87c2 0x238e471847294d3 0xeba538c2c11179 0x174099476b8ed6)) (q (w 0x29ce26c827e80bb 0x1412493c92708e1 0x1c9a53ac4df082a 0x19c09a472787b2) (w 0x18d43224a77821a 0x25ca53cc4df0c52 0x28c461497387ae 0x29ee19483ee9187))))) (q (q (q (q (w 0x265419f84c50ff5 0x15e42c6827094fb 0x2a061be862e94ff 0x2872541c8d711a5) (w 0x13a415f4a1d86fa 0x14ce1f18532857f 0x1f5a4e6c0091399 0x91440d47d782ee)) (q (w 0x265e1f189969037 0xc72003c381000d 0xaea542c3cd07ae 0x2c44b642bb88ae) (w 0x238647086688163 0x7aa4b6c1a504e9 0x9e20e4c1c900b2 0x295a3cac3910f2a))) (q (q (w 0x1bda52bc7070e0a 0x11c238cc12d0e32 0x119c17f47ff8ffe 0x3c41d744678062) (w 0x2a2618187ea950f 0x107e2be85ed083d 0x5b40b781810291 0xc741e9838e8293)) (q (w 0xa3a0b7c53113ca 0xe3a130c0f904c2 0x1c343ab83e3106e 0x147c2a580c48bdb) (w 0x15962b281aa818b 0x2a41bc0db1381 0x277c4fc49c18202 0x2a361b086b89517)))) (q (q (q (w 0x3123e6c2590f99 0x2a3e07b80f901f6 0x23a548c26304f9 0x17dc171408f82f2) (w 0x2a4e16482590bef 0x14602680510775 0x2a5602180470775 0x1dfa321c6430a15)) (q (w 0x118c2308331091e 0x139420c8504952f 0x59e0c581669533 0x1dfa54dc5bf0619) (w 0xb8a54ec4190836 0x2a863208a9f8b5a 0xc8a551c25b0e01 0x1112552c36906ca))) (q (q (w 0x742553c4490652 0x17a20e8c52d0ade 0x15fe53d856f8afe 0x17a61b182430efd) (w 0x150253dc0bb102d 0x14b42b445418a3e 0x4f20d4c1a90ad3 0x73a554c18d00de)) (q (w 0x21ba2b6c5810ada 0x1faa555c40f079a 0xbbc04a803f067e 0xeb437b84430036) (w 0x177c3af8391071e 0x191c324864d0eae 0x268a221c41506e6 0x2ab617282eb0586)))))) (q (q (q (q (q (w 0xeda1e3c177078d 0x9d2557c385022e 0x2cc3414ab1833a 0x179c1f54ab38176) (w 0xc641dd43eb8a72 0x640d445e7903a 0x3120d4c27104e6 0x103c2e240c5812a)) (q (w 0x8842574ab58826 0x13bc0e9880c8443 0x36c48344af853a 0x203616a850e89df) (w 0xc362e285b30619 0x16ce09e8099027d 0x1c5a55bc1c71001 0x15740974ab989be))) (q (q (w 0x26b64d684749577 0x189255ec4930efd 0x29fc0f74625900a 0x295a402c19d04b2) (w 0x14c454d4a5781ee 0xa3c26689fc94ff 0x2afe06a81349537 0x23b227dc37d09f5)) (q (w 0x44409e404d809a 0x5f407b871c91db 0x282c1d9471d882a 0xdf40174ac1882a) (w 0x1eb41db4ac387fe 0x1c143978788958b 0x2b1e084829c8f13 0x2b2623082f1034d)))) (q (q (q (w 0x2972565c76505c5 0x247c0e684ab14c2 0x141c3b7827309ee 0x1cbc3c9870d1002) (w 0xb8c2d185a50e0e 0x297626f82c904b2 0x17a2dfc5310b7d 0x3ec47545418a82)) (q (w 0x5f417448eb8612 0x2b3e0578524959b 0x243a568c4a30efd 0x142a305c80b0c16) (w 0xb2450587210c32 0x6a2569c41501ee 0x2adc139828d012a 0x208c32281cd04b2))) (q (q (w 0x21042ce84df101e 0x2ae4323870d0c9e 0x11b43f44ad58592 0x10545058ac10e42) (w 0x11b607b82c915a6 0xe3a3f4c3cf11d1 0x1c343224ac186e6 0xbaa56bc4df0c1a)) (q (w 0x103402844f189e2 0x123c246877e95b3 0x1c7c3908618891b 0x186616480f7117e) (w 0x207238fc7e711a5 0x1f9e0c4810b11f2 0x1f7a56dc19d04e1 0x2a8432247df8592))))) (q (q (q (q (w 0x2ae43b882e29543 0x12e025831895bb 0x26a256fc3bb02da 0x97c14549a9814e) (w 0x105c255850495c3 0x2b964d182ea95c7 0x6660cc823f03dd 0xe0413581131151)) (q (w 0x2b9e162899e9153 0xb8a2a7c0970a9d 0xefc27a4ae98492 0xf3c4a64aeb89c2) (w 0x14c2576c4450892 0x13da577c0f101ea 0x137c4694af189c6 0x2bd60be82e495e7))) (q (q (w 0x2a6a43ec3e110f9 0x2a6e07b803b0072 0x160a57bc11d112d 0x1c5a57cc2cb058a) (w 0xdcc2f64afb91ea 0x2bf6013813e8bdb 0x11d257fc0e30c6d 0x130c2384b01837e)) (q (w 0x2c1624f88d31607 0xc5a55fc06d157d 0x3ec293431787ba 0xb8c0f18800960f) (w 0x23ae0e688ea83c7 0x149a510c17f1441 0x17044a44b098186 0x16fe2df8a6c9293)))) (q (q (q (w 0x2bbc29883090761 0xdd61df837494db 0x264e1778993071d 0x2a12585c17900c1) (w 0x1040f54b0d95de 0x140426e8504961f 0x2c4e11f85809623 0xc7258ac32f13c9)) (q (w 0x106420d84df0bda 0x2c660d18278962f 0x1e7a585c03b1615 0x407e4b1b81ae) (w 0xcbc54287f50aa6 0x244c4e94553879a 0x266414c4913960a 0xd1c25d499989ba))) (q (q (w 0x65c13c4b1d867e 0x2b3e0618ace963f 0x14241a384e50639 0x1f40294b218a16) (w 0xd1e1a38a7e80a7 0x2c8e1f183d30b89 0x2c561c88b150725 0x2c3a144c28905c5)) (q (w 0xdc0f5403b8076 0xee01d83b1007a 0x97412d858b08e1 0x71c23a41eb8996) (w 0x2c3e086800a88eb 0xc8a592c01b0fe9 0x97c3144b27867a 0x6ae10681aa9653))))))))) (q (q (q (q (q (q (q (q (w 0x2ca2106c9c10271 0x46414e4b2989c6 0x2cb616385829657 0x2c961c88b25071d) (w 0x107a597c2331019 0xb742574b31859e 0xaac0b644af8212 0x199a599c107010a)) (q (w 0x1d40194b358176 0x2ce62638270966f 0x2cee09a806f0cad 0x1fd259ccb3909f1) (w 0x13a45974b3d864e 0x198c060866489d3 0x62434246658cfa 0x61c329467d8302))) (q (q (w 0x13a415846538302 0x13a61318a9110c6 0x107a232c48b08c9 0x2a461df83d907c6) (w 0x20fa597c07f0111 0xacc0ac815700f2 0x12cc190814882af 0x20ea41fc2350293)) (q (w 0xb4c10141b38366 0x6b441d4b3f85b2 0x20a60bf88289683 0x2c525a1c8030cc5) (w 0x68c1384b45803a 0x2d2617887ea968f 0x28c05a879f0d1d 0x293e1318a4e9697)))) (q (q (q (w 0x2a9c577833f0639 0x49405c844912b6 0x754595433f882a 0x19c08381349657) (w 0x2a405c8530969b 0x2d462538506969f 0x1bec3ab84571325 0x141c11082e296a7)) (q (w 0x2d5605d86688443 0x12f24c2c98505c5 0x2c7453f4b57894e 0x73e11181ce96b3) (w 0x188a111c10914a5 0x424300462384c6 0x2d6e111869f14a7 0x218c1578b3f0121))) (q (q (w 0x1bca048c26304fa 0xabc14181ad167e 0x1a7431689ef1232 0x18b6051840d030a) (w 0x1fe430081b113dd 0x10545ad862d0cca 0x2d4342462d8146 0x18b434f866f0122)) (q (w 0x18b620a80a316b6 0x74c14b82db0d79 0x1a7e131827d055e 0x143c1c383210965) (w 0x215c25f491989b6 0x2d7634f869c96b7 0x1ee434780b50cf1 0x1ee605182850c02))))) (q (q (q (q (w 0x75c22c88791231 0x203431185130466 0xafc274891b05aa 0x1fe443181b10f72) (w 0xea41c4826314aa 0x522119c40d0146 0x134c135850f010e 0x7fc50d851303ae)) (q (w 0x42456382990f42 0x199416e84af1656 0x18b45ae82330d42 0x242043c0a3081a) (w 0x24943f841498146 0x1fe40d884f30426 0x1aea0ffc60104c6 0x5240ff82338a32))) (q (q (w 0xf6434241ff8146 0x1b72257c91f07ca 0x19ba274c68d10f6 0xa5a311c685016a) (w 0x13a415881d305b2 0x17c40a481ff095e 0x1bdc2ee87050e1a 0x98c13e860101da)) (q (w 0x21e34e80870146 0x1d7c37b833f0759 0x2a0a4c3730bc6 0x27e22c84db013e) (w 0xb54492829703ae 0x6c43dc82bf1236 0x295434f87f910c6 0x21c34e80a304c6)))) (q (q (q (w 0x2cfc1578b40810f 0xf6c3ac41ff85b2 0xe4a19fc37310f6 0x12be3ab86fb1592) (w 0x10343d4863f1361 0x23543a085cf0f4a 0x38448444e987ca 0x1bca048c091019e)) (q (w 0x2cfa048c09103fe 0x27a0ffc26310c6 0x27e0e981d70eda 0x6c40ff8925052e) (w 0x98c52a87f904fa 0x264086872a83ff 0xa545348b3e8c5b 0xdcc42786808ccb))) (q (q (w 0x74c15886858d76 0x3ac4308665052e 0xe240ff80990c5a 0x7fe0488263010e) (w 0x116404d84ed09b5 0x20ec0d980eb035a 0x1cb434282b110c2 0x242c14d81d50c02)) (q (w 0x21c1c481ff149e 0x1af204dc09104c6 0x218c14b81b385aa 0x9f452a809f04c6) (w 0x27e3fc81b104c6 0x218c04f81b31249 0x264395409f84c6 0x6cc33280ea8367)))))) (q (q (q (q (q (w 0x218400541b38132 0x98c14b81b303ff 0x13a434041b38132 0x1af435d83730d6e) (w 0x74c0df80ed0562 0x27c0d9829503ae 0xe24048809b010e 0x26c04f809903fe)) (q (w 0x1408680ea810f 0xe2404f80870132 0x84a043c09b0122 0x1bca048c27d0562) (w 0x1a7404d8087118e 0x26e0c08a76810f 0x27f204fc7350c89 0x264c59041b38ea2))) (q (q (w 0x130c29887570df6 0x206428480bf0be6 0x21ec4ac84150886 0xf6c1b982c9067e) (w 0x282c37b41d782ee 0x1944b841ff882a 0x13b624f88f489d3 0x5b2316c2b911f5)) (q (w 0x278441e46658452 0x63c06b87dd04fe 0x19c083873c8d0b 0x4fc4f082bc8d3f) (w 0x2144051818904fe 0x1a0441884df07ca 0x145422d83730d7a 0x1a7c00542bd890a)))) (q (q (q (w 0x1aea34fc0cb01b6 0x270215ec685057a 0x2d34106468593c2 0xaf40d8869f0312) (w 0xaf604386a2841b 0xf6420a87c909f1 0xaf410684df0d66 0x127416f850e8d3f)) (q (w 0x91437b84bd081a 0x118400c877f151e 0x1bbc27083911326 0x2ca43b386030c42) (w 0x18ec31e87050c52 0x1adc27e84570c6a 0x11fc1ec86b91062 0x86c35e86b3090a))) (q (q (w 0x9fc157825709a6 0x52c22d83730506 0x11fc35b46a181ae 0x18ec30189f90dbb) (w 0x1cd61ec872b9162 0x1cf626189df08c1 0xf6435c88310e6a 0x1a840ca86b3090a)) (q (w 0xaf4106845b0d3e 0x18a422b86dc8d3f 0x14c2350c4fd0c6a 0x1b74377831d11d6) (w 0x2b417786a109c2 0x1d9c46a838f017e 0x18d431d87050f52 0xdcc13f825709fa))))) (q (q (q (q (w 0x116c242883107b6 0x28c29b88d4815b 0xf6c39546a18d02 0x1a8405681950e7a) (w 0x12141ed86b91062 0xdcc34f86810d66 0x2b615e820d08b6 0xabc10182651369)) (q (w 0x2b605686ba841b 0x2b605684830d69 0x99631a872f1571 0xb244ac844313a5) (w 0x1ae435b83db02ee 0x1a8c35984150d02 0x121423f8779057b 0x189a221c5190c5a))) (q (q (w 0x110c35a469f8b5a 0x13943778a968887 0x133c37d85df09ce 0x86c12b86470c92) (w 0xae410689b50a16 0xaf420a849f0592 0x115c0d6819506e6 0xaf64c88462841b)) (q (w 0x110c351820d0ef1 0x121435c85190d66 0x11fc04380ad0d6e 0x1902056c4830d6a) (w 0x191416480f70bf6 0x1ba4373867309be 0x1ae453c86ba841b 0x9fc12b820d08ae)))) (q (q (q (w 0x2c5c2b584ae841b 0x1df430c8647048a 0x137c24f82c90a0e 0x19a435d86b91062) (w 0x83405186b708ae 0x7841b9851b0d46 0x83635a80ad010e 0x832221c1790cad)) (q (w 0x145435e420d88fe 0x1dfa106c20d08c7 0x86c31a89971652 0x1a0415784fd0e1e) (w 0x104c05180b50506 0x1d1c40d887713f6 0x20c422b83d902fa 0x1adc35c86b301ee))) (q (q (w 0xdcc35186690d76 0x834242847f0d6a 0xc72106c0ad010e 0xa1c28344af969e) (w 0x1ea4397862908e2 0x115c24f89f90bfe 0x15ae0208a7e850f 0x1674382829113fa)) (q (w 0x17ee07b86090bfe 0x132c49d85950519 0x17ec2328461071a 0x3dc1b980a90172) (w 0x4bc58589fc88cb 0x3dc2ad85e3025a 0x166c303893e825f 0x15142eb82f1025e))))))) (q (q (q (q (q (q (w 0x106c23288511646 0x137c14382c90c32 0x4be07b81e106e6 0xc7459182ef0579) (w 0x2a405c8b4f0a4e 0xa1c5488390850f 0x1bdc475830315d6 0x1ea43d2863d13fa)) (q (w 0x17fc30386050e0a 0x11fc35b845713f2 0x1ae407b8831025e 0xdcc35186690d76) (w 0x8340ca80ad010e 0xaf655d85e4825f 0x4be28d812f0d69 0x115c37788eb050d))) (q (q (w 0x1774306887713f6 0x11fc4bd817d0d6e 0x3dc1ec84850d72 0x1a8c33486bb0d66) (w 0x8340ca808706e6 0x4be35a80ad025e 0x2a5c24782070979 0x2a640e582cd059e)) (q (w 0x1884326847113a6 0xc0c37d8b530c22 0x27cc2ee85e10bc6 0x105424f84570dee) (w 0x11fc35e86b90d6e 0x14643598511090a 0xdcc351866901ee 0x1ad409780ad010e)))) (q (q (q (w 0x26dc4cf40878906 0x141a056c4e704be 0x13a2097c28d098e 0x2a6c098420d84a2) (w 0xb3e2ee8a6c850f 0xd64232c3030b11 0xf6443b44e78826 0x15162488abc89d3)) (q (w 0xfd61fa84030645 0xe3a043c0870d39 0x130c45d44038f32 0x122c1c784030f4a) (w 0x130c31f84f48b37 0xbbc1c784030f4a 0x12c42874403892a 0x1b6c28a86ec8963))) (q (q (w 0x175e165898489eb 0x9e458c81a50b8e 0x169432385d91082 0x14da2fdc3930f5e) (w 0x2d6229bc92907ca 0x115c02080af0186 0x188414782730762 0x167442087050c52)) (q (w 0x191432086350c7a 0x181e12c848b06e6 0xec437b8b1d1661 0x187c314c28d168e) (w 0x1bec2ce88410e0a 0x117c1f186090bfe 0x9642458373134e 0x117e30384e10986))))) (q (q (q (q (w 0x210438286210c51 0x190431a863d0b3a 0x107a2ffc25906e6 0x18841d886f7163a) (w 0x161c2c6841f8e0a 0x17fc27e838d04e6 0x181c270845f05de 0x117e12c848b06e6)) (q (w 0xdcc31a841f0c79 0xc7425484bc883f 0x68c2e38aef047a 0x16444208621034a) (w 0x12a607a86410c7a 0x273a2ffc6851495 0x17fc064800b00ce 0x233433e868b0fba))) (q (q (w 0x88c35145ff8876 0x19f409c80ed0c0e 0x122c29b843b010e 0x2d5a29bc08706e6) (w 0xc141d64607847a 0x181c2e38a9d0efe 0x1af4182c27304b6 0x164458c83d3034a)) (q (w 0x14dc051853b11ee 0x18f442087050c42 0x122c32286410c6a 0x14de04383730bfe) (w 0x14dc2c8c4df0d79 0x171e28d86b88a6f 0x107a2ffcb55010d 0xbc418286790952)))) (q (q (q (w 0x23dc1c98b1907a6 0x1d9c31085ff10a2 0x18ec31e88410e0a 0xdcc32286410c6a) (w 0x171c2c880870916 0x146c28a843b0a6e 0x143a182c6b50d76 0x9ca11ac16d046a)) (q (w 0x120c182441f8e42 0xa3c1a2856a860b 0xd161b983b10dee 0x105448f88070ded) (w 0x117c36d44a987b2 0xd1222fc6a70dae 0x149c18486a304b2 0x1bdc1c88ab5015e))) (q (q (w 0x167438287670762 0xbc432086350c76 0x1ae4245859b09fa 0xdcc04383d90806) (w 0x42422f80ed0d6a 0x3b4242851d0a06 0x14a21a2c087060a 0x247c01f863b159e)) (q (w 0x1f241ec83730a7e 0x1af420a84a9123e 0x1acc1ec8123010e 0x5fc42c4403860a) (w 0x117c50d865688bf 0x18ec3b383910146 0xdcc35c848b09fa 0x92c2fc44a987b2)))))) (q (q (q (q (q (w 0x286c32e8a8d02fe 0x12a4371853b0146 0x144c35983d9010e 0xd1618283450806) (w 0x21a182c3050d65 0xc161a283051096 0xcfa1a2c8e70015 0xc1435d44038182)) (q (w 0x12a60c08abe860b 0x1fd2182c4830609 0xd84225401d803a 0x1934489452982f6) (w 0x14de2f085e30c22 0x14fe48f87311181 0x2a222b5c0f70d45 0x235c4e945918612))) (q (q (w 0x171e1b084be8b37 0x2d222ffc17f1169 0x1d8c2ff460785de 0x17ea30fc36102fe) (w 0x17ee12e8607098e 0xe4c1c882f11619 0x2104139460786e6 0x25b458684448c53)) (q (w 0x17643ab88410be6 0x181e0be80bb0c0e 0xd6422486290bf9 0x181e0be80bb0c0e) (w 0x18a60e6830910fd 0x1a1616182c70fd9 0x2cb2350c24b1391 0x92c486472b8586)))) (q (q (q (w 0xd643a585048e6b 0x181c26385fb094a 0x1c6407a83731556 0x17ee05d817d082a) (w 0x1d5c3d78b4504f1 0xbac2d286078f26 0x179442087028e7b 0x1c0a3a5c0f70dee)) (q (w 0x146435947518f26 0x1de23b6c3050eb3 0x1df63b68305082a 0x1b723ccc8670609) (w 0x1a8c33481090a6e 0x1e863be86f70f32 0x190a3dcc0670279 0xd84125826b14e2))) (q (q (w 0x60404d8b3b0016 0x1ee4005409b8952 0x604254809b0192 0x1df436e849f0d02) (w 0x26e043876d0806 0xd841258b5b1051 0x1a8c04d86688193 0x3b418285170d72)) (q (w 0xc1428886bd0f42 0x17942ce8a2a8137 0x21c04d877d0dee 0x1a0455486568953) (w 0x3b43be87990c3e 0x21c3b684030952 0x1af4334809b0592 0x274a04dc3050a22))))) (q (q (q (q (w 0x15c41868b05039e 0x1124553894d06b2 0x1ea439785f3111a 0x73e2e787570e0a) (w 0x5409986070aad 0x17ec0e78393162a 0xdcc555874b03c2 0x1c6407880f50f32)) (q (w 0x1df404d80bb02fa 0x144435e80870eda 0x146436c4087860a 0x73e22f86568137) (w 0x1122182c1830111 0xeba201c4bb10ae 0x3ec31444a99012 0x16741648ab68977))) (q (q (w 0x133c27285908ae3 0x1bdc4f985dd16a6 0x244a2e7c45706e6 0x1ea439783af01da) (w 0x164438f45fb8e0a 0x20ca303c4c704ba 0xaf437b417b82f6 0x8be117829c857b)) (q (w 0x256c02c8359131d 0x4c43a3844912e6 0x17942ae80b906e6 0x105437b87050be2) (w 0x3ec0e284a88c53 0x1ea43978b048dbb 0x1db642d82788e97 0x14023bec77110e1)))) (q (q (q (w 0x23a21fdc4eb07f6 0x13ae2848505058a 0x1d320a1c14302c9 0x1cbc3b7416585ae) (w 0x7bc01c854085af 0x17940bf857b10ba 0x10540ce83ad1032 0x176c1d745098492)) (q (w 0x29fc020803f1016 0x150620a82490a12 0x274a2edc3730f29 0x17222b8c5710c9e) (w 0x17640cb803f1082 0xe442ed882f0e82 0x12fa2e4c41506e6 0x15041ac84a50c4a))) (q (q (w 0x27e22a0c4150492 0x2cfc2d0462591e6 0x12fc252830c8b43 0x15e431087fb0076) (w 0x11042c3858d0e0a 0x67412487a304f2 0x176c1eb83cd08d6 0xc361b986b9033a)) (q (w 0x181452d82c5152d 0x161c2c6870513d2 0x70c247860704ea 0x1e6c305862505e2) (w 0x9241b98457093e 0x176c1e683d7082a 0x1ae418686b7033a 0xc36084813c84eb)))))))) (q (q (q (q (q (q (q (w 0x1de435982750d69 0x200213ac5170a32 0xb1c0e0885d0b26 0x169414486f68383) (w 0x1f6c2c387930e0a 0x9640ce824904e2 0x12944de85e08513 0x2b3c542894d075e)) (q (w 0x105405d837314c2 0x177401d4593879a 0xe342c985c30aea 0x674144824906e6) (w 0x96c2c1403b882a 0x2b3c0e1848f0b9e 0xc2430586250a5a 0xec2a08509093e))) (q (q (w 0x30c1b984150512 0x9240ce80bb015e 0x1de435a86b90eb2 0xee349851704ea) (w 0x222c07a80f10e79 0x9643f0427586e6 0x3d402c82bc8513 0xe362cb89d2857b)) (q (w 0x9d6124817d04e9 0xb9c32384410a41 0x92424f89d30c86 0x142623d86b68883) (w 0x1ae420a83730882 0x154c52d85088883 0x1c143fd86f7007e 0x283413985c90b0e)))) (q (q (q (w 0xb0416588bd04ae 0x10541b982850882 0x116c35c82750cd2 0xb242b88508807f) (w 0x1ae401f82758d46 0x146435984150d26 0x11060c08138807f 0x1a0433485098212)) (q (w 0x9d406080bb0146 0xfc35c8693082a 0xec3bc85190d66 0x164098403b8a2e) (w 0x5f40a488b6807f 0x28b2060c4150492 0x526493864f0996 0x284a01dc03b0d39))) (q (q (w 0x1284568427584b2 0x5fc3b182ea8a43 0x154e0cb82708a83 0x205a2b8c1730f45) (w 0xb0454f45938efa 0xb2456582728b93 0x98c27745cf84b2 0x176e21487e689df)) (q (w 0x26622f0c0091665 0xb34056460789a6 0x5be49e816e815b 0xcea166c2b90f01) (w 0xe942348a07000a 0x9f4269850109b2 0xae407282830812 0x8360c1820c8677))))) (q (q (q (q (w 0x1ae21d2c3210bc1 0x76c4fb45e188fa 0x1122321c00b0c17 0x1d7c4c3888d0b7e) (w 0x1924326855d0bbe 0x1c222dfc4150c9e 0x21bc23d83cb11ca 0xac441d85bf0c0e)) (q (w 0x1c6407680f11216 0x11ac1b9817d057a 0x182c5a1473d882a 0x98c19f86630f3e) (w 0xcfe19f86808e83 0x1cf43a0874d9636 0x1cf601d87790eb2 0x261c4468aa70b21))) (q (q (w 0x16fc2ae85df0ebe 0x181c32786490c9a 0x85c1fd838709b6 0x10541d484590e12) (w 0x5f437982c112b2 0x2407582b11076 0x1430083890246 0x242c131829b03be)) (q (w 0x3ac0dc8b3e81d7 0x242c37982b11076 0xaf438c80ed01e2 0x19a2075c41502fa) (w 0x1cf43ac80eb0e9a 0x4fa075c7790076 0x7fc3ac4217831a 0x274a15ec6a301ee)))) (q (q (q (w 0x4d20a4c49f0292 0xb340c086570de2 0xcfc30f80ed01ae 0x1464359841503fe) (w 0x1ae415e86690592 0x1de407586a30a2e 0xa5a075c6930076 0x21c07542bd967e)) (q (w 0x129424f8a7e81d7 0xe1e3158472867f 0x19ea1fdc59305c9 0x2d2c05a868b0c52) (w 0x11ce051879f09e6 0x198c20a83db0e8d 0x1e7c1b984730cf2 0x5f433144738146))) (q (q (w 0x188c23984db82ee 0x304355447381da 0x21fa060c6ad0d22 0x6ce07b81b30996) (w 0x145c3cf84730c01 0x7fc35e44738146 0x19a428b80c101ee 0x3ac01d86b308e6)) (q (w 0x28c529803a8183 0x270a0ffc0c101d6 0x4d400682b90f02 0x195c32980c50d02) (w 0x1ad435c861f03ae 0x3b413681230146 0xb2431980fb012a 0x31628b86a3082a)))))) (q (q (q (q (q (w 0x1adc0a4c1c70291 0x1a8c16486b908f6 0x145c0628693082a 0xec0ff86b30d7a) (w 0x19a201dc0eb0182 0x144401d40c190be 0xd8445585fe8077 0xb7c25840c582fe)) (q (w 0x146401d40eb8872 0x75e33282e08077 0xa1a0ffcb030e2d 0x169c38387050ab2) (w 0xc2429242878b46 0xee043803a8873 0x21e122823d0b09 0x19ca239c4d70531))) (q (q (w 0x7e40d444b18176 0x7e60768a2a8353 0x1be428289950fc9 0x13142fe864f154e) (w 0x3c438d812c89af 0x2be41fd452586f6 0x168c19f87888b27 0x10540be8acd05ce)) (q (w 0x1ae40be82ac867f 0x11f43ac869d0d26 0xc8a156c47b0cd2 0x2d6c2244405880a) (w 0x3441c0878c8b7f 0xb601683a68c0f 0x22a30fc03b0d5d 0x5860a38161154a)))) (q (q (q (w 0x188e215808102d9 0x80a156c47f0559 0x91457c42298452 0x1d40c281608c53) (w 0xb9431482ea82c3 0x9ca315c52d0c53 0x81c175463384b6 0xbdc191466384f2)) (q (w 0x4ac02c862a8ccb 0x18aa095c0a7016e 0x29c05b80f5024a 0x1dac02c83468c57) (w 0xfa1a3c1310766 0x65c2b3403f81ea 0x92444f4567833a 0x16ac26b812b0df3))) (q (q (w 0x5f41a3855b0aba 0xde439780a7016e 0x1a4c3828415075e 0x15dc0cc434788d6) (w 0x18ac2968af90b4e 0x2dc23d833f0d6a 0x92409380f5014e 0x49e1a386930d72)) (q (w 0x4c435c812b0d25 0x49c2aa85a302fa 0x55c0fe85a08257 0x18ac345865f0306) (w 0x111422483cb151a 0x17c409580ed024a 0x2cc05181270b46 0x11fc15686a3082a))))) (q (q (q (q (w 0x79a092c47d0eb2 0x165c3da4127832e 0x10541648a2b1416 0x49407b87590257) (w 0xb9416289a2824b 0x49434e415785d6 0x6661bf8664824b 0x1af20f3c2590acd)) (q (w 0x22a092c511024a 0x19a2045c02b004e 0x152c06342ad824a 0x3ec4a040c78a3e) (w 0x170c4618278867f 0x7bc3ec8278868f 0x147e5658ada89af 0x152e096885b13fd))) (q (q (w 0x15543c98705083d 0xa5a20fc12d0aae 0x2cc20f456789b2 0x168626687fa883f) (w 0xe1a2e1c76d0265 0x133443f828f0992 0x285c13c41b38366 0x132607b854a870f)) (q (w 0x3a20d9c0f70365 0x23840f740998132 0x2141ab454b922a 0xb2c11b82e8810b) (w 0x18a44a985c08c57 0x84412a4709954e 0x234c26285fa84ab 0x1c5e06f8a528bf7)))) (q (q (q (w 0xbac17282450e55 0xfbe2b783ee8e33 0x2bba031c0630269 0x9043bf471b80b6) (w 0x16c4a742398472 0x1cf602d88a28483 0x1cbc3828a7d0891 0x1d1e11f82ea8e83)) (q (w 0x112422283d11299 0x1d8e24f8a988e9b 0x2c1a3b6c5c10e31 0x3dc50140f981f2) (w 0x2dc05385308efb 0x17ee39785fa8f13 0xeca3c6c2c90d79 0x2a1a3cac0f50612))) (q (q (w 0x96c0d4437b86f6 0x1e660b986808353 0xa023cdc095018d 0x145c243428188d2) (w 0x16418486fe88d3 0x282c41546ff81ea 0x11b620a80f708da 0x2b6a3cfc2c515c9)) (q (w 0x1d960bb82eb0eca 0x924334871d0d45 0xce44b147a18d72 0xa0c13e84d91206) (w 0x277452847b581be 0x13fc39f83a709b2 0x1cfe06f87b5056e 0xa5c0ec87850fdd))))))) (q (q (q (q (q (q (w 0x7661568263124a 0x1a4634d82c90d21 0x1a4434dc7a10d79 0x76623482c103b2) (w 0x1d3234dc69b0d25 0x1c143af837b0a62 0x16c02c85a30b56 0x105412482a9159a)) (q (w 0x1a0433486bd0d72 0x1a6c13184db0d26 0x11a4156833b03b2 0x1a44e041d98a22) (w 0x4fc4f088948553 0x36430383a70302 0xb0443842ad8812 0x168c351872f117a))) (q (q (w 0x1d94175825704b2 0x924156868102ee 0x1a7435e86b9082a 0x76439f86b50d26) (w 0x146428b85110d66 0xab61a884b283b3 0x241a1a8ca4d0539 0x1034285446981ce)) (q (w 0x1a6e14e8ac50582 0x29ba39fc0bb0259 0x151427b478582ea 0xf5406347a184be) (w 0x31e29385c51646 0x21043978641096d 0x96413985cf0b0e 0x284422a44b789be)))) (q (q (q (w 0x122c25e47b58856 0x105c252850a8f73 0x4cc00a83968f93 0x1d5c2fe855d0172) (w 0x4409647d98be6 0xc240d947db8262 0x1f6c29841b3839a 0x169c383855912aa)) (q (w 0xe43f547dd8b46 0x104c3ed8131062e 0x15643af89550522 0x169c2d5870714ca) (w 0x3dc4fd82e50b46 0x4c639585f68073 0x4b409980371311 0xaa432b4317935e))) (q (q (w 0xaa609f813913c2 0x24f23edc4d90671 0xe5c1c88037002a 0xd8a1cbc12d0266) (w 0x2a8211dc23b047a 0x1bca1b1c2c909be 0x1cb22e4c5c90212 0x42414d860103b6)) (q (w 0x13842a247e184c6 0xf844bf84f90fcb 0x1f9627187e48fcf 0x22e23f5c24915b9) (w 0x7c34a47ed82f2 0x10ce219895e8d2b 0xfaa3f7c369146d 0x1d1420e43eb8666))))) (q (q (q (q (w 0x1d161248362883b 0xc623fac0af1611 0xc2c237434b8696 0x130c31c430b88e2) (w 0x1bec467896c8c73 0xe9a400c1a50f26 0x27c25e48098802 0x27e245849f09be)) (q (w 0x202e125817905d5 0x1e9a02ec17900b9 0xf4c27c47a78216 0x20a612c8a1e9033) (w 0x20ae05480b90a59 0xe4442886390ba9 0x10ac0c483a48723 0x10ae2118a24874b))) (q (q (w 0x9f22eac72b05d1 0x1f543a1463981be 0x5cc419c4fd105f 0xce423383a29097) (w 0x2ce2428c28308cf 0x220c56d48578e1a 0x22e242cc7930e1a 0x1e4c42b485b82fe)) (q (w 0x21761ee844a90af 0x223a42fca290015 0xc40164871838e 0x24c1a68088805b) (w 0x7a612481e88113 0x37401289170059 0x9c42638644869b 0x182430288410c7a)))) (q (q (q (w 0x236a304c48b13f2 0x26cc0164879861e 0x554153815890f7 0xa9e2118a4682b3) (w 0x2cda43fc3f90741 0x364404488385fa 0xe0406983a09013 0x5cc0598816911b)) (q (w 0xd24283488f84b2 0xf439780c7117e 0xf9c2d180190156 0xb9440a8817143e) (w 0x137c12c87bb1142 0x179a01ec2c9111e 0x114c57e40ab8852 0x2262063c02f0746))) (q (q (w 0x278409f83a1004e 0x179e0c784011012 0x2c04e846714a1 0xe84229813913c2) (w 0x277422983a6813b 0x2c4318a5113c2 0x27604e84d90702 0x2741a68a73018d)) (q (w 0x31e11b8acc813b 0x102a1a6c1050771 0x1e2a1d0c31f0642 0xb2456e47bb882a) (w 0x205656b896e9013 0x20720a4c2c90291 0x1407448959302 0x167430787fe81d3)))))) (q (q (q (q (q (w 0x22661f2884a8fff 0x1922455c30108e9 0x1ffe283864f0ffe 0x22d64d58a3b0631) (w 0xe245bc11d0779 0xdf41da403982fa 0x1bbe377877e9173 0x127c3d4872f15f5)) (q (w 0x136414983bc9177 0xc5618a83b88527 0xef613581170535 0x1c8a461c0dd1255) (w 0x1f8c44b472381c6 0xbdc43647e39452 0x231e08d831490db 0xff419148cd86fa))) (q (q (w 0x3a600480e8919f 0xdf401787e30f0d 0x235e1648a2091ab 0x174a46dc4df14dd) (w 0x19a22e9c6fb0e1a 0x239634e868101ae 0x106c57c83330b81 0x250c28384f709f2)) (q (w 0x210439786411532 0x1d02473c4df0b0e 0x8441144741882a 0x2c044cd4211854a) (w 0xedc1dd84d90602 0x541794229823a 0xfc418d83ec854b 0x51c21281668637)))) (q (q (q (w 0x436086890482cf 0x7b21f6c03b0d61 0x2321f8c8e1122a 0x3a2040c08106ca) (w 0x13643ed839f080e 0x13f410f832a811b 0x8244bf82eb05ca 0x90401f85268657)) (q (w 0x18e08380628fb7 0xa0c0dd883d04f9 0x23ae0c4830c907b 0xb2417187d5123d) (w 0x23d62148af691e7 0x10aa0c5c18b0c45 0xe141a643838706 0x10ae0718882869b))) (q (q (w 0x17a22bfc3290afd 0x5dc384423b8476 0x17b62f68b248bd3 0x802311c03b0d75) (w 0x137c458420183fa 0x220e087800a8e13 0x1cbc5738a230ad9 0x18d411e82450082)) (q (w 0x25e43b9809f102a 0x1adc24f84830d6a 0x146c35c81e108fe 0x1af428c86bb09be) (w 0x9400547738a2a 0x1a8a458c9e1027e 0x13dc1b186410b92 0x1ae423d86b51062))))) (q (q (q (q (w 0x13bc399436389be 0xb0435186b50de6 0x1adc56e8809013e 0x1dcc349824906c6) (w 0x146428d86bb0d72 0x1a741b1c5150d7a 0x202616487fe8b93 0x5cc16482d11445)) (q (w 0x3460688a3285a3 0xfc38a882b1559 0x2aa38ac55d0b5a 0x62447c813d008e) (w 0x93a055c10b0f4e 0x192c097424f86d6 0xb2430986110b3a 0xdae085813c825f))) (q (q (w 0x78e2ce85ad03c5 0x1d02325c26b1179 0x23de2aa855d0bfa 0x1cca05fc0bf1679) (w 0x238a47dc139106e 0x29ca07dc30901f6 0x238e06f88c3004a 0xa6a031c18700c5)) (q (w 0x654545490584c6 0x4ca486c48b04fe 0x1d8238dc12d0e36 0x21723b0c23f092e) (w 0x104c207831d129a 0x14e449b485d95da 0x128c0e184708a73 0x11c620a86188387)))) (q (q (q (w 0xa1a12fc25f143d 0xf94479428781ee 0x193c2d688d691e7 0x16ac3af874091af) (w 0x60409f47418b46 0x5dc1f085f8922f 0x24661ec8ac08bf3 0x1472460c8d71181)) (q (w 0xb2452048d788fa 0xf84195844a9237 0x249e163852a8657 0x12a195c1770655) (w 0x6c29c404b86a6 0x1b261ed86c88037 0x78e42081e30fe5 0x234a494c3150015))) (q (q (w 0xafc34e44ed89da 0x24ae1318a5091a7 0x262a49bc3d90f75 0xd0418b43318662) (w 0xd0650088c8862f 0x24ee02280430539 0x2a49ecaf10efd 0x1a0a49fc88d005a)) (q (w 0x1fa24a0c3d907c2 0x168413847e987ba 0x193c32488410bbe 0xbec19145a194ea) (w 0x177e40f862885f7 0x1c4a3edc37b0fb5 0x272389c4e1081e 0x271409f409d81be)))))))))) (q (q (q (q (q (w 0x17bc349494f8272 0x257e23f869292a7 0x172433449638bde 0x11ec35a896312e3) (w 0x11ec4a986b492f7 0x182c401498188fe 0x152c0c88230930b 0xb0457485a70aee)) (q (w 0x65410a82af11fa 0x98c3fc827d0b96 0x1a741318693130a 0x11fc351847b1302) (w 0xfc20c8c97b0246 0x2040df86410af6 0x21ec2b38979123a 0x172c10982150402))) (q (q (w 0x1fe413e89e708ce 0x182a109c26309e6 0x5e437c423184c6 0x84c040865d11c2) (w 0x85435e887b01da 0x1fe42e58601123a 0x2c43080e70402 0x13cc00385150462)) (q (w 0x1a02040c2630246 0x20441886af1132 0x6444bd847f08f6 0x20623f86930d46) (w 0x1a740c8c5ef0d69 0x20423f847b0d26 0x1e4c1a340818466 0xf2c42c4213833a)))) (q (q (q (w 0x1e0432142138426 0x98c4a582af10c2 0x20604086b8842b 0x24a2118c2db11f9) (w 0x9ac45643479306 0x1aea2a5c983068e 0x14c442e45678322 0x182e20487868af7)) (q (w 0xee2321c17d0f45 0x22f414e84d908ee 0x11dc1de465d8222 0x76c3d6434d869a) (w 0xeea0edc3470016 0xd1e0888ac508ee 0x23e41a3815f0cb9 0x1a8c088834d03b6))) (q (q (w 0x76c1c2854a868f 0xd1e1a3866883b7 0xdf4017834f0809 0x1a720edc1db0d5e) (w 0xea42b3834d803e 0x190a0edc82503b6 0x1ad400f869d0176 0xea435c86a303b6)) (q (w 0x4744af847b068e 0x76435741db8d46 0xd1e35885670076 0x101612d82c50a3d) (w 0x11de06c818d129d 0x11fc35c81db068d 0xd1e23f869308f6 0x235a2a5c9390d75))))) (q (q (q (q (w 0x13fc49f456783b2 0x434495863911ae 0x159c131801f0cda 0x1f84336410d8d26) (w 0x187c28e4567803e 0x1a74349810d0ace 0x6540518390821b 0xe46131883b04fa)) (q (w 0x143c24e82390f71 0x1bdc58e840d081e 0x80c07682a10762 0x218c3008091057e) (w 0x1c9c1c780a305de 0x18f438287670c42 0xabc27e86350c76 0xdcc131848b0722))) (q (q (w 0x2d4445409187b2 0x1a1c0bb89330ce2 0x9f430082af01da 0x98c11880910492) (w 0x19c40768a34816b 0x85449987550d0e 0x98c39385d90aba 0x85405180b4842b)) (q (w 0x1aec13182310122 0x1a041f0884a8123 0x1ad433480b58916 0x1abc4ab8717042b) (w 0x144404882630462 0x1ac428886bb0d26 0x76c1a3869d021a 0x204351847f08f6)))) (q (q (q (w 0x20435940918d72 0x2cc2b840818122 0x20623e80808123 0x43657a87710de9) (w 0x1aea0edc8490d75 0x1ec2118c03b0e4e 0x287a11cc3f310f2 0xdf41cf42a18e56)) (q (w 0xd1e3db8928857f 0x97a1c8c5130d71 0x92c2a0425f8586 0x181c071800a8763) (w 0x208c49e45418c16 0x15c616484b68acf 0x14fa321c83109f9 0x165c515453f87b2))) (w 0xee420680ed0a16 0x1dac2c9076a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(3,125358621237395),(13,3320792278522472734741),(14,3689754181594427990053),(15,8412530502476195242009),(16,7674638256168252850309),(22,120960574595205),(23,120960574963845),(28,37782510923154717495468049),(29,16979255381),(30,4686035974915774218269),(31,10330568516987066195975),(37,15436669071),(38,91819959591047),(40,122060220457095),(41,7305658333200229924999),(46,1261030437329993745),(49,84122572824711),(61,62871706505693199774892168),(64,1892406),(66,8781650092566125265031),(67,224857711657009),(68,7637744768020833730696),(69,7674732831760427630725),(70,64382863942353719494115463),(71,175924880547857),(72,4169419053360532922393),(75,12544200348019135275027),(76,6641530511650326749316),(77,139103656788064),(78,1013427026294800537),(79,4686036006804967432240),(80,118209647976595),(85,123709488218265),(86,4685968444562810036279),(88,1823973793681547270),(90,47152719159951254941409305),(95,247615211824328711122280751125),(96,85772108210197),(98,508960090381336593),(99,11806353090425982885913),(100,508967237542723601),(104,120960574529683),(116,810733705035423879),(117,140204511453359),(124,1787976884513071108),(125,31133455808773399570071559),(129,100615582834820),(134,4686035998008270110745),(146,9335092931777203462169),(147,89462466222551896017911816),(149,4685909891718528278550),(151,1616862092596797462),(152,14905216937027835363350),(161,7010469897273833840782),(162,1148517422460141725),(164,4685981958111276490793),(171,1819630179841286176),(172,623988277361513036796581281932),(176,68007870329103000978653317),(177,12987070831177568526368),(178,17114325164),(179,8302021207809422663822),(183,6896328780477671077391603794493444),(189,10330613552982870114321),(197,1013423728363749521),(200,1026889442100944937),(204,1031441426817859781),(207,29058646048),(212,93090977724882706120196102),(213,10773389486384832880644),(217,463918594066161671),(219,99517413433477),(224,4169419054460850004009),(225,13208377720165357707305),(228,10920936384940078211079),(231,648580475996872796),(232,30829305680793252013326340),(235,76774980719650129333895310),(236,1139536064345866327),(237,1134960438115999769),(241,1950092727203307561),(243,51509349549918677013035279974718914564),(244,1333127614860410916),(245,886398317388639677134995267588),(252,1396198906136027189),(253,4648863265240792809516),(255,945894393560868001294238335014),(256,138551150108828),(260,14020966716625668907040),(262,779215654804922503),(263,1026918033095172228),(264,12819341489),(265,15385543892920651128873),(266,68914527786800730759503913),(267,707149264069992584),(272,7748786737422446591974866388893758),(273,123707340300436),(276,108207052178256423948238951),(279,1076464776828543126),(280,1531277205459083284),(281,1843324),(282,631424986754742959875395158166),(284,69823768112991733582282900),(285,33853243727977340482306097),(288,10330361346456203501573),(295,72846082454832482526281868),(297,1026937827122905220),(298,1080967826297438376),(303,32439284269078),(304,1396163716931960851),(306,14056991010046415265854),(314,1387155418165714973),(320,71637304308265030409142420),(323,11843201538727830822919),(324,247727119785000980),(329,8191322751510859112615),(336,14905216937027566829590),(338,1459212463857246217),(339,123709756727446),(340,87971199090704),(341,549711270947254737214635131022),(342,1080995317645107374),(343,103915996954781),(344,139100905971886),(345,139100905914525),(349,13134545706772720951337),(350,100617260728486),(351,120960709206212),(358,139100368904339),(359,1030089729150913121982588534788),(360,4686022494353596063769),(362,140200551833772),(363,1860056473280430135),(368,76774980719648480066453646),(371,4685968442362444513312),(381,1031444175261311109),(386,6493961058811382956168),(389,108210888628097960200814670),(390,100616052613256),(394,1040449725516660871),(395,58492928527078490931552604244706271252),(397,12839492374438441811996),(398,224306412503116),(405,940940827135494306750597283869),(406,572024229194088480),(408,4132561619850535206916),(411,594278926303732231058777817224),(412,117112082899092),(413,139102516584605),(415,11437373169107428777991),(416,7933059321781978038406),(417,1612345298024800335),(418,896316943107244164),(419,8523364151432687272068),(421,126457864577158),(422,8412152194057900466201),(423,118211594543254),(424,8486430124843791212694),(426,15385147558008279416877),(433,15100977305),(435,572025878327312416),(437,118208238657672),(442,1531276106215891012),(445,1540282755445891091),(449,123709756727431),(451,196266382622740),(454,11474446833129337110590),(456,2089072),(458,940872212773703600151911235604),(459,6896712539471997906047565113270292),(464,1135030266232430748),(466,1013423726082072711),(472,508960090515701777),(474,64987511328579828742283317),(478,118209782268051),(481,1531276106215890964),(482,1974396),(483,1585335794821480477),(484,139102919516317),(501,32946770778245046251143196),(502,16980295765),(503,37480131907821365579317276),(504,10921553439119171199014),(506,123709890871453),(509,4685896367175616430100),(513,34156213174251582665654304),(514,4685927890723740713001),(526,3542202753600629358668),(527,28412966733120985450618902),(528,4649007398023202455628),(533,69218862224589580804358277),(537,140202699579596),(540,255041944849045820856086970372),(544,86321931665556),(545,9663946777),(559,508966138031079441),(561,1843326),(562,255044968012293734397450125334),(563,117112082571412),(564,1031441424804364421),(566,4685936918815998140441),(568,4686035998007800291353),(569,124807321936022),(570,13208364209364596613161),(571,959367336481202321),(582,34156176249234388490338350),(596,28412966863738020437475350),(599,27203967239144241109311494),(600,8486186877130551762965),(603,38388006967723750129573908),(604,106389641590200916993515552),(605,3800421137435417001991),(612,3209981195944173182996),(615,1878068121400131634),(619,1955571067137730707464),(621,85772108308513),(627,34155954870289456265691158),(628,309514329408786528776199782420),(629,945824577910272770929064509484),(630,115465624213973144219402310),(631,1031424932129742981),(632,436900847075852320),(634,131949851967584),(637,123709488275609),(644,100615851286676),(655,3726521555206640369705),(656,34156250045217882449068076),(657,216055242866692),(658,3468379716618840866835),(659,218254266122244),(660,12987016787981905371153),(661,213858904293420),(662,222652312633348),(663,3318039),(664,224851335888900),(665,1878069770868924493),(666,1878069770264682516),(667,103672141215895200105029726),(668,3320792278522472734724),(669,563000536660877332),(670,1445717610041311280),(671,4686035998007800537143),(672,1139528917520195718),(674,37783101318059662709833774),(675,3318025),(676,2400525),(677,9297667975439353978912),(678,37783433377471237355864141),(679,6896247072203837765527830072967172),(680,1855536379099480096),(681,1387137825644060713),(684,3449113),(685,3514649),(686,3547417),(688,2892061),(689,3547421),(690,14315123789751604518916),(691,7707625171273863055013771471323182),(692,161079661477892),(693,100061396803607),(694,17531416839961858464342022),(695,191870819483724),(696,4686036006801745813524),(699,3449129),(700,3481897),(701,7139717699650942798592492047482884),(702,216060075294796),(703,37480131907821365780660252),(704,217707194990636),(705,222105241501740),(706,224854020571180),(708,29319919505397767626555414),(709,31131979875570177766735876),(712,31133160660864922755940356),(713,122106193677439773855449108),(717,13245334264205454065726),(718,3547447),(719,2089084),(720,314474552969070140199497277476),(726,3547457),(727,3252549),(729,87971199082632),(730,3318085),(733,3318087),(734,3318109),(735,34156213124710336557350944),(736,222657145061452),(737,1955517018993661739016),(738,217709342736460),(739,13577312605487772336145),(740,15100747828),(741,8412530547011919970441),(742,945824576877196547209141010476),(743,571987392802979860),(744,2793793),(745,1878069771338817604),(746,14906410393677867614240),(747,1720550988039798831),(749,127008694263961),(751,96718751551125146785382432),(752,1892464),(753,3514711),(755,1013427024684064916),(756,871606506408458838675701743645),(757,1445724206037114900),(758,567647482749549504034091789423825937645646),(759,563012082606710825),(762,138000857333908),(763,279253416822571030),(764,563003285104361501),(765,124828342955560721980309591),(767,1441214009675595793),(768,100617461874836),(769,3449189),(770,3481957),(771,139102516387987),(772,4612194981816908029988),(773,1139528917520195732),(775,3449191),(776,3481959),(779,33854018585810625662386222),(780,4686035996358532849689),(783,16980279383),(784,3481969),(785,8322211925),(786,34156213174254881670037540),(788,1819630179841876000),(789,1441221702901375008),(790,1139510222534189209),(791,1139534415078768788),(792,8117526758668903694468),(793,169328750534676),(795,1031445275242299525),(796,959370086871089305),(801,1711499815097966684),(802,1711436586065731685),(805,104465886814355),(809,88520953921552),(817,11807303344999421444116),(818,1031444175731146949),(830,88520954478620),(834,2324537475457372700676),(840,1144014372185038888),(842,68916667739741308687400985),(845,115460348697398782632910958),(847,3023169),(848,1657386792527863825),(868,9298113844446847803421),(878,28412966863738020437499911),(887,56826586148181901351099326660969087020),(888,84122438606985),(889,104465887043734),(890,1720444885033271358),(892,4169148825836944801800),(893,3416421),(894,34156213174253781957345348),(895,31133308234798268361678855),(896,1387155418031472665),(897,1387155418165714969),(898,3383639),(899,3383607),(900,14020097521898996146268),(901,25691961310803128658108438),(902,3416445),(903,4612172460519632535584),(904,4612235510914550038560),(905,37782916796576830470152224),(906,130869430089588641271906329),(908,1819630178901876768),(909,123622995624112820179902484),(910,4685909891718528237593),(911,314473646385412919117069566022),(912,1540282755446104086),(913,117108525670534),(914,138003474981012),(916,140202162667673),(917,222105577119788),(918,99516071190662),(919,3383679),(920,3137917),(921,10268893316),(922,38387564200847577482264593),(923,37783433377478385121067088),(924,1387137825643929625),(925,1387154318519672857),(926,10330415394599735599109),(927,10330559516384881221654),(928,11843381705806361255968),(929,175929444081696),(930,4686036006804832837673),(931,175924880678944),(932,38387896273767753061204000),(933,15237582624166085640230),(934,123323420617480157859676189),(935,4612235508163019161636),(936,1878047777549099033),(937,140200014823574),(938,140200014921878),(939,3416405),(940,2072672),(941,6567725519855788933144),(942,29319919527919614859722784),(943,3514721),(944,4612140932570307436576),(945,14093884491596093415511),(946,30528955852337957577236509),(947,3449173),(948,824256598612541575),(949,115465033918161135642271766),(950,96718234938697844852711456),(951,1720444884831944759),(953,1843369),(954,31132127499066211769253910),(955,4685720720192743718944),(956,2072702),(957,117108257234996),(958,84628017354219986402648089),(959,3320765255823988736044),(960,103366241001619),(961,117110606307475),(962,4612235510914549522457),(963,120960709206164),(964,1842001386330562566),(965,4686035998008270356512),(966,17046167607),(967,121510330744989),(968,105015844151461),(969,3416373),(970,12618036868861837647879),(971,25692699239112873404039188),(972,10469253145),(973,25388475337674377253666820),(974,29319845709414273399390228),(975,14906410433261292822560),(976,7707625171273862973942379565178926),(978,3514709),(979,123709488152729),(980,3383655),(981,1720444883154198590),(983,1878047778421514260),(984,981901830849675412),(985,38388006967746290587664416),(986,8302025738899525206166),(987,118207768879236),(989,4686035998008136097824),(990,14967038078),(991,3121509),(992,4612235508163019046932),(993,117107988676660),(994,117108257235078),(995,176475173437460),(996,14093884491595690663998),(997,3121463),(998,4686035998005652791334),(999,1396185707164614694),(1000,707149264137011332),(1001,86321931657350),(1002,3121473),(1003,563017030140674077),(1004,13023815693936053395461),(1005,8052963448264860111160699103977497),(1006,1012731970720109119572107509766),(1007,38387195049768031000723464),(1009,999917329071644804),(1010,4612240023311276949550),(1011,940872212958207072434334842909),(1012,314474553005990655443782287404),(1013,4686036006804967112745),(1014,175924612112401),(1015,1013431975707648145),(1016,100615448477828),(1017,169328482099236),(1018,1787975784867209222),(1019,1603349094557589540),(1020,100617461989524),(1021,12618144956902162448454),(1022,1441221703438303264),(1023,38387896273771049448300582),(1024,15385071001762416197637),(1025,99516339626118),(1026,3726490030009114501128),(1027,3121495),(1028,4686022494356817502246),(1029,175929443950609),(1030,9408965508355497320620),(1031,1396185707164639270),(1032,436900847075967008),(1033,563017030878871584),(1034,4686036006804967432262),(1035,279252317310812180),(1036,1711436586065551445),(1037,563012082002665504),(1038,1040453574142902404),(1039,1824027674583752780),(1040,563017030878756896),(1041,1711436586065731629),(1042,14698602646),(1043,154485544845344),(1044,279253417023766550),(1045,1824004580007124998),(1046,14021056788618216644628),(1047,209464548728864),(1048,131956697178221),(1049,4612194984565083021344),(1050,563000536660877337),(1051,815239503753126021),(1052,1720444882952609847),(1053,103366375415972),(1054,1031427680908771462),(1055,39881687938962269401209586782362058898),(1056,3547445),(1057,125350030385157),(1058,1031424932129906845),(1059,1974398),(1060,563003285439946777),(1062,767599902602380218662916603942),(1063,4686035991410394767380),(1064,959382181968781460),(1065,226503556464672),(1066,1878069770264944708),(1067,1878069770264682532),(1068,15385147562958699012137),(1069,175928370339857),(1071,999917329071620228),(1072,103366375415941),(1073,99517749108884),(1074,11363577184513824161817),(1075,2072688),(1076,1475820599486753849348),(1077,79172421296209),(1078,1031446924644491461),(1079,29319919527918515347783700),(1080,11437445226701668032534),(1081,103366241173637),(1082,1589840494832894014),(1083,27808430166941764950343700),(1086,12987070831177568067609),(1087,986405430476644500),(1088,1148555359906676919),(1089,968358042658816132),(1090,10330424401798990340103),(1091,113263389155483),(1092,2629913),(1093,216190375977730068),(1094,120960574726291),(1095,279253417023741977),(1096,117656267792479),(1097,139103053717710),(1098,127008492937348),(1099,122060220833942),(1101,1855536379099578400),(1102,108312969494662),(1103,216190375977730056),(1104,572025878327255072),(1105,10330415389651463372805),(1106,62870636653085369849487502),(1107,1126024165952250003),(1108,117110270566547),(1109,13208765033581937877033),(1111,84122707042440),(1112,743181909715222674),(1113,563017030140936221),(1114,9408875427566655824078),(1115,999917328870719671),(1116,122060220833990),(1117,15237582624166085443646),(1119,1720444885033271351),(1120,38388006895679899986894865),(1121,959382179619610757),(1122,8302025743298712887456),(1123,127008023134343),(1124,118211795779732),(1125,175925081907225),(1126,127008023158919),(1127,1013431426824708302),(1128,1612349146651058246),(1129,1148555904158957620),(1130,122060556394709),(1132,196271215165548),(1133,4686035998008269864989),(1134,123709756727494),(1135,968374535333134468),(1136,83572547723273),(1137,959366236701008005),(1138,81917106159640),(1139,11400659863432038375468),(1140,38387490413869084560539692),(1141,123707340300424),(1142,968374535937269896),(1143,4686036006804967432230),(1144,815249399827603589),(1145,4686035991408582983709),(1146,123709488275639),(1147,10367642179909597126688),(1148,87971199107205),(1149,815239503753150609),(1151,103366240837765),(1152,8855473099851636269140),(1153,959382182505652377),(1154,100617462005910),(1155,1031423832416747653),(1156,100615448576132),(1157,100617462079638),(1158,448188096881079768412525994076),(1159,1612349146651205670),(1160,38387564200847577482338336),(1161,945894395627069980082441085022),(1162,131951059410985),(1163,86321931649160),(1164,12544348973408069525572),(1165,1441221706256932893),(1167,208915733127260),(1168,6494006103054195196039),(1169,954848893111279751),(1170,104465887043719),(1171,1751934893556162604),(1173,959367338091905177),(1174,100616052613268),(1175,37783101318059662709923844),(1176,140200014921881),(1177,140200014946457),(1178,707149264137109638),(1179,4686035998007800537120),(1180,4612194980717127868448),(1181,104465886683271),(1184,954848891298914397),(1185,1720444885033402462),(1186,123622995615113317506555912),(1187,1787959290313760772),(1188,250091091644622525645348741157),(1190,1837530776884428881),(1192,1783495277937418316),(1193,756673464459108405),(1194,1396149973036507155),(1195,959366238379032733),(1196,4685909893919564873760),(1197,12987079838376621940768),(1198,108211847827261846859669536),(1200,8191322747111268819079),(1201,1040400240983449653),(1202,29058531360),(1203,13208332681418425950249),(1204,990909030104211613),(1205,990909030104211589),(1206,11363649242107861958661),(1207,13208440776058035019846),(1208,15099920408),(1209,12987016787981436035104),(1210,13023973324872827199510),(1211,12987070831176964505632),(1212,1711437685778686053),(1214,118211393142934),(1215,208915598639163),(1217,118209782145156),(1219,10330559509787811454981),(1220,841829755485587614731245502468),(1222,1603340847884836932),(1230,118207567093831),(1232,76170591758968490734878868),(1233,222105241526313),(1234,1396172513025081391),(1235,4612194980717195395140),(1236,421967249968925371922678417641454482661380),(1238,108207052178234428816678950),(1244,752189108969980050),(1245,1139534415078654100),(1246,1914091971422060592),(1247,999917328870596761),(1248,84122774061188),(1251,968374535467376775),(1253,8486470663288355209350),(1254,126458266828947),(1256,10268844167),(1257,14093884491596093440062),(1258,34156213124709237045723168),(1259,84122571825161),(1260,968361891083649159),(1261,66796730625444760787353622),(1264,87971199090823),(1265,37782510954696409709019158),(1266,3689691126247949647876),(1267,8412530547011919970436),(1269,5903665252851260727429),(1270,6457112614906776092808),(1271,12282159236),(1272,118211795796118),(1274,1031423832416821381),(1276,1603340847884836900),(1277,4612122917624860639254),(1278,12617964804669589348377),(1279,169328482099220),(1280,887312492832915590),(1282,1261061223655587860),(1284,12544222866020157857817),(1287,140202162692249),(1290,9335178530960543547549),(1292,1139528917520588948),(1294,1148536116775346326),(1295,279253416822439958),(1297,1720444884832075831),(1299,122060220784775),(1300,122060220833927),(1301,1396185707164639254),(1303,1616862088905768998),(1304,175926021431321),(1306,1261023840260243476),(1308,11437553330685045284889),(1310,1657386792661942313),(1311,38387453493361538668937248),(1312,175928370511901),(1313,990910129817165977),(1314,118207768854664),(1316,100616455241875),(1318,126457663250599),(1323,15237433991081509568537),(1324,6287802009404685512048074960191492),(1326,38388006922700398239588400),(1327,959367338091905181),(1329,1878069770600489028),(1331,63144577091463314241497409947485487110),(1333,999917328065290393),(1334,1012738319093439253095324467204),(1337,116010624778388),(1341,3136225744847934586905),(1344,1139534415213011092),(1345,13245334269153927553118),(1346,1837521980522930254),(1350,131947905556497),(1353,571987392802979862),(1354,122060220211335),(1355,7220817623877866079342033702862884),(1358,38386900045993434027507756),(1361,1387155418434150425),(1362,123709689569425),(1366,1819630175009447968),(1367,122060220588179),(1368,11363649242107862130708),(1369,954848886466486293),(1370,1783478785128718412),(1372,14093884498193834369086),(1377,1139534415213011077),(1378,999917327058518166),(1385,4685968444013389733913),(1386,4686036006804967055413),(1387,1616862093603905637),(1388,118208708272223),(1389,1387164214124494889),(1390,4686036006804967112752),(1391,69521425950597086920835222),(1392,1396149973305188390),(1393,14093884496543895789647),(1395,210015244632123),(1396,175929444253737),(1399,1842020078028251140),(1401,14093884498193834369118),(1402,175928370511897),(1404,222109872152620),(1407,1031445275242373253),(1409,1612356293946564646),(1415,824242854582960260),(1416,945862663279975253389777682526),(1417,1783457341564633129),(1420,1387164214124453908),(1423,1387137825308483604),(1427,14631403599),(1431,6494042131851214160008),(1434,6715299436706505596949),(1435,59243416400319521383055493),(1439,12819292332),(1443,1387164214124494893),(1448,14093884496544566591535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2734702,get4 s2734702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2734702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca285c78d0101 0x142e28585978a2a 0x7dc11b851f0931 0xd242e086170c2a) (w 0x22fc28383bf0666 0x1904327891f09ee 0x7de12c84df03c6 0x1aec040846b08c6)) (q (w 0x8de28586b30a32 0x1acc11b851b0d31 0x220c40e423788fe 0x95c48a85f68933) (w 0x41c00588f1106e 0x1a2a083c0ed0202 0x4e405180d7109e 0x176c3698373020e))) (q (q (w 0x2454479868a820f 0x1b1c0838193031e 0x146c27a809d0d32 0x1aec04082370d3a) (w 0x19a428586b30a32 0xd8c359409d88fe 0x7e409c41078cd2 0x204c32081710b3a)) (q (w 0x28c26f848b0c8a 0x7145334193896e 0x22fc511880f094a 0x193c04a87070f26) (w 0x2a4c2d185a50c82 0x1a5c1248ae903c6 0x1a7412c84b70326 0x20404e847b020e)))) (q (q (q (w 0x1acc28c86bb09be 0x118c23f86690a16 0x3341a340958d66 0x2761be8787005e) (w 0x2072083c3410d39 0x25f20c9c499020a 0xdfc43f41c58216 0xd0607582ae846f)) (q (w 0x1ad20fbc2c903ed 0xcfc342434788f6 0x78e12c859d03c6 0x190a1b1c1810d01) (w 0xf8417585a50e1a 0x5c40c3891506c6 0x5fc49c436388b6 0x230c41b86c70cb2))) (q (q (w 0x172c08084d90016 0xd8c09f813913c2 0x1ae21b1c45b0d3a 0x11fc1b184998bde) (w 0xd8e1a38669012a 0x73a25bc18711f5 0x1a7425b86b90916 0x2541b183d90932)) (q (w 0x11fc34983470cd2 0x23940bb8832839f 0x1a7406f80d71282 0x1ae424586930bde) (w 0x19a404a847f039e 0x1fdc27b40df868e 0xd8e1ec86ae839f 0x71206fc47d01bd))))) (q (q (q (q (w 0x37c35d41c5861e 0x136418a807081bf 0x4ec13e818d004a 0xc3e15c862d0272) (w 0x201224cc86701bd 0x15424c86930492 0x60418781370d3a 0xd1c040847f0216)) (q (w 0x1a4435413781be 0xc54206800b088e 0x172c26c8267076e 0x1d7c14680ed0276) (w 0xba42d185ab0e0e 0x1a7428886bd0592 0xd1c22d80810eca 0x11fc349824901be))) (q (q (w 0x1a041ed81770932 0x4de3578095026e 0x96434e85cb1489 0x20423f813704ae) (w 0xc8a09bc34708b6 0x27450c83f7038a 0x252204ec0df026e 0x130c260846106ba)) (q (w 0x1eac3b78839091a 0x129439786fb0c42 0x168c2d285a9094e 0xb2412482e905ce) (w 0x4dc0bb8680826f 0x20424c8347012a 0x9643b28680826f 0x10340c980db0d3a)))) (q (q (q (w 0x25404e8081026e 0x4de24c8249068e 0x1f243b784c3152d 0x163439786050f56) (w 0x704558840d0b0e 0x64c12c819d080a 0x4dc06b80d50d3a 0x27405180810592)) (q (w 0x12641248347012a 0x11fc34980df0ef2 0x1ac430f80de812b 0x764358409d812a) (w 0x11fc06f8095013a 0x1aea04ac34708b6 0x254334409d8c3e 0x37e4ba84b8812b))) (q (q (w 0x4de03f82df02d5 0x4dc0a980790289 0xa345a887a082d7 0x1694383872f0e1a) (w 0xb2426f82e30b46 0x1c2457486968327 0x193c32385ad0e1a 0x704168868a8383)) (q (w 0x100426f82c91446 0x29ca0e0c49d0796 0xb64b580e7005a 0x1ae20e2c88d0016) (w 0x1aec3498123042a 0x8540ec8694842b 0x11ec23e847f012a 0x94c26c89e6842b)))))) (q (q (q (q (q (w 0x39410a86b284af 0x1423f88cd04ae 0xfc20e2c47b038a 0xe6c14042158af2) (w 0x28c4340428189b2 0xa36164864f0b5a 0xc3e36787450da5 0xd5c2cc83650429)) (q (w 0x11e40df80490522 0x1864283840d093a 0x137c09182c9051a 0x204a10ac0f70626) (w 0x1a6433d848b02e6 0x64a18ac6970d22 0x5cc3ee43578492 0x186c1ab868b0442))) (q (q (w 0x106420d85c1063a 0x137c164828d0c32 0xc8c192822181ee 0x11ac18a830f042a) (w 0xdf401a84df050a 0xc3a10ac4d506fe 0x231c01a846b0442 0x1af412b80e5042a)) (q (w 0x146c28c85150d76 0xc94040809508fe 0x8541cf831505fe 0xb4005825701ca) (w 0x145435d86bd09be 0x71428d847b0a32 0x2540408285111a 0x21420e2c69d08fe)))) (q (q (q (w 0x21ca10ac399073a 0x28041d1822189b2 0x8e2146c0070016 0x704042423986fa) (w 0xff41f983230626 0x145435e844d08a2 0x25423f83ff0d76 0x1a2a042c51b0102)) (q (w 0x228420c81730326 0x64e07b8619122a 0x11fc041825510a1 0xac0c980930116) (w 0x25404083a3004e 0xcf4003800b01ce 0x11e410081dc8057 0x135404082850442))) (q (q (w 0xa3410082e08107 0x704015808306a6 0xc8c11c830f0242 0xc54042800b01ce) (w 0x48c0408285000e 0x146c23f83cb012a 0x114420083fd07e6 0x1af426f844d08a6)) (q (w 0x11ec1ff86bb0a2a 0x20e34a86cc8057 0x7c05a81d90d75 0x1acc35a86930d72) (w 0x11fc04a847b08fa 0x21634e81c50056 0xc410a85f50681 0x11fc23d832304ae))))) (q (q (q (q (w 0xfe4203847d0a3a 0xc6015840901ca 0x134426c80eb12ad 0xc8c28e80310746) (w 0x3941fc840708fa 0x714042802b0812 0x7c349402b8d3a 0x11ec1d4869d0d66)) (q (w 0x152a00fc09508fe 0x1ae4357817d0076 0x20c34986b30d6a 0x1a7423f8095003e) (w 0x1af200fc47b0056 0x1ad404085150e8a 0x7c23d82330d72 0xdba00fc47f0d26))) (q (q (w 0xae443815500ea 0x25442e284a5147d 0x20e1a4841c8063 0x1aea00fc47d003d) (w 0x2a3432f408587da 0xb2426f87d68117 0x160c16380c6816b 0x4860778a04818f)) (q (w 0x29ea0aac8750889 0x64e12c817d0592 0x16520e0c2c9102d 0x25400f80810ea2) (w 0x1d7c5428316838b 0x16ac20b87570ab2 0x1ff417385a50b4e 0x744298821d044a)))) (q (q (q (w 0x28ac3e7895501e6 0x2ac44b6817d0592 0x20405d825908d6 0x7c13681250d9e) (w 0xb920e8c0950246 0x2a0ecc17d0592 0x1ac41be802f118e 0x48c00f826d024a)) (q (w 0x1abc2048607012a 0xb244478680824b 0x7c09285110d7a 0x762092c081012a) (w 0x7140e887930b4a 0x254040847b024a 0xc20e2c5110d7a 0xbbc4a38531129a))) (q (q (w 0x3cc07789591086 0x103426282d683a3 0x25b444a87970b0e 0x76612c800d034a) (w 0x253401883d70f39 0x7440ec89470a62 0x3bc4ac80bb0d6a 0x5f4164870b01e6)) (q (w 0x20428886bd0d72 0x2540928517003e 0xc63ac81c508f6 0x21043028641039d) (w 0x7a040c2710b1a 0xc435d834712c6 0x1cc44bc401f8bc2 0x1b3a04acaf30063))))))) (q (q (q (q (q (q (w 0x8742b641258852 0xe3451c41c58082 0x137c41041cf8592 0x16ec1038af883a3) (w 0xc2c55c89f9097a 0xd0c39786030c42 0x1cdc31a863b0c7a 0x127c56b84570e12)) (q (w 0x1a8a0ecc4df0916 0x115c4d341dd91ea 0x34620080d0840f 0x4561c28115076d) (w 0x18920e0c2590381 0x856122848f0346 0x249a0f4c1c703d1 0x19941cf421d8586))) (q (q (w 0x89626287488443 0x1a72072c0e50d39 0x87c3774239921a 0x2bd417584cd04b6) (w 0x16ac1398663079e 0x156c3c985350e0a 0x9560be85570aaa 0x1a7206bc0d70d39)) (q (w 0xf7429a42578de6 0x1c3a12ac55704aa 0x22d2138c35d0922 0x1a72146c321085a) (w 0xf3c388426784ce 0xd7c38742d789c2 0xd7438742e1892a 0xc4e4dc829c861f)))) (q (q (q (w 0x1a7218ac1090c96 0x1fbc443431790c2 0x14b20b4c18b02d2 0x53c07980ef001e) (w 0x158c38c812d0266 0x3e0b985ad0aba 0x62e2ec86411059 0xb9411e82a303f5)) (q (w 0x16b440d800f1196 0x3e0b98563029a 0x1a72151c2b50d39 0x9ec34e41ad835a) (w 0x9fe13f869c84f7 0x1a720dbc1b70d39 0xa0c34e427d84fa 0x386070869c8507))) (q (q (w 0x1a72067c0cf0d39 0x34c34e40cb8196 0x36e06d869c81a7 0x1a72073c0e70d39) (w 0x98c34e41b18362 0x6e60dc869c84c7 0x1a720ddc1bb0d39 0xadc34e42b58572)) (q (w 0xae641d869c856f 0x1a721a0c6010d39 0x1fe434e42af855e 0xd1e47f869c8687) (w 0x1a721a4c9330d39 0x218c34e43539206 0xac6158869c86af 0x1a721afc90b0d39))))) (q (q (q (q (w 0x28434e436f920e 0xdfe318869c8143 0x1a72003c0070d39 0x249434e438592ae) (w 0xe66422869c871b 0x1a721cdc9f50d39 0x290c34e439d8e5a 0xfc652f869c87db)) (q (w 0x1a721f9c8370d39 0x51434e43f789de 0xfe63c0869c828b 0x1a721fec62d0d39) (w 0xb3434e433b8676 0x2661368098859b 0x562202c6390d39 0x214434e415984da))) (q (q (w 0x10b63c1869c883b 0x1a72046c26d0119 0x9b407444479006 0x9b641e869c81d3) (w 0x1a72226c4690d39 0x17d434e4451920a 0x11a6471869c88a7 0x1a72235c92b0d39)) (q (w 0x5ac34e4479896e 0xa06140869c82d7 0x1a72016c02d0d39 0x1334432447d92d2) (w 0xe4e00a80130726 0xc2a23fc01f0d89 0x1bd2185c457093e 0x20e26f85070106)))) (q (q (q (w 0x177a06ac0d5166d 0x7c40ef448d8b5a 0x13609e829b009a 0x1d0a247c2490ee9) (w 0xdf411044998bd6 0x5ac09b82ae894b 0x5ae0d18608826f 0xe52138c3dd04e1)) (q (w 0x18da1cac98d0f7e 0x15643ed40dd81ba 0x129e2d185a70e0a 0x1714253879f1481) (w 0xf4420a81770b82 0x2c429243d187be 0x2be42c0803f0a4e 0x1d1c3158241058a))) (q (q (w 0xf443a088f71482 0x1492058c41502ee 0x131445940a5814a 0x287c26382d08483) (w 0x71c3e642d18592 0xb0413284f687a3 0x2b5c48781bf053a 0x996245849f09be)) (q (w 0x2c0a018c0311571 0xf7e3ff84c7145e 0x16643ff86111605 0x129e164880f093e) (w 0x14d225bc1c71011 0x1cbc3b544b987c2 0xfc3c444bd8e0a 0x23441d6403f8e36)))))) (q (q (q (q (q (w 0x128418187050f52 0x15840a644c18826 0x127c25e414d888a 0x190441144bd882a) (w 0x135626f884111ce 0xae2020c0410ad9 0xd7c15882030372 0x131c38082b48373)) (q (w 0xc62277c5051622 0x7c19088dd0706 0x62e007818a8643 0x17b21c1c53f0c45) (w 0x13d631183730eae 0x13f4531845d10ad 0x25ba22ec70d07b2 0x14b40ab45059506))) (q (q (w 0x19400545078e7a 0x7fa032c69300d6 0x7fe24f87a90e5e 0x2062011c0231191) (w 0x1b24346450b89c2 0x7fc2b9451f9282 0x4be094812e8a63 0x14fe05b805b0b85)) (q (w 0x1e5c474890f05e9 0x8fc0f285b507ae 0x97404b8377058a 0xb94175815712b6) (w 0x170c02c853f0a0e 0x1d7c3d285870f52 0x156c09687930b4a 0x55e0be82790b1e)))) (q (q (q (w 0x28f42df848d0c4d 0x65c0ab41e58492 0x10f42e082e715f2 0xf5c1e681e506b2) (w 0x2ec24f817d0492 0x796112886e82af 0x169c3ab8559072d 0xd640f285df0b4a)) (q (w 0x95a112c9d506ba 0x9f2172c38d0fe2 0x99c13f437789b2 0x21ac04540cb8196) (w 0x1abc1ed86808117 0xe5e088835e84cf 0x4ec02383770771 0x24643114047821e))) (q (q (w 0x120e241869286ef 0x2732033c0670d25 0x254a082c01f020a 0x3642f3448d8ee6) (w 0x15861f084fc8a97 0x20a2dac0190f35 0x11414d40838e5e 0x116475810904c6)) (q (w 0x1acc022839d0445 0x5dc09188e4808b 0x11608480450682 0x1d41a3816102a5) (w 0x19440be865a82a7 0x5e40bf866e82c3 0xae43c889208447 0x33c15780790016))))) (q (q (q (q (w 0xd7c59f82d301c2 0x98c12b83410536 0x114111816102e2 0x944f68296819f) (w 0x9fc03a8b3f055e 0x27bc070835704fa 0x98c1118161019e 0xaa067c04502e2)) (q (w 0x93c1b2836907ea 0x1fc07080750042 0x44c08c82270016 0x8613182d9052e) (w 0xabc4f780e102a5 0x8606781710042 0xae22180450cd1 0xfe400540218042))) (q (q (w 0xb6459f82af036e 0x83c13d415384ae 0xabc1cc820d114a 0x2a9412b82d9167e) (w 0x54c002807d02ce 0x98c06780210056 0x114334879902e2 0x8621a8a26800b)) (q (w 0x26a015c01f1399 0x6344f54045803e 0x1a603480d48137 0x188a067c1cd01f5) (w 0xf3c38940d5926e 0x54e26f85d681f7 0x4da0b0c3610761 0x66c0f341378306)))) (q (q (q (w 0x83605c839283cf 0x1a4a098c2590261 0x944349420f890a 0x6be0d786928447) (w 0x1a4a0d6c1ad0d25 0x1bc349424d849a 0x1b6036869280df 0x1a4a035c06b0d25)) (q (w 0x7c434941b18362 0x74e0e9869283e3 0x1a4a0dac1b50d25 0x75434941f383e6) (w 0x7d60fa869283ab 0x6f20efc1e103bd 0x78424341bd83c2 0x1c60f08070849f))) (q (q (w 0x27f44bb83270b21 0x17642f285fd06ee 0x13a438a80a90172 0x5f407b89fb06e6) (w 0x88c035809283c3 0x754005406b80ee 0x11cc14e88a704a3 0x114c075814484f7)) (q (w 0x2512070c0e1036e 0x13f2075c2c7104e 0x1f1c38c414587b2 0x7c4524800a836f) (w 0x1afa0f8c06d00ce 0x2c3c09e42d98852 0x24ec00543278b66 0x19c0054327864e)))))))) (q (q (q (q (q (q (q (w 0x75408f829c868f 0x27c41a7835086cb 0x271c3e8435186fa 0x23e4088813d0272) (w 0x2934286829c86d3 0x7c08889bf0772 0x1440ef4377869e 0xa6424182db0a1a)) (q (w 0x14600f81110536 0x4c21c9c0e30fc5 0x4c62e285c101f2 0x13e427e84e10922) (w 0x79e16181e6873b 0xec620382f7074d 0x2a1fac11106a1 0xe0626c83810ed2))) (q (q (w 0x9844d281e703d1 0x163438385790516 0x79e0e382590b0e 0xa2e10081df052d) (w 0x259c24e84cb1099 0x71c38387a908ea 0x114e0d8846a8887 0xc62239c9cb13e1)) (q (w 0xc6618f833901d2 0x26b217ec2fd1191 0x244c34d840d037e 0xc7e24f87a90e5e) (w 0x1cbc4e9899d1175 0x12162b981ec88eb 0x121e06d81b10505 0x1dec235838108cd)))) (q (q (q (w 0x10342cd896e8703 0x12764f888970602 0x95c18f82c110a5 0x11ca265c005023a) (w 0xed4353447386fa 0x9c011404f809e 0xa6411581de8047 0x9e1358117077a)) (q (w 0x7b208bc74b0909 0xe02115c2490a62 0x19c3e243b587ee 0x1f4a1dec139027a) (w 0x4e609c813d00ce 0x1d543a9826b04a1 0x121624f84d484a3 0x1b40f980cb0015))) (q (q (w 0x1cac57040cb80ce 0xe320f9c23f1346 0x6c40d6800b05aa 0x16c0cd84d6847f) (w 0x7fc573858a80b7 0x2be417185a30e5e 0x141a26ac49f0492 0x156c2d281ef0252)) (q (w 0x16342c787930af2 0x14b426a8197163e 0x129a094c24900b6 0x68c23041ef838e) (w 0x68e24b88d9092e 0x19e033806d0015 0xae2036c1f10279 0x47c22841f1835a))))) (q (q (q (q (w 0xadc0f8411f83aa 0x21e043831c83e3 0x171a15bc30708dd 0x8440fa43078496) (w 0x128415b41f5852a 0x124449784c313ca 0x298c28584fd09f2 0xdb2108c70d07b2)) (q (w 0x24c0448219066a 0x19a03cc22300f2 0x2032049c13f0202 0x4060fe82db045e) (w 0xa6428782ad0525 0x7f62698101053a 0xeec26883010885 0x8b40ef4219876e))) (q (q (w 0x5c41608234845f 0x195a11ac74315d2 0x111c1364293830e 0x10c40a3813684db) (w 0x126024822e826f 0x51e1aa83310289 0x1592117c11104ad 0x154a10ec013043a)) (q (w 0x20ac090429584b2 0x7cc2ea41218a5a 0x13fc0238106855b 0x1e2083c3ed0ef6) (w 0xb7c0b282af035a 0x7f60fe829880f3 0x6d635a81b50855 0xce20d4c6450351)))) (q (q (q (w 0x1ab215bc37d0ef6 0x96c40b42df8a22 0x1dfc24d8b268663 0x80c15982050a02) (w 0xa74269826903a6 0xb0416282cb0532 0x604033830c8407 0x1a7c1834205820a)) (q (w 0xd6404342998bfe 0x16a214eca3f05ce 0x10f42ef8087137a 0x127c14e82b3882e) (w 0xf5c1e6801f0d6e 0x1de405d817d0662 0x4741e48202853b 0xf5c1e683cb053a))) (q (q (w 0x81433442038ef2 0xdaa101c6b90406 0xfea102c18100de 0xf5c1e683310566) (w 0x210439784ee853b 0x100c2fe85f10912 0x127c20b83590892 0x1ebc00e82788567)) (q (w 0x18a410a85a50f26 0xb2c15985c10efe 0x1aa424f829d058a 0x2ec1eb83cd0796) (w 0xcc60c9801f02fa 0x85422b80ad0b01 0xa7435a838b0fea 0x127c24181cb039a)))))) (q (q (q (q (q (w 0xb2400f86b7094e 0x19a41028656815b 0xcc435180ad02fe 0x83c35c82030ef2) (w 0x9e458c801c815b 0x1aba00ec7930f5e 0x9ec35140ad815a 0x141416082c909ba)) (q (w 0xc0435b86b5093a 0x7c17b811b0772 0xbfa0e5c40d06fa 0x1ae43bc81cb0906) (w 0x235415f802f0a82 0xf2c28b80ad06fa 0x42c329813c815b 0x73605682668397))) (q (q (w 0x26604c80e908e5 0x198416f824b0511 0x70435140e98dda 0x57c1fa80e90407) (w 0x43c09e89d102e2 0x26406680670016 0xbc0518511041e 0x7341be88d50f0e)) (q (w 0x2b61e580ad003e 0x235421d84370a39 0x644d440e98796 0x1fcc4ff82c3048a) (w 0x210457a82eb134a 0x6612c85ad0b3a 0x1aec05680e906c5 0xaea056c20f015a)))) (q (q (q (w 0x13aa074c19d070e 0x115c10981a30c8e 0x1adc35e86b509be 0x10dc21a842f0cca) (w 0x7c46a82bf081a 0xf641ee83cf0d5e 0x19ca0afc3cb015a 0x1ada0e6c68901b2)) (q (w 0x7c1274205803e 0xafc13dc86d0497 0x2b435783cb11aa 0xa7608883688513) (w 0xa7215dc7790d75 0xdda14ec6a30302 0x146088805109b2 0xa7415d81570cd1))) (q (q (w 0x1a0435c82bb03de 0x57c056828907b6 0xbc04c40ad840a 0x26600f837d0f0e) (w 0x2b60af83c50159 0x1b5a0abc86d0dad 0x260c027415f8a32 0x127c10a8af9093a)) (q (w 0x14640af86df0db6 0xbc391851110da 0xdf446a82bf0f0e 0x13e357801f0d6e) (w 0x13a0afc5190d81 0x13cc18d85bd0a2e 0x13e0a580ad0796 0xea40ab84810249))))) (q (q (q (q (w 0x49407486b6824b 0xafc3c382ed0146 0x1b02092c01f11aa 0x49610781250a36) (w 0x55e36c80e902ad 0x1aca144c0e90dc9 0x2b7a14ec8d50852 0xb040c2811d0f6a)) (q (w 0x2b543f586a505b2 0x1b2a15dc01f0752 0x1b1c15d82df8a2a 0xeec0ea834a8577) (w 0x61408e8ac508aa 0xea456a86a505b2 0x1b0415d82df003e 0x49414e847f0d8e))) (q (q (w 0x2b41e5804f0d76 0x1c1c0fc8474809f 0x191c48941258592 0x2b435941f98c1a) (w 0x1fb215dc519053b 0x9a02ec05d1112 0x161a004c01f0012 0x293456240278106)) (q (w 0x7c08e83bb118a 0x17432a40838852 0x173a16fc667166a 0x245416f8a5d0962) (w 0x7c0418321154a 0x61435e842908aa 0x14840f542df8a2a 0xf2c28d82de83d7)))) (q (q (q (w 0xa7402782bb0d76 0x1e9c46280aa85bf 0xa741e582df031e 0xb2401387028157) (w 0x1a8a013c6750d56 0x146c1d4802715aa 0x15c2013c1850106 0x19cc37386a90176)) (q (w 0x7c0c28083004e 0xc8455240278a36 0x1e4c2d2880b0cc2 0x20c22a86ad0e06) (w 0x10a40c286ed0cf2 0x9e013851b0a2a 0x4f409f810f1269 0x9c0c7810500ce))) (q (q (w 0xf4c1f1829d0156 0xf2c02782bb0d76 0x2640af4027815a 0xb64114404f8d76) (w 0x240435282c10f52 0x1b2c0e087b30b46 0x1b1c28a82490e86 0x5cc00f83a90a36)) (q (w 0x120c13286c28107 0x1b2c01e86a5023a 0x20c10786c70a2a 0x1a0c33581731566) (w 0x264027847f0d82 0x13e11986b2807b 0xf402783e50d01 0xf601380ad0796))))))) (q (q (q (q (q (q (w 0x13e176801f02ad 0x127435382c107e9 0x5c400f86d90382 0x1b6c24186d7077a) (w 0x283c36f4083841e 0x28c3db804f0106 0x235415f8787005e 0x19fa027c6c106fa)) (q (w 0x1b8a041c68b03de 0xbb4051866501d2 0xafc3c384270846 0xc9a055c6c711aa) (w 0x2354017844f0056 0xae357811106fa 0xb0401584fb0d49 0x146c05581ef0fd6))) (q (q (w 0x108c33286e08057 0x235415f85ef084e 0x146c01586c50dce 0x13c00f85190d76) (w 0x28c33282888057 0x1e1c213842305da 0x1b2c37588d5057e 0x13c28a801f0056)) (q (w 0x113c03389d88057 0x23543c380cd0f8a 0xae027802b0d5e 0xc4a017c51b0d65) (w 0x44416080090cfa 0xf9434580830fd6 0xbc35985190d76 0xf9402286ba809f)))) (q (q (q (w 0x11600f804f0d12 0x11434783e50465 0x1a1a022c6b30a2a 0x1aec1f2868b091a) (w 0x11410784830a32 0x9c01e802b0d66 0x2cba013c0ad0796 0x109c252402b849a)) (q (w 0x207c222403d8846 0x16ac2fe862912e6 0x14a2022c55b0aba 0x25c03087570be6) (w 0x151c29780ff0002 0x8342a74001806e 0x18a42d287930eae 0x4cc39f80370002))) (q (q (w 0x605d817d008a 0x22dc26c8049053d 0x224c11040378096 0x1161be834f104a) (w 0x187201bc03702d9 0x168c48d4049863e 0x1874183404f824a 0x7f2041c49f063e)) (q (w 0x12fa04bc43705ba 0xda024c49f0092 0x44415381890556 0xde535804b155e) (w 0x892000c1930001 0x12e05d817d0492 0x2ae2a0811b0089 0x112010c0210015))))) (q (q (q (q (w 0x101c18c40ad823a 0x28743328323057e 0x7c146837d13e2 0x2ac0278680819b) (w 0x3a635c801f0d6e 0x150435a811b0939 0xb24027868101d2 0x3a635c801f0d6e)) (q (w 0x7c24e82c106a1 0x1adc24186b5023a 0x3a435140ff803e 0x1aba074c6b901fe) (w 0x9c1d480e90002 0x1af428e86b90cd2 0xc9420540018876 0xd942db872305e6))) (q (q (w 0x1a8c160823d0b0a 0x28c57a82eb0c66 0xe8c2d688410032 0xbb40d28641057e) (w 0x20c4103860909fa 0x5f440d84830d6a 0x19a421d838906fa 0x1ae400f828d0d6e)) (q (w 0x1aba074c5110d76 0x1aec07480ff906a 0x19a401380010a22 0x184445588b88003) (w 0x21c44498599086a 0x11405580ed0132 0x7c35b849f0002 0x2b435140998d72)))) (q (q (q (w 0x9ec1cf40998132 0x1a0430584090726 0xdf404c86b50122 0x24635c80010cd2) (w 0x127c048804b0d5d 0x1ae435b8669004e 0x12e3bc801f0002 0x1af40be882f123d)) (q (w 0x24635d86b90cd2 0x260c2c5828f0d45 0x215c17e897f04de 0x29c05b87070e1a) (w 0x12642d185a50146 0x3b40be881b0e86 0x19a400f86b7019a 0x64404886bb0d72))) (q (q (w 0x1aec07f86bb0d72 0x9c33480010096 0x12e24186b48003 0x1af428c86bb03b2) (w 0x1ae400f86b70752 0x401386b30a2a 0xffc01e87e28123 0x233c01e40999586)) (q (w 0x7bc0ee403d884e 0x1adc35c86bd0d66 0x43ac40ab803e 0xb042148228815b) (w 0x1aec29a8add0c1a 0x7bc12486a3015a 0x127c05586af0176 0x1acc35b86b90d7a)))))) (q (q (q (q (q (w 0x24400080270cd2 0x60008597003e 0xb2402782990395 0x44404b404f893e) (w 0x23b404182928123 0x1acc02786a30222 0x1af40ec86bb0a32 0x1ad408280670752)) (q (w 0x7c35b86b90906 0x1a040518216809f 0x1a8a041c27513fe 0x283c35780830122) (w 0x210431086a10cae 0x1234320863d0d66 0x144435d883109fa 0x19c35c86b5009e))) (q (q (w 0x41400f80270906 0xda401b404f8002 0x44400f84290312 0x7c028824e806f) (w 0x274447c800a8107 0x25e4358091830e 0x12404b80370d65 0x1af40f786a30222)) (q (w 0x92400f86b7020a 0x168c11a40378d72 0x42c394821909a2 0x1ae400f86b70f7a) (w 0xdc04186a30a06 0x1aba000c001009e 0x145c000403783b6 0x15d40e4852c8093)))) (q (q (q (w 0x215c05b80a715f2 0x1d8426f87c106ce 0x1adc35a86bb033a 0x83c240801f0092) (w 0x1af40be80270002 0x12401780008093 0x12600085130cd2 0x195a027c1f70dd1)) (q (w 0x19042d6885b0122 0x42c08286bb123e 0xbc10785170d7a 0x9c00080490a26) (w 0xccc19786fc8003 0x1c7a013c3ef0afe 0x1bf2024c3030836 0xfa2041c32f0652))) (q (q (w 0xccc04140918ade 0xefc20a80908107 0x2cc2c940978c46 0x9c2e0809102ee) (w 0x8f417140278106 0x96c487856d0596 0xc242d684cf0c1e 0x141432786470c92)) (q (w 0x9c27283c10ec6 0x8543118097039e 0x9e24f84570106 0x2be400e81a1059d) (w 0x9e4043825d15ba 0x2ec2428aa304e6 0x7618e85c106e6 0x148431e84e30acd))))) (q (q (q (q (w 0x263437e86050946 0x228a041c4570916 0x14e415288010aae 0x122c0b580830036) (w 0x20e12a812c8037 0x1542048c17d083d 0xbaa04bc4c106b2 0x5f404140ab8a7a)) (q (w 0x247c1f584f68107 0xf7417040ad89be 0x1fb4444817a8177 0x20a45a3872a819b) (w 0x17042d280f90f26 0x9640bb876d156a 0xdb2074c413081e 0x6bc044803305f2))) (q (q (w 0xce111806b00ee 0x5dc1f082410eb9 0x1fcc2da82a080d7 0x1e4c19f829513fe) (w 0x2ab42d185a50e0e 0x2f40db407784b2 0x103c12c80e90b82 0x1f541ce40898826)) (q (w 0x3e42c040e985d6 0x13c44f184e3047a 0x51a07cc81b0e22 0x30c386885508ba) (w 0x3a207fc3d90a76 0x15ac33440e9817a 0x2cc1014125897a 0x51e34086bd0cd2)))) (q (q (q (w 0x25c2fd80271135 0x1d340098a6c804f 0x17c413c873b0266 0x14dc2fd87930aaa) (w 0x3c407680b303f2 0x1af2048c4150122 0x1af20abc68111b6 0x435d81571122)) (q (w 0x1ae4048866882af 0x1af4048c01f0d6e 0x1ac40b88681028e 0x195a0a3c6b30002) (w 0x1ae424f81870192 0x7c35984150d6e 0x1af400081470d62 0x1a8c2aa877c828f))) (q (q (w 0x2443348175024a 0x1adc35c866902ea 0x7c00086b10d02 0xaa2048c6b30d7a) (w 0x70416480a30e6a 0x4358841502ee 0x24ec1608910824b 0x42418687c500da)) (q (w 0x105409286a3125a 0x1adc35c86bd0d5e 0x1ac434081770076 0x5dc0ab801f0002) (w 0x51c04886b30d02 0x2202048c51100db 0x9a41358101107e 0x24c416e810909a6))))))))) (q (q (q (q (q (q (q (q (w 0x222080c01f081a 0xf8435a8831061e 0x1262044c1770d72 0x224241824901d2) (w 0x1ae40bb881b0826 0x2f425c408987c2 0x2241e380f90be6 0x5dc35c83e10d62)) (q (w 0x24435d86810002 0x17cc320832a8113 0x104c25c800f0b4a 0x1ae41f08503081e) (w 0x5c001400f8166 0x158c2af8277029e 0x3c407a81411082 0x5342fe84c709c6))) (q (q (w 0x21f416b878513c6 0x19a40598175001e 0xe1f080010d62 0x1f9c41881c30905) (w 0xc0c38687a90ac2 0x1ac2f985f10986 0x7c35b84450e22 0x1ae41f080010d62)) (q (w 0x1a8c001810102ee 0x1b435d86810112 0x14fa001c6b30122 0x12f42aa400f8336) (w 0x3d40944017825a 0x5e20a80170a4a 0x1a8a035c0010d61 0x5cc059806b0992)))) (q (q (q (w 0x5ac0e2881480db 0x120c35a88ef013e 0xa1405984850c66 0x1ac231801f0d6e) (w 0x1ce431981ea8113 0x16943d48793163e 0x16c1ea83e70b46 0x22412484990e86)) (q (w 0x2cc00f82330d6e 0xc03686b902e6 0x1cbc54e84ec80b7 0x168c24984910f52) (w 0x137c12487431042 0x1b63f582cb058a 0x8cc044cad508c5 0xc00f86b70d46))) (q (q (w 0x27e246804a8123 0x192c0c481090625 0x145435e87eb0582 0x8cc04f86b70cd2) (w 0x16c001801f0122 0x245a001c6810d72 0x5f4013405b80ce 0x11b4351804b082a)) (q (w 0x1ac43bc82050d66 0xcc0ac40278002 0x1aea019c0e300ea 0x36402d4027804e) (w 0x9c00186690c0e 0x604049813880b7 0x16c33b806781b2 0x1d0a013c003004e))))) (q (q (q (q (w 0x5f425e805b8b46 0x24e051888a8123 0x24610280910ef1 0x25944a6864f0ec5) (w 0x16fc07a80170f12 0x92420a817d093e 0x1ac410280910ef2 0x1acc35d80270002)) (q (w 0x4ac28486a8802f 0x3b42204091803e 0x73428886eb0122 0x1acc0a5801f0ce6) (w 0x36428440918006 0x7bc059c6690d46 0x1ac401380910006 0x1aec3bc80170002))) (q (q (w 0x404e86b0802f 0x5e11986b9002e 0x132438c82870f11 0x2464848250804f) (w 0x6e1c4801b0095 0x22c10380650369 0x3429c801b087a 0x9c35188a90122)) (q (w 0x2ad42e0831d0b5e 0x5f400b83890006 0x105435e8413081e 0x5f4138806b040a) (w 0x140c28e401b802e 0x15ea045c4f3004f 0x17f405b80a70f2a 0x5f400c84c90bca)))) (q (q (q (w 0x7ec27181a88033 0x1e541bd821f048a 0x1c343828af505d6 0x17cc2f885ad1082) (w 0x2f600c817d0bfa 0x22a404880650065 0x5c27980030306 0x1a8c05e84450796)) (q (w 0x195c04586bd0032 0x1ac00d8161040a 0x1ae4359817d002e 0xc742ac803e8033) (w 0x1d0c138801b8b4e 0xce207841302fa 0x25c13882d70035 0x814019817d0e86))) (q (q (w 0x1acc00c806b002e 0x19c33440198d72 0x1da00dc0030032 0x2962019c2710b82) (w 0xe74320859d067e 0x1fcc0cd8033087e 0x71c0f3829513fe 0x52c20780b304b2)) (q (w 0x12a2019c2490712 0x153201fc6dd0b6a 0x13141bc813106ba 0x27fc3f9819b007e) (w 0x9640e381e7052a 0x58432b84770d46 0xec4191833d0066 0x17bc124814b0d6a)))))) (q (q (q (q (q (w 0x81433480d9046e 0x435980170d62 0xc00d83890032 0x145436a40198d72) (w 0x7c00086d115aa 0x2b200dc0170032 0x106420d8a390f96 0x7c28a86eb0c32)) (q (w 0xe24044843b0296 0x5c00180190036 0xb2c16280408037 0x5ac40a803111de) (w 0x120c28a86b50d7a 0x6400b801b040a 0xfe2a586688067 0xce00c80030066))) (q (q (w 0x19940df808d053d 0x103421281170646 0x124c2c5874a8083 0x3c2d180a70756) (w 0x17403681d10df2 0x195c47081791016 0x1fac16282490246 0xc8c02a807a80bb)) (q (w 0x5a40b38041154a 0x100408c87b500fa 0x1fac160805d030a 0x17bc35a82490246) (w 0x1ad457f800b08c6 0x17bc03582050d46 0x34420080170036 0xfc01980190006)))) (q (q (q (w 0x6635c80030032 0x6427980370d65 0x2cdc4e0401b802e 0x28c0ca813500c6) (w 0x1bc0c6823113f2 0xbb432b87670c06 0x514103845f0c76 0x122c357866907b2)) (q (w 0x6400182050096 0x6c35886b3002e 0x8442ca40338002 0xa540f18a590c26) (w 0x9640e381e70976 0x30c05783730bde 0x1af201bc3d90a76 0x1af201fc4150202))) (q (q (w 0x192c16082dd0fd6 0x424031809b0016 0x1a8c01f81610cae 0xf6429d80a3006e) (w 0xcc10286af0cd2 0x400d86b30d62 0x6e00c80170006 0xce1d784390759)) (q (w 0x49a00dc01b0d71 0x216c52c81f300be 0x16942ca85750a86 0x71c07f852d0a46) (w 0x21241b982590976 0x1aba01bc0c3015e 0xf8c00e40198032 0x137c024883507a6))))) (q (q (q (q (w 0x64102846306e6 0x6603580170036 0x7600b809f0035 0x1a8c334818f0629) (w 0x81456a8add0582 0x92400d80170006 0x6c2318019003a 0x2b8c11d40038d72)) (q (w 0x178c2d6864d05d6 0x16442c483b30bca 0x137c04180b7014e 0xb143dd83dd05ae) (w 0xa00bc415021a 0x145c0014019841e 0x65c25585a08037 0x14b42c18591063a))) (q (q (w 0xb2c16283dd15de 0xb5c00780f101ea 0x1aec00b810d0f76 0x12d400d841502fa) (w 0x1ac10280190006 0x5e24086b4801f 0x3c00ec02f0005 0x103c16b400f8d7a)) (q (w 0xc289800e805f 0xf3c39785cc801f 0x2b6c3a784950b0e 0x435884150102) (w 0x177201fc19d09be 0x96c3fd87e910b2 0x115c0d1803f099a 0x12b426f80010d62)))) (q (q (q (w 0x6c35d40418956 0x7c02786ea8037 0x1af2024c003096a 0x126279804907a2) (w 0x14bc12e80fd0e41 0x10457c803f0612 0x54c4a186f515c6 0x1ac420a84df0346)) (q (w 0x1af422b8001001e 0x84c2d285dd0c8e 0x6c0248205002e 0xc28980190006) (w 0x146c00140178d5e 0x5e00b801c8037 0x105448f88070065 0x30c05783730d7a))) (q (q (w 0x1ac431183d90a76 0x81400b8001001e 0xc25a8205006e 0x188c1ec80190a76) (w 0x144c00b80010d62 0x600d80030d66 0x18ba001c1d3052d 0xd02007c9bb0332)) (q (w 0x408340178222 0x285200dc6bb0033 0xa0200ec001056a 0xe94000801d056a) (w 0x1ae40a486b6803b 0x41da4033882a 0x145c00f80330d46 0xce35887790906))))))) (q (q (q (q (q (q (w 0x1c9406e801d06fd 0xffc00789bb0c5e 0x43bd80330d66 0x3e33486bb0036) (w 0xbf200dc20f0d71 0x264540401d81ce 0x3b4164848e8067 0x92426580450d46)) (q (w 0x7c35e86b90d6e 0x5f400084810a22 0xdc01986b2806f 0xce24186bb001e) (w 0x17ec2d185f10bd1 0x5f434086b9012e 0x11b420a86a30676 0x1acc00f86b70002))) (q (q (w 0x1ac400785170a32 0x1aec3bc86bb0066 0xce24f84b6801f 0x5a00ec0010039) (w 0x147200bc0010ef6 0x13cc33485c90902 0x217a01bc001001e 0xdc08282b70866)) (q (w 0xde000801d0cd2 0x199c33980330ce9 0x28a408a800a807f 0x1ac201ec321007a) (w 0x843c74037806e 0x41be847d0142 0x1a041f088a08043 0x1a8c359817d0042)))) (q (q (q (w 0x7401e800f003a 0x843f189a08083 0x13cc35e828d086e 0x10401e837d003e) (w 0xdc358800f003a 0x19a432982a8803b 0x4460814b01ca 0xdc05a8680806f)) (q (w 0xfa01ec00f006f 0x7c01e86b30b92 0x3c26f8483003a 0x1ae201ec0010902) (w 0xa442ce864f1572 0x1adc00780f7038e 0x120401e82c9003e 0x15a201ec483003a))) (q (q (w 0x7b400981ab00ae 0x1c1c2bb826103d2 0x216c05585a30b4e 0x11e432b886b02fe) (w 0x19a435c877b0492 0x7422d8001038e 0x25c2009c4810906 0x106359803f8002)) (q (w 0x4e00f86b70026 0x16a022c03d108d 0x1260be81c714ae 0x124419843d0155) (w 0x139c24782c70a8a 0x27ec12f86b90492 0x11407b800f02fa 0x4e00e84830026))))) (q (q (q (q (w 0x4c00ec5970d79 0x1a8c00f86b7007a 0x44c1c6800a8027 0x413182dd0eaa) (w 0x1ecc16082e4807b 0x1400f86b70d7a 0x113435c82490002 0x120c007848104c6)) (q (w 0x113401e80010026 0x3e000801304c6 0x2fc1c740138d5e 0x188c1ec83730462) (w 0x1484386850a808b 0x275424882c30be6 0x117c062844b1036 0x1261ec817f06c2))) (q (q (w 0x4844bf8209018d 0x16b42ae870d110a 0x5f42fe85f30fb2 0x28242e8876c8097) (w 0x21a43ec801512e6 0x28d409980ef01e6 0x1db200ac3db02fa 0x15742d585fd12e6)) (q (w 0x560be80150ab6 0x6344f083f30015 0x1ae2027c00101ae 0x71c0ff40558902) (w 0x60445840578592 0x15c35b405b81ae 0x120c12482e90b46 0x15e02a801f0592)))) (q (q (q (w 0x16e000805b07f9 0x15e35d80570ef1 0x9e25a843b004d 0xd642d287570089) (w 0x11601785f905d6 0x169420987e509e9 0x20cc278802f0436 0x18c13682af0e86)) (q (w 0x7a410e81ec805f 0x8642d1857305d2 0x1adc0e387bd0216 0x17635880010492) (w 0xbc12480490cad 0x174022868111ca 0x92427980270d7a 0x116c35b83d91036))) (q (q (w 0x120c3348001003e 0x9e009805500ae 0x5dc082805b0d01 0x1aec31186b10cd2) (w 0x1c2017c0270026 0x4f447c86f1152a 0x41428e810b086e 0x1160b884b50876)) (q (w 0x6ec03480e105f5 0x12600080d7026e 0x12400587330285 0xa8c157816500fe) (w 0x406b806304da 0xe0c35e86570d02 0x15424180450d62 0x13cc013817f02ee)))))) (q (q (q (q (q (w 0x1a8c3348013005e 0xcc2638776804f 0x482017c1c70492 0x155c1568987110a) (w 0x1160be85a50b2a 0x16dc02c80eb0a55 0x2a417a816f0b62 0xf0c1ba897f0172)) (q (w 0x108402287570e1a 0x58c4b9844b06b2 0xf640f0881b0096 0x5f401781c70492) (w 0xbc35786bd0b3e 0x1540be845b0906 0x7c35b800f004e 0x413f40278d46))) (q (q (w 0x126000827c808b 0x392025c0010505 0x406940578002 0x16e00080da80b3) (w 0x69a02ec00101cd 0x4131405f8002 0x19e00082b480c7 0x95a034c0010571)) (q (w 0x41a0406b8002 0x1be00082ae80db 0xc5a038c0010685 0x41a440778002) (w 0x1fe000835280f7 0xac2040c00106ad 0x41af40838002 0x22e000836e8113)))) (q (q (q (w 0x234a046c0010141 0x400340918002 0x25e000834c800f 0xe6204cc0010709) (w 0x41cd409b8002 0x28600083f0813f 0xfe2053c00107ed 0x416640a98002)) (q (w 0x2b6000833a8157 0x1072057c0010809 0x421640b38002 0x2e600088e4816f) (w 0x114205ec0010f85 0x411c40bf8002 0x31600084688187 0x11f2063c00108d5))) (q (q (w 0x423c40d18002 0x35e00080d681a7 0xb206cc0010ef5 0x4223402d8002) (w 0x37600081b881b7 0x11a071c00105c9 0x40d840478002 0x16000800481cb)) (q (w 0xe02073c0010359 0x41cb40e98002 0x32e00080ca81d7 0x7c2077c001090d) (w 0x411f40f18002 0x38600080e081e7 0x114a07ac001023d 0x403c40f98002))))) (q (q (q (q (w 0x6000822e80f3 0x146c013c0270d65 0xfc01340fd8d72 0x8ac0978b02807f) (w 0x71c24f802f0066 0x120c07e86b70592 0x1ba017c01f007e 0x1af2015c0750056)) (q (w 0x1454013402f805e 0x29aa013c6a3005e 0x9c03180a7068a 0xce028851c805f) (w 0x9c03582d301b9 0x248c04d8b3e807f 0xca028c027001e 0x77c01f80510902))) (q (q (w 0x1ac03680bf0112 0x9c241847b023a 0x77c04d89228067 0x2fc01fc089167e) (w 0x3c08e806d00d6 0x146013848308f6 0x3ac017844f0099 0x11ec03180a70206)) (q (w 0x240198051004e 0x263588483004e 0x1ac14d803f00d9 0x120c23d8063001e) (w 0x27c145400f804e 0x24c045402f80ee 0x3e00780ed13de 0x2400980d50081)))) (q (q (q (w 0x3a019c027000a 0x18c019800f8246 0x9c2418249000a 0x1ec35e403380aa) (w 0xba01fc033004e 0x1d6c01e82dd0232 0x11ec03182850cf2 0x4c01d80270906)) (q (w 0x3c01f80330012 0x18c00280550492 0x1ad4004c483004e 0x1740728044801f) (w 0x2c02c806c8027 0x18c07a80131306 0x2c072804a804f 0xce05b80bd005f))) (q (q (w 0x237a017c0db005d 0x36c038806d01ca 0x2cfc035403b81ea 0xfe4598680807b) (w 0x106281820f0a39 0x127c24e80ed05a1 0x6c35b86810592 0x136c00f86690d46)) (q (w 0x1ac40568019001e 0x9e02086b1004e 0x184a022c0d7008d 0x15f42dc830b033e) (w 0x25641e583d70566 0xcda023c2c902fa 0x1f402981d70622 0x554206811b0306)))))))) (q (q (q (q (q (q (w 0x1abc32b8065008e 0xf7c0df829902fa 0x19a416486b9093e 0x19c055802f008a) (w 0x140c013800f0076 0x1a8c02086b1041e 0x7c35b86b10076 0x195c08588ae8077)) (q (w 0x43c23a861d060e 0x16c5224045893e 0x41416480450016 0x2022c6b10196) (w 0x11435180f1167e 0x1ac410786b90cd2 0x11600f86b70082 0x5616482990029))) (q (q (w 0x1a8c078811d0079 0x7942088417002a 0x1adc0608681093e 0x1ae409186af04ce) (w 0x11400f820f02fa 0xec02086b1004e 0x54405940158d66 0x25c0118669027e)) (q (w 0x5402b80d10042 0x1a8a010c00906fa 0x6400b86bb016a 0x8434080970cd2) (w 0x1f7a00bc009002a 0x66164877513ae 0x64351811100d9 0x13c32b824702fe)))) (q (q (q (w 0x2b640ef401981ae 0x1cbc05f82c10dea 0x18d4088800101d6 0x1a0405a84f90d46) (w 0x1aec26f83d90032 0x25c3348517020a 0x7c35b86b90d5e 0x1acc0048017002a)) (q (w 0x425a824a8003 0x63588009002a 0x74c0ea80830065 0x5e07c80e8802b) (w 0x18c00a80f10579 0x41c186ae802b 0x1a8c002878a8033 0x1abc010c3d9082a))) (q (q (w 0xdc407689da8047 0x9e1d3807f0276 0x204427882c51625 0x105404180b10436) (w 0x219c35d403382fa 0x29429380328077 0x105435b86810dfe 0x1240de800d02fa)) (q (w 0x18c00f80710102 0xdc000400d8012 0x227406280268067 0x14063876901d2) (w 0x36400386a300c6 0x105401986690012 0x1e01d801b0002 0xfa013c4710d45))))) (q (q (q (q (w 0x195a019c4df082a 0xa5c113822d060a 0xa401280cd0582 0x1b40de80ed065a) (w 0x15c05080990102 0x5f401380630066 0x6c0008415000e 0x1e004803b09be)) (q (w 0x27435783830041 0x94a003c0070002 0x37c569402189b2 0x10540be80f70e3a) (w 0x9616480070002 0x19a406c80d30cad 0x420a849f0192 0x960128205000e))) (q (q (w 0x5e33480170d45 0x5c013c0090495 0x543514017896a 0xb9a00ac0250d76) (w 0x17424f80e30582 0x924351800d0d6e 0x1aec056817d002a 0x420a8025002e)) (q (w 0x252006c01f000e 0x7c00786b7082a 0x1e0008007001a 0x36003809d0001) (w 0x401180070031 0x6359800d000e 0x1e09e88f9068d 0x2006c2330001)))) (q (q (q (w 0xc4000c6b90a36 0x3400f86b70592 0xc200ac00f0d46 0x243c0df82970582) (w 0x54031849f15ae 0x2435a800d0002 0x82000c01f0d6e 0x3600480af01de)) (q (w 0x56209835b08c9 0x169444f82a50ba5 0x125c04782430b5e 0x5f405d877f0b8a) (w 0x3dc01c8015058e 0x244453401582fa 0xa00bc0bd0016 0x1af2001c06305b6))) (q (q (w 0x7d403440198002 0xa5c02182d501ce 0x26400b81d50536 0x4e00180630026) (w 0x5e4b985330be5 0x1abc010c0d90275 0x143c1d084b28047 0x5740488201005a)) (q (w 0x3640c0873302b6 0x3640068511027e 0x6428a820f003e 0x25744c4400d8042) (w 0x18fc3d487670ebe 0x13f417886350c76 0x20c435983e5072a 0x16c00580350172)))))) (q (q (q (q (q (w 0x28c0078457020a 0x145435885110d76 0x5c40048019041e 0x414003813b0d6e) (w 0x1e011801f0d62 0x28c31d87670461 0x195c0c3813509fa 0xf6435c883108be)) (q (w 0x1c35980090c46 0x6428a820f0046 0x3600686ae800f 0x34a010c10b000d) (w 0x117c399865700b6 0x83c1ec86b91062 0x8435980850012 0x6428a8007001a))) (q (q (w 0x1adc06186b8800f 0x1a006c0090d6a 0x3843d840078196 0x8623382531342) (w 0x62003c0070cd1 0xdf401040238b3e 0x86004801f051a 0x8402e87bd0fc5)) (q (w 0x86000843b09e6 0x227c445801100c1 0x9c42be80870a86 0x3ec273825f002a) (w 0x8435881b301ee 0x1adc35a883102fa 0x1ae400386a3003e 0x240118019041e)))) (q (q (q (w 0x4635780190b2e 0x2584005802b005d 0x2340c1806500f2 0x20c422f86570f7a) (w 0x4401183d90876 0x400d8019041e 0x139c257400b8012 0x3dc07d80cf10ee)) (q (w 0x1adc358845706e6 0x2c007848b002e 0x441ec817d003e 0x2e00d80070046) (w 0x48c34080c10315 0x1c00d800b0002 0x1a8c011801107b2 0x3ca000c001003a))) (q (q (w 0xc03780690152 0x4c35740038002 0x400f84590032 0x152403940078012) (w 0x27e4350820b00be 0x158c3018621029e 0x18ec31e82ef05e2 0x28c27e83950c82)) (q (w 0x1adc00688310d02 0xc28f86bb0d6a 0x1c1c480190a22 0x18c00f801b096a) (w 0x60048001000a 0x600085970031 0x2001c3910031 0x184b5004e))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2734702 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1066 85),Z2368,Z3776⟩,⟨(R u79 Z335 79),(R Z1339 u122 122),(R u124 (R u116 Z2684 116) 124),(R (R Z3949 u36 36) u100 100)⟩,⟨(R u79 Z539 79),Z1765,(R Z3209 u122 122),(R u79 Z539 79)⟩,⟨(R u79 Z804 79),(R u121 Z2100 121),Z3521,(R u79 Z804 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1133 21),(R Z2408 u15 15),Z3829⟩,⟨Z455,Z1447,Z2812,Z4049⟩,⟨Z562,(R u101 Z1895 101),Z3318,Z562⟩,⟨Z900,(R (R Z2166 u108 108) u122 122),Z3613,Z900⟩⟩,⟨⟨(R u1 Z104 1),Z1195,Z2450,Z3879⟩,⟨Z478,Z1553,(R (R Z2885 u52 52) u64 64),Z4115⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1960 37),Z3351,(R (R Z644 u5 5) u15 15)⟩,⟨Z941,(R u37 Z2281 37),Z3661,Z941⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1251 57),(R (R Z2563 u52 52) u58 58),Z3917⟩,⟨Z502,(R Z1601 u96 96),(R u57 Z3111 57),Z4141⟩,⟨(R u79 Z761 79),Z2031,Z3452,(R u79 Z761 79)⟩,⟨Z989,Z2345,Z3721,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),Z2374,Z3783⟩,⟨Z400,Z1358,Z2753,Z3954⟩,⟨(R u79 Z544 79),Z1785,(R (R Z3234 u59 59) u64 64),(R u79 Z544 79)⟩,⟨(R u79 Z810 79),Z2117,Z3564,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),(R u79 Z2415 79),Z3833⟩,⟨Z463,(R u85 Z1482 85),Z2816,Z4058⟩,⟨Z570,(R u37 Z1907 37),Z3322,Z570⟩,⟨(R Z906 u17 17),Z2170,Z3617,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1200 32),(R (R Z2460 u44 44) u64 64),Z3883⟩,⟨Z486,(R u32 Z1560 32),(R u57 Z2926 57),Z4122⟩,⟨(R Z669 u69 69),(R u37 Z1972 37),Z3375,(R Z669 u69 69)⟩,⟨Z946,Z2325,Z3668,Z946⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2586,(R (R Z3928 u36 36) u100 100)⟩,⟨Z506,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z3132 121),Z4152⟩,⟨(R u79 Z773 79),Z2052,Z3495,(R u79 Z773 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2350,Z3746,(R (R Z1011 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),Z2385,Z3789⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),Z2767,Z4018⟩,⟨Z548,Z1809,(R u128 (R u124 Z3291 124) 128),Z548⟩,⟨Z818,(R (R Z2140 u44 44) u58 58),Z3570,Z818⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),(R u79 Z2424 79),Z3866⟩,⟨Z470,Z1533,Z2852,(R (R Z4104 u36 36) u100 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1911 37),Z3327,(R (R Z590 u28 28) u44 44)⟩,⟨Z923,(R (R Z2194 u44 44) u59 59),Z3632,Z923⟩⟩,⟨⟨(R u65 Z130 65),Z1220,(R u128 Z2475 128),Z3895⟩,⟨Z492,(R Z1579 u15 15),(R u121 Z2940 121),Z4126⟩,⟨Z713,(R u101 Z1996 101),Z3428,Z713⟩,⟨(R Z959 u17 17),Z2333,Z3708,(R Z959 u17 17)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2616 u52 52) u59 59),Z3932⟩,⟨Z516,Z1732,(R Z3155 u117 117),Z516⟩,⟨Z777,Z2064,Z3506,Z777⟩,⟨(R u116 Z1025 116),Z2355,Z3758,(R u116 Z1025 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,Z2394,Z3823⟩,⟨(R u65 Z434 65),(R (R Z1390 u92 92) u123 123),(R Z2776 u53 53),Z4030⟩,⟨(R u79 Z555 79),(R (R Z1814 u97 97) u100 100),(R u128 (R u124 Z3302 124) 128),(R u79 Z555 79)⟩,⟨Z896,Z2148,Z3577,Z896⟩⟩,⟨⟨(R u1 Z91 1),Z1189,(R u79 Z2428 79),Z3875⟩,⟨Z474,Z1545,Z2869,(R (R Z4110 u36 36) u100 100)⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 Z1936 101),Z3334,(R (R Z614 u92 92) u108 108)⟩,⟨Z927,(R (R Z2220 u108 108) u123 123),Z3644,Z927⟩⟩,⟨⟨Z149,(R u57 Z1239 57),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3907⟩,⟨Z498,(R u79 Z1596 79),(R u121 Z2944 121),Z4134⟩,⟨Z723,Z2019,Z3434,Z723⟩,⟨Z980,Z2341,Z3715,Z980⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2646 u123 123),Z3939⟩,⟨Z528,Z1756,(R (R (R Z3181 u30 30) u58 58) u64 64),Z528⟩,⟨(R u32 Z794 32),(R u57 Z2076 57),Z3512,(R u32 Z794 32)⟩,⟨(R u21 Z1046 21),Z2362,Z3762,(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2370,Z3778⟩,⟨Z336,(R (R Z1340 u92 92) u122 122),(R u124 (R u116 Z2688 116) 124),Z3950⟩,⟨Z541,Z1782,Z3211,Z541⟩,⟨(R u79 Z805 79),(R u121 Z2102 121),Z3524,(R u79 Z805 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1140 21),Z2409,Z3830⟩,⟨Z459,(R u21 Z1461 21),Z2813,(R (R Z4053 u36 36) u100 100)⟩,⟨Z565,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3319,Z565⟩,⟨Z901,(R (R Z2167 u108 108) u122 122),Z3614,Z901⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1196 32),(R (R Z2456 u44 44) u64 64),Z3880⟩,⟨Z479,(R u32 Z1554 32),(R u57 Z2923 57),Z4116⟩,⟨(R u79 Z645 79),(R u37 Z1961 37),Z3352,(R u79 Z645 79)⟩,⟨Z943,(R u37 Z2287 37),Z3663,Z943⟩⟩,⟨⟨Z172,(R u121 Z1265 121),(R (R Z2565 u52 52) u58 58),Z3918⟩,⟨Z503,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u57 Z3112 57),Z4144⟩,⟨(R u79 Z770 79),(R Z2034 u36 36),Z3458,(R u79 Z770 79)⟩,⟨Z990,Z2346,Z3722,Z990⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1082 21),Z2379,Z3784⟩,⟨Z401,(R (R Z1363 u28 28) u59 59),Z2764,Z3957⟩,⟨(R u79 Z545 79),(R (R Z1787 u33 33) u36 36),(R (R Z3236 u59 59) u64 64),(R u79 Z545 79)⟩,⟨(R u79 Z812 79),Z2124,Z3566,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u79 Z2417 79),Z3835⟩,⟨Z465,(R u85 Z1487 85),Z2823,Z4061⟩,⟨Z576,(R u37 Z1908 37),Z3323,Z576⟩,⟨(R Z908 u17 17),Z2188,Z3618,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1202 32),(R (R Z2461 u44 44) u64 64),Z3884⟩,⟨Z488,(R u32 Z1562 32),(R u57 Z2927 57),Z4123⟩,⟨Z671,(R u101 Z1985 101),Z3412,Z671⟩,⟨Z954,Z2329,Z3670,Z954⟩⟩,⟨⟨Z179,(R u121 Z1277 121),Z2594,Z3929⟩,⟨Z507,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u121 Z3137 121),Z4153⟩,⟨(R u79 Z774 79),Z2057,Z3496,(R u79 Z774 79)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2351,Z3747,(R (R Z1013 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1107 85),Z2387,Z3792⟩,⟨Z405,Z1381,Z2768,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u79 Z550 79),Z1810,(R u128 (R u124 Z3295 124) 128),(R u79 Z550 79)⟩,⟨Z821,(R (R Z2141 u44 44) u58 58),Z3572,Z821⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2425,Z3868⟩,⟨Z471,Z1536,(R Z2855 u117 117),(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1913 37),Z3328,(R (R Z591 u28 28) u44 44)⟩,⟨Z924,(R (R Z2195 u44 44) u59 59),Z3635,Z924⟩⟩,⟨⟨Z139,Z1224,(R u128 Z2477 128),Z3896⟩,⟨Z495,(R u79 Z1591 79),(R u121 Z2941 121),Z4129⟩,⟨Z718,(R u101 Z1997 101),Z3430,Z718⟩,⟨Z967,Z2335,Z3710,Z967⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2618 u52 52) u59 59),Z3933⟩,⟨Z520,(R (R Z1734 u33 33) u36 36),Z3158,Z520⟩,⟨(R u32 Z789 32),(R u57 Z2067 57),Z3508,(R u32 Z789 32)⟩,⟨(R u116 Z1031 116),Z2356,Z3759,(R u116 Z1031 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,Z2399,Z3824⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),Z2799,Z4033⟩,⟨(R u79 Z556 79),(R u37 Z1875 37),(R u128 (R u124 Z3307 124) 128),(R u79 Z556 79)⟩,⟨Z897,Z2152,Z3578,Z897⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1190 32),Z2435,Z3876⟩,⟨Z475,Z1546,(R (R Z2880 u52 52) u64 64),(R (R Z4112 u36 36) u100 100)⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 Z1937 101),Z3337,(R (R Z615 u92 92) u108 108)⟩,⟨Z929,(R (R Z2221 u108 108) u123 123),Z3645,Z929⟩⟩,⟨⟨Z155,(R u57 Z1242 57),Z2541,Z3909⟩,⟨Z499,Z1597,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4137⟩,⟨(R u79 Z756 79),Z2020,Z3437,(R u79 Z756 79)⟩,⟨Z982,Z2342,Z3716,Z982⟩⟩,⟨⟨Z288,(R (R Z1336 u92 92) u122 122),(R u124 (R u116 Z2675 116) 124),Z3943⟩,⟨Z532,Z1757,(R (R Z3183 u30 30) u58 58),Z532⟩,⟨Z795,(R u57 Z2080 57),Z3515,Z795⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2365,Z3763,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,Z2372,Z3780⟩,⟨(R u79 Z344 79),Z1341,(R u124 (R u116 Z2691 116) 124),Z3952⟩,⟨Z542,Z1783,(R (R Z3232 u59 59) u64 64),Z542⟩,⟨(R u79 Z807 79),(R u121 Z2106 121),Z3525,(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R u79 Z2412 79),Z3831⟩,⟨Z460,(R u85 Z1475 85),Z2814,Z4054⟩,⟨Z566,Z1905,Z3320,Z566⟩,⟨Z903,(R Z2168 u122 122),Z3615,Z903⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1197 32),(R (R Z2458 u44 44) u64 64),Z3881⟩,⟨Z480,(R u32 Z1557 32),(R u57 Z2924 57),Z4117⟩,⟨(R u79 Z647 79),(R u37 Z1969 37),Z3353,(R u79 Z647 79)⟩,⟨Z944,(R u101 Z2310 101),Z3665,Z944⟩⟩,⟨⟨Z173,(R u121 Z1268 121),(R (R Z2567 u52 52) u58 58),Z3923⟩,⟨Z504,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u57 Z3117 57),Z4147⟩,⟨(R u79 Z771 79),Z2046,Z3488,(R u79 Z771 79)⟩,⟨Z995,Z2348,Z3724,Z995⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),Z2382,Z3786⟩,⟨Z402,(R (R Z1364 u28 28) u59 59),Z2765,Z3959⟩,⟨Z546,(R (R Z1788 u33 33) u36 36),(R u128 Z3247 128),Z546⟩,⟨Z814,Z2135,Z3568,Z814⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2420,Z3854⟩,⟨Z466,Z1496,Z2824,Z4064⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1909 37),Z3325,(R (R Z588 u28 28) u44 44)⟩,⟨Z920,(R (R Z2191 u44 44) u59 59),Z3619,Z920⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R u128 Z2464 128),Z3885⟩,⟨Z489,Z1566,(R u57 Z2928 57),Z4124⟩,⟨(R Z694 u30 30),(R u101 Z1988 101),Z3424,(R Z694 u30 30)⟩,⟨Z956,Z2330,Z3690,Z956⟩⟩,⟨⟨Z181,Z1288,Z2613,Z3930⟩,⟨Z512,Z1712,(R u121 Z3138 121),Z4164⟩,⟨(R u79 Z775 79),(R Z2058 u100 100),Z3501,(R u79 Z775 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2352,Z3752,(R (R Z1014 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),Z2388,Z3816⟩,⟨(R u1 Z408 1),Z1384,Z2770,Z4024⟩,⟨(R u79 Z551 79),Z1811,(R u128 (R u124 Z3296 124) 128),(R u79 Z551 79)⟩,⟨Z883,(R Z2142 u58 58),Z3574,Z883⟩⟩,⟨⟨Z88,(R u85 Z1171 85),(R u79 Z2426 79),Z3873⟩,⟨Z472,Z1543,Z2859,(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z612 u92 92),(R u101 Z1934 101),Z3331,(R Z612 u92 92)⟩,⟨Z925,(R (R Z2217 u108 108) u123 123),Z3639,Z925⟩⟩,⟨⟨Z141,(R Z1230 u96 96),(R Z2483 u108 108),Z3902⟩,⟨Z496,Z1592,(R u121 Z2942 121),Z4132⟩,⟨Z719,(R u101 Z2000 101),Z3432,Z719⟩,⟨Z970,Z2339,Z3712,Z970⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3936⟩,⟨Z521,(R (R Z1735 u33 33) u36 36),(R (R Z3179 u58 58) u64 64),Z521⟩,⟨Z790,(R u57 Z2070 57),Z3509,Z790⟩,⟨(R Z1036 u92 92),Z2359,Z3760,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R Z2404 u15 15),Z3826⟩,⟨(R u65 Z446 65),(R (R Z1392 u92 92) u123 123),Z2806,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u128 (R Z3314 u96 96) 128),(R u79 Z557 79)⟩,⟨Z898,Z2161,Z3579,Z898⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1191 32),Z2437,Z3877⟩,⟨Z476,(R Z1548 u96 96),(R (R Z2881 u52 52) u64 64),(R (R Z4113 u36 36) u100 100)⟩,⟨(R (R Z616 u92 92) u108 108),Z1958,Z3339,(R (R Z616 u92 92) u108 108)⟩,⟨(R Z932 u81 81),(R Z2222 u123 123),Z3649,(R Z932 u81 81)⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2560,Z3910⟩,⟨Z500,(R u79 Z1598 79),Z3105,Z4139⟩,⟨(R u79 Z757 79),Z2025,Z3439,(R u79 Z757 79)⟩,⟨(R Z983 u81 81),Z2343,Z3718,(R Z983 u81 81)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1337 u92 92) u122 122),(R u124 (R u116 Z2678 116) 124),Z3944⟩,⟨(R Z533 u15 15),Z1758,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z533 u15 15)⟩,⟨(R u32 Z796 32),(R u121 Z2093 121),Z3517,(R u32 Z796 32)⟩,⟨(R u85 Z1060 85),Z2366,Z3764,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),Z2373,Z3782⟩,⟨(R Z349 u69 69),Z1352,(R u116 (R Z2696 u100 100) 116),Z3953⟩,⟨(R u79 Z543 79),Z1784,(R (R Z3233 u59 59) u64 64),(R u79 Z543 79)⟩,⟨(R u79 Z808 79),(R Z2112 u97 97),Z3563,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2413,Z3832⟩,⟨Z462,(R u85 Z1481 85),Z2815,Z4056⟩,⟨Z567,(R u37 Z1906 37),Z3321,Z567⟩,⟨(R Z904 u17 17),(R (R Z2169 u108 108) u122 122),Z3616,(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1199 32),(R Z2459 u64 64),Z3882⟩,⟨Z481,(R u32 Z1558 32),(R u57 Z2925 57),Z4120⟩,⟨(R u79 Z648 79),(R u37 Z1970 37),Z3357,(R u79 Z648 79)⟩,⟨Z945,(R u101 Z2316 101),Z3666,Z945⟩⟩,⟨⟨Z175,(R u121 Z1271 121),(R u116 Z2583 116),Z3924⟩,⟨Z505,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u57 Z3118 57),Z4150⟩,⟨(R u79 Z772 79),Z2047,Z3491,(R u79 Z772 79)⟩,⟨(R Z1010 u28 28),Z2349,Z3742,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1103 85),Z2383,Z3787⟩,⟨Z403,(R (R Z1365 u28 28) u59 59),Z2766,Z3960⟩,⟨Z547,Z1808,(R Z3263 u123 123),Z547⟩,⟨Z816,(R (R Z2138 u44 44) u58 58),Z3569,Z816⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u79 Z2421 79),Z3861⟩,⟨Z469,Z1532,(R Z2829 u53 53),(R (R Z4103 u36 36) u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1910 37),Z3326,(R (R Z589 u28 28) u44 44)⟩,⟨Z921,(R (R Z2193 u44 44) u59 59),Z3620,Z921⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u128 Z2471 128),Z3886⟩,⟨Z491,Z1571,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4125⟩,⟨(R Z697 u30 30),(R u101 Z1995 101),Z3427,(R Z697 u30 30)⟩,⟨(R Z957 u17 17),Z2332,Z3707,(R Z957 u17 17)⟩⟩,⟨⟨Z184,Z1296,(R (R Z2615 u52 52) u59 59),Z3931⟩,⟨Z515,Z1729,(R u121 Z3144 121),Z515⟩,⟨(R u79 Z776 79),(R Z2060 u100 100),Z3505,(R u79 Z776 79)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2354,Z3756,(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1109 85),Z2390,Z3820⟩,⟨(R u1 Z421 1),(R (R Z1389 u92 92) u123 123),Z2771,Z4026⟩,⟨Z554,(R (R Z1813 u97 97) u100 100),(R u128 (R u124 Z3301 124) 128),Z554⟩,⟨Z894,(R (R Z2143 u44 44) u58 58),Z3575,Z894⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1187 32),(R u79 Z2427 79),Z3874⟩,⟨Z473,Z1544,Z2863,(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z613 u108 108),(R u101 Z1935 101),Z3333,(R Z613 u108 108)⟩,⟨Z926,(R (R Z2219 u108 108) u123 123),Z3641,Z926⟩⟩,⟨⟨Z147,Z1235,(R u57 Z2490 57),(R (R Z3906 u36 36) u100 100)⟩,⟨Z497,(R u79 Z1595 79),(R u121 Z2943 121),Z4133⟩,⟨Z720,Z2009,Z3433,Z720⟩,⟨Z971,Z2340,Z3713,Z971⟩⟩,⟨⟨Z285,(R (R Z1313 u30 30) u58 58),(R u116 Z2630 116),Z3938⟩,⟨Z522,Z1755,(R (R (R Z3180 u30 30) u58 58) u64 64),Z522⟩,⟨(R u32 Z793 32),(R u57 Z2074 57),Z3510,(R u32 Z793 32)⟩,⟨(R u21 Z1044 21),Z2361,Z3761,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1131 21),(R Z2406 u15 15),Z3827⟩,⟨(R u65 Z447 65),(R Z1393 u123 123),Z2811,Z4041⟩,⟨Z558,(R u101 Z1889 101),Z3317,Z558⟩,⟨Z899,(R (R Z2164 u108 108) u122 122),Z3608,Z899⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1193 32),Z2439,Z3878⟩,⟨Z477,(R Z1550 u96 96),(R (R Z2884 u52 52) u64 64),Z4114⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1959 37),Z3341,(R (R Z617 u92 92) u108 108)⟩,⟨Z936,(R u37 Z2278 37),Z3651,Z936⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1248 57),(R (R Z2562 u52 52) u58 58),Z3914⟩,⟨Z501,(R u79 Z1599 79),(R u57 Z3106 57),Z4140⟩,⟨(R u79 Z760 79),Z2026,Z3446,(R u79 Z760 79)⟩,⟨(R Z985 u81 81),Z2344,Z3719,(R Z985 u81 81)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1338 u92 92) u122 122),(R u124 (R u116 Z2682 116) 124),Z3945⟩,⟨(R Z538 u15 15),(R (R Z1761 u97 97) u100 100),(R u128 Z3200 128),(R Z538 u15 15)⟩,⟨(R u32 Z797 32),(R u121 Z2096 121),Z3519,(R u32 Z797 32)⟩,⟨(R u85 Z1062 85),Z2367,Z3775,(R u85 Z1062 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
