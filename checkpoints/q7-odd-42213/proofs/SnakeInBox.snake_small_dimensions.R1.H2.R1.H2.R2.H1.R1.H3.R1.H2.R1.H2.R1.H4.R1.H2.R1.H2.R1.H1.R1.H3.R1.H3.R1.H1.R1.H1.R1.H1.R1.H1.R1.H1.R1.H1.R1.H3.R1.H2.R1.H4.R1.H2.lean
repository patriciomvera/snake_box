import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 155655) (lf 11363464596172608782372) (lf 123709890928797) (lf 3440955)) (node (lf 14295670933) (lf 12819226783) (lf 56631493189671) (lf 3359079)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 202317387923504) (lf 117658213859356)) (node (lf 128655344124076) (lf 1008921229322190992) (lf 3326211) (lf 136351656640566))) (node (node (lf 1122313) (lf 1396149973103861798) (lf 6376087583) (lf 3342663)) (node (lf 10404369013426501148690) (lf 46734412161093) (lf 128108608659625) (lf 3506547)) (node (lf 56628540203047) (lf 6241755205) (lf 1859763) (lf 125354929586206)) (node (lf 7449485359) (lf 1531270608053633044) (lf 3490077) (lf 136352864600136))) (node (node (lf 1207006484530167821) (lf 11584834534455804051482) (lf 53332689952801) (lf 3424597)) (node (lf 85837127537679366701088780) (lf 56630151028807) (lf 1941739) (lf 3506557)) (node (lf 31339370061863) (lf 6375989319) (lf 3080313) (lf 98967321215016)) (node (lf 3288719401) (lf 1540282755446358086) (lf 3375401) (lf 15033262176))) (node (node (lf 936845489248256136) (lf 12685058221) (lf 1876069) (lf 3408225)) (node (lf 18144022470673) (lf 1646665) (lf 909415) (lf 109960827043856)) (node (lf 792726454291169416) (lf 6510223439) (lf 208914457788476) (lf 117659824472116)) (node (lf 3557187603) (lf 6510321755) (lf 3391797) (lf 3557187603)))) (node (node (node (lf 1351817) (lf 11363464596172608667668) (lf 1008927827197329564) (lf 3326269)) (node (lf 14295670933) (lf 17248542897) (lf 1612345298024710182) (lf 3506535)) (node (lf 15369314469) (lf 12175328519692063703106) (lf 203416228479026) (lf 10469859356)) (node (lf 4094009381) (lf 5704933395) (lf 3482023) (lf 15033172035))) (node (node (lf 1187977) (lf 16577454263) (lf 105784551419033653416149022) (lf 3457353)) (node (lf 119857371906203) (lf 11953868503918762827842) (lf 136904835899593) (lf 3424633)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 16712114389) (lf 136350046027806)) (node (lf 4228243471) (lf 1098999269653364932) (lf 3211553) (lf 126458065109076))) (node (node (lf 11611119757) (lf 12550824091) (lf 12986944728738600452128) (lf 3359063)) (node (lf 121508719730837) (lf 56630687948871) (lf 1941613) (lf 3408255)) (node (lf 31339370061833) (lf 100949364644900102929432590) (lf 25233924152) (lf 116559507521576)) (node (lf 3288702993) (lf 6376104027) (lf 3522857) (lf 15301697636))) (node (node (lf 1220629) (lf 1564735) (lf 1603340847750594628) (lf 3514795)) (node (lf 1297054836638056464) (lf 44535120437257) (lf 7449927759) (lf 125353990062096)) (node (lf 1044931881915941000) (lf 6510223433) (lf 25636487230) (lf 12080472116)) (node (lf 92484965266054652776169490) (lf 6510321749) (lf 3522869) (lf 92484965266054652776169490)))) (node (node (node (lf 1613965) (lf 1098981675319574676) (lf 1826911) (lf 3547567)) (node (lf 14429905055) (lf 140750240579760) (lf 9076870068535266394310) (lf 3408241)) (node (lf 15369412773) (lf 1794255) (lf 2007251) (lf 92369580261406)) (node (lf 12685025453) (lf 14698586323) (lf 3178761) (lf 16643981379))) (node (node (lf 1646729) (lf 66524279136297) (lf 123710025162911) (lf 3195211)) (node (lf 18143888236565) (lf 13758963909) (lf 1117020816129425608) (lf 3539321)) (node (lf 127005875364007) (lf 15906480325) (lf 16443416757) (lf 13422362659)) (node (lf 12819243183) (lf 9003002017000365523092) (lf 3227941) (lf 123159664394326))) (node (node (lf 113811198828687) (lf 4094124061) (lf 123709958095056) (lf 3490135)) (node (lf 990895282651873420) (lf 98531217821735768159698950) (lf 893005) (lf 3539327)) (node (lf 10920724715757726105608) (lf 14966972615) (lf 140754200477940) (lf 126455112319016)) (node (lf 11879702673) (lf 14967087323) (lf 3309867) (lf 15772467302))) (node (node (lf 46732801187861) (lf 4228309039) (lf 128108474179749) (lf 3309923)) (node (lf 811043) (lf 1477224663142154248) (lf 131407344681134) (lf 86871887822876)) (node (lf 876603) (lf 101553310987325458780586000) (lf 17249009888) (lf 109963377180726)) (node (lf 1482805) (lf 6241820749) (lf 3473719) (lf 1482805)))) (node (node (node (lf 882795696851353736) (lf 34638441930791) (lf 53332690001951) (lf 3342661)) (node (lf 1269787) (lf 581699) (lf 9076870068535266164902) (lf 3539313)) (node (lf 56628003282983) (lf 1679437) (lf 2023635) (lf 109961766567966)) (node (lf 15906218125) (lf 51132995624981) (lf 3227925) (lf 125357748158536))) (node (node (lf 13490266249) (lf 4228358203) (lf 1004422578034032798) (lf 3359055)) (node (lf 33537319477269) (lf 125908377247941) (lf 1925227) (lf 3391869)) (node (lf 1384489) (lf 1695823) (lf 16577781975) (lf 15301640227)) (node (lf 16040583343) (lf 1540282755446358086) (lf 3211559) (lf 15772336214))) (node (node (lf 114910844559497) (lf 4094009373) (lf 1859683) (lf 3178845)) (node (lf 10551960982613844549658) (lf 127008023109831) (lf 7315693613) (lf 92368640737296)) (node (lf 97318121824393) (lf 8781650092566125265038) (lf 7315628093) (lf 100067638165556)) (node (lf 797232803100295312) (lf 14698569883) (lf 3277107) (lf 797232803100295312))) (node (node (lf 12147990677) (lf 12819325111) (lf 9003056068993060733092) (lf 3424613)) (node (lf 55528894308389) (lf 1044949476249747652) (lf 202317522370640) (lf 100066027552796)) (node (lf 1925293) (lf 123709085556881) (lf 3227907) (lf 125356540198966)) (node (lf 33538930286629) (lf 123709890978005) (lf 3227961) (lf 33538930286629))))) (node (node (node (node (lf 1161964990027153414) (lf 11363464596172608782356) (lf 123709890863261) (lf 3522875)) (node (lf 12147990677) (lf 860289795624386718) (lf 61029808136231) (lf 3408231)) (node (lf 11611218085) (lf 745549) (lf 811091) (lf 123155772080156)) (node (lf 3288703013) (lf 1728595) (lf 3350935) (lf 13422362691))) (node (node (lf 40134925950983) (lf 1396149973036711974) (lf 6376054863) (lf 3375433)) (node (lf 102815008792731) (lf 55530505183301) (lf 136904835915977) (lf 3252619)) (node (lf 56628003266567) (lf 7315497029) (lf 1728691) (lf 126454441230366)) (node (lf 4228243495) (lf 12544200348022960848916) (lf 3522845) (lf 117661971955796))) (node (node (lf 10537279629) (lf 12819341499) (lf 1585320401457348688) (lf 3473749)) (node (lf 85837127663781805736280084) (lf 43435608825863) (lf 1958123) (lf 3539325)) (node (lf 26940786663433) (lf 7449731143) (lf 25233924152) (lf 100066832859176)) (node (lf 3288719377) (lf 14967038151) (lf 3408169) (lf 15772418144))) (node (node (lf 936845489248239752) (lf 12685058205) (lf 59930162520133) (lf 3440993)) (node (lf 53328528793629) (lf 44535120453701) (lf 7449927759) (lf 116557896908816)) (node (lf 1044931881915957412) (lf 53331750395977) (lf 208914457788476) (lf 123157382692916)) (node (lf 3959873587) (lf 6241869909) (lf 3424565) (lf 3959873587)))) (node (node (node (lf 1613961) (lf 103915996995749) (lf 1008927827197264028) (lf 3211583)) (node (lf 1499295) (lf 17248526513) (lf 1612349146650951718) (lf 3539303)) (node (lf 12148121765) (lf 1695949) (lf 2023669) (lf 15771861020)) (node (lf 7315234853) (lf 6107619411) (lf 3514795) (lf 15301640259))) (node (node (lf 11342585993) (lf 1107989974220161190) (lf 123710025195735) (lf 3490121)) (node (lf 119859250954395) (lf 11953940561512800755778) (lf 136904835899561) (lf 3449251)) (node (lf 100617059377319) (lf 14832771277) (lf 16712114357) (lf 11274616867)) (node (lf 7449600047) (lf 990909030104334484) (lf 3244321) (lf 14227955796))) (node (node (lf 13758603405) (lf 1548349) (lf 1585320401457250336) (lf 3408215)) (node (lf 846763051944411276) (lf 56630687883271) (lf 893029) (lf 3441023)) (node (lf 89462576903014139050622984) (lf 14027448519) (lf 141303956300009) (lf 117659019165736)) (node (lf 3288670225) (lf 6241869851) (lf 3162411) (lf 15772450916))) (node (node (lf 29139004465171) (lf 4228341815) (lf 1603340847750594596) (lf 3539297)) (node (lf 303139) (lf 1477224663142154308) (lf 7449927727) (lf 126453501706256)) (node (lf 385069) (lf 53331750363153) (lf 25636356158) (lf 15772057652)) (node (lf 12282405043) (lf 53332555767837) (lf 3359031) (lf 12282405043)))) (node (node (node (lf 1351829) (lf 1098977826827436180) (lf 53332690034775) (lf 3178821)) (node (lf 14362787998) (lf 17181425840) (lf 9076870068535266394278) (lf 3441009)) (node (lf 1368103) (lf 1925327) (lf 2007219) (lf 98966650126366)) (node (lf 11879686285) (lf 14698602707) (lf 3244301) (lf 116561655005256))) (node (node (lf 11342585993) (lf 66524279119913) (lf 123710025097375) (lf 3244363)) (node (lf 33537319477275) (lf 125908377215173) (lf 1049465172316979368) (lf 3187075)) (node (lf 100067236446375) (lf 15906611405) (lf 16712130791) (lf 14227767331)) (node (lf 16040468655) (lf 1098999269653250196) (lf 3260709) (lf 125358687682646))) (node (node (lf 1187857) (lf 33538661785629) (lf 140752589668572) (lf 3539287)) (node (lf 990895282651824268) (lf 118211393167559) (lf 892973) (lf 85771570872336)) (node (lf 10920724719606218145800) (lf 16040714439) (lf 136905708437736) (lf 11275165736)) (node (lf 11879686313) (lf 14832853203) (lf 3326251) (lf 136354877866086))) (node (node (lf 1243022086335799314) (lf 4228309023) (lf 9003074085041039229124) (lf 3342691)) (node (lf 1351717) (lf 1477224663142137864) (lf 7449976913) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 123709085573321) (lf 3162371) (lf 116560447045686)) (node (lf 33538661834789) (lf 6241820701) (lf 3506487) (lf 33538661834789)))) (node (node (node (lf 2617319431) (lf 11437260579666835947558) (lf 6510338127) (lf 3162439)) (node (lf 32437673631771) (lf 680003) (lf 9076870067985174806694) (lf 3359091)) (node (lf 30239321546759) (lf 5436448837) (lf 2023603) (lf 116558836432926)) (node (lf 1433647) (lf 51132995510293) (lf 3326229) (lf 126457259802696))) (node (node (lf 1155085) (lf 4094124083) (lf 1843297) (lf 3211601)) (node (lf 51129505521685) (lf 15369674949) (lf 893035) (lf 3416479)) (node (lf 26940786663461) (lf 5436465223) (lf 16577781943) (lf 15435874339)) (node (lf 8781505959783715618958) (lf 188022797295698) (lf 3227943) (lf 136353804124246))) (node (node (lf 792713258540826760) (lf 11658617006051033448476) (lf 6913040483) (lf 3211615)) (node (lf 10671579279) (lf 117661570236615) (lf 130307833233580) (lf 98965710602256)) (node (lf 128104984289447) (lf 1712209) (lf 25502253148) (lf 12080144436)) (node (lf 1466419) (lf 9224371956933029675162) (lf 3309875) (lf 1466419))) (node (node (lf 14295474325) (lf 12819325087) (lf 9003074083391570215076) (lf 3457381)) (node (lf 55528894341157) (lf 936859236700815496) (lf 202317522370608) (lf 10469531676)) (node (lf 1532079) (lf 123709085524113) (lf 3252619) (lf 126456051843126)) (node (lf 33538930286613) (lf 123709890977949) (lf 3309881) (lf 33538930286613))))) (node (node (node (node (lf 1155209) (lf 11363446580124630417428) (lf 121510330736797) (lf 3178813)) (node (lf 14295474325) (lf 12819341489) (lf 1612349146651181126) (lf 3424615)) (node (lf 12148088997) (lf 745551) (lf 811059) (lf 125354795368476)) (node (lf 4094042157) (lf 5839167571) (lf 3416479) (lf 14227767363))) (node (node (lf 40134926016521) (lf 12282388647) (lf 6376054815) (lf 3408201)) (node (lf 120407194837147) (lf 55531042054213) (lf 136904835915945) (lf 3375481)) (node (lf 56628540137479) (lf 7315628109) (lf 9224480056518695862450) (lf 10604077086)) (node (lf 3154436111) (lf 1531274456545656852) (lf 3522847) (lf 123159530176596))) (node (node (lf 95118293082253) (lf 12685107355) (lf 12986944728738600452128) (lf 3490133)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 1925347) (lf 3359103)) (node (lf 31339370061861) (lf 7449862223) (lf 25233924152) (lf 11274838056)) (node (lf 26941055115281) (lf 1108007568553951430) (lf 3424553) (lf 136354475212896))) (node (node (lf 1812111379) (lf 12684992669) (lf 55531981545509) (lf 3473761)) (node (lf 53328528793617) (lf 40136939708425) (lf 909391) (lf 117657408552976)) (node (lf 1044928033423917192) (lf 5436448841) (lf 7449862207) (lf 125356405981236)) (node (lf 3691405331) (lf 6241869853) (lf 3473717) (lf 3691405331)))) (node (node (node (lf 1220749) (lf 846776247694688404) (lf 995415378645057692) (lf 3277119)) (node (lf 1761439) (lf 12752224432) (lf 128108608413863) (lf 3285391)) (node (lf 125906229502117) (lf 1794253) (lf 2056437) (lf 136349911810076)) (node (lf 7315365933) (lf 5839151123) (lf 3547567) (lf 15435874371))) (node (node (lf 13490069641) (lf 31339772813353) (lf 123710025195679) (lf 3539273)) (node (lf 119859250970779) (lf 11953940565911115702338) (lf 128108474212521) (lf 3473785)) (node (lf 127005338443943) (lf 15906513101) (lf 16443547861) (lf 12080021539)) (node (lf 91277957943850287122137102) (lf 1098999269653364884) (lf 3293473) (lf 15772319828))) (node (node (lf 96217938927759) (lf 33539064504349) (lf 1585320401323032608) (lf 3424599)) (node (lf 990878240020267148) (lf 98530627489893313900199942) (lf 7315693645) (lf 3473791)) (node (lf 10920724719606218145828) (lf 14966989007) (lf 1153058410315284712) (lf 123156577386536)) (node (lf 11215841098488869093392) (lf 6376087635) (lf 3195179) (lf 136354743648356))) (node (node (lf 46731190509587) (lf 4228341791) (lf 1603336999258325028) (lf 3162467)) (node (lf 319523) (lf 12101424440460528091144) (lf 131407143362735) (lf 15771762704)) (node (lf 483375) (lf 5436416017) (lf 210014103650366) (lf 136351522422836)) (node (lf 12550840499) (lf 6510321741) (lf 3408183) (lf 12550840499)))) (node (node (node (lf 1613973) (lf 1098981675319459988) (lf 6510338139) (lf 3227973)) (node (lf 1220745) (lf 17181409456) (lf 8781695141208057757862) (lf 3457393)) (node (lf 30239724216359) (lf 1925339) (lf 2056439) (lf 100066161770526)) (node (lf 15906250925) (lf 1744981) (lf 3522833) (lf 117661166649416))) (node (node (lf 13490069641) (lf 1405189058262908968) (lf 122609976598687) (lf 3293515)) (node (lf 33537051025429) (lf 14295834821) (lf 1117020816129196200) (lf 3219847)) (node (lf 126455515512999) (lf 15906480269) (lf 16712130775) (lf 14362001443)) (node (lf 12819226791) (lf 1761367) (lf 3309861) (lf 126458199326806))) (node (node (lf 26940249612297) (lf 4094074925) (lf 140752589668560) (lf 3391835)) (node (lf 1302559) (lf 127007486189767) (lf 7315497005) (lf 86871082516496)) (node (lf 10920724719606218129416) (lf 16040845519) (lf 140754200477928) (lf 15771959336)) (node (lf 11879686289) (lf 14832853147) (lf 3457327) (lf 16643981419))) (node (node (lf 1243039678521843730) (lf 4228243487) (lf 9003074085041039229092) (lf 3375461)) (node (lf 29140078370853) (lf 128107132035271) (lf 7449976881) (lf 92369446043676)) (node (lf 1433773) (lf 123709085573265) (lf 3187075) (lf 117659958689846)) (node (lf 33538661834773) (lf 6241755165) (lf 3522871) (lf 33538661834773)))) (node (node (node (lf 4764803079) (lf 1396149973103861810) (lf 6510338079) (lf 3227975)) (node (lf 50029859676187) (lf 811075) (lf 136904835916005) (lf 3391859)) (node (lf 56628540153895) (lf 6241787981) (lf 2056371) (lf 117658348077086)) (node (lf 3288719399) (lf 1531274456545771588) (lf 3293467) (lf 13422649416))) (node (node (lf 24740957921293) (lf 4094124059) (lf 53332690051153) (lf 3375445)) (node (lf 51131384602653) (lf 1630279) (lf 909419) (lf 3441021)) (node (lf 31338833174565) (lf 6376005711) (lf 16577650871) (lf 1925155)) (node (lf 1450033) (lf 188022327492678) (lf 3309863) (lf 125359358771296))) (node (node (lf 936828446616682632) (lf 12685107381) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 14966579355) (lf 126457663258823) (lf 130307833036972) (lf 100065222246416)) (node (lf 128104984289445) (lf 53331750412361) (lf 25502253116) (lf 109963242962996)) (node (lf 3691421747) (lf 1810525) (lf 3326259) (lf 3691421747))) (node (node (lf 1482901) (lf 12819292335) (lf 9003074085041038983332) (lf 3506533)) (node (lf 10773348923201055662114) (lf 1044945627757707400) (lf 1657385143260282928) (lf 109961632350236)) (node (lf 1925295) (lf 1008921229322191048) (lf 3260675) (lf 12214689846)) (node (lf 31339638464533) (lf 121510733455517) (lf 3326265) (lf 31339638464533))))) (node (node (node (node (lf 1220745) (lf 11363464594523139899412) (lf 1008927827197329612) (lf 3244349)) (node (lf 117110136348821) (lf 17248542909) (lf 1612349146651181094) (lf 3457383)) (node (lf 125906229469349) (lf 876635) (lf 679987) (lf 126454307012636)) (node (lf 7315267629) (lf 6107603027) (lf 3449251) (lf 14362001475))) (node (node (lf 1188989885118226438) (lf 12819292327) (lf 6375989279) (lf 3424585)) (node (lf 102265185861787) (lf 55531042086981) (lf 128108608430249) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 16712114405) (lf 15771877406)) (node (lf 7449468967) (lf 121510330671253) (lf 3178785) (lf 125358553464916))) (node (node (lf 112710479126669) (lf 12819325083) (lf 1585320401457348640) (lf 3539285)) (node (lf 121506572230797) (lf 47833655336967) (lf 2056427) (lf 3383707)) (node (lf 26940786647049) (lf 7449731087) (lf 25233924152) (lf 109962437656616)) (node (lf 3288703017) (lf 1794139) (lf 3457321) (lf 126459138850916))) (node (node (lf 3422724115) (lf 851282596235411612) (lf 59930162274341) (lf 3490145)) (node (lf 53328528777233) (lf 44535120453641) (lf 909359) (lf 123154966773776)) (node (lf 1044931881915957384) (lf 6510223437) (lf 25636487262) (lf 126455917625396)) (node (lf 3959840787) (lf 53332555767885) (lf 3506485) (lf 3959840787)))) (node (node (node (lf 1351821) (lf 1098981675319574692) (lf 1008927826794610844) (lf 3350935)) (node (lf 1761463) (lf 17181425852) (lf 131407143297191) (lf 3375473)) (node (lf 15369347237) (lf 1925325) (lf 2007267) (lf 10603487262)) (node (lf 11879686309) (lf 14430150867) (lf 3383707) (lf 1925187))) (node (node (lf 1384585) (lf 66524279136309) (lf 123710025162959) (lf 3162443)) (node (lf 1286173) (lf 117111747322053) (lf 136904835670185) (lf 3506553)) (node (lf 127005875314855) (lf 14832738501) (lf 16443547829) (lf 12214255651)) (node (lf 11879702695) (lf 1098995421161226388) (lf 3178789) (lf 136353669906516))) (node (node (lf 113810124972175) (lf 4094124085) (lf 141302345474257) (lf 3473751)) (node (lf 990895282651873428) (lf 98531217785703672605851654) (lf 7315693613) (lf 3506559)) (node (lf 10920688686960707141640) (lf 16040730831) (lf 1153058410315284712) (lf 125355600674856)) (node (lf 11879702697) (lf 12765570287955625000986) (lf 3244331) (lf 15435915366))) (node (node (lf 46732801122323) (lf 34638307647519) (lf 1603340847750348836) (lf 3228003)) (node (lf 417827) (lf 1477220814650114056) (lf 131407344877774) (lf 136349106503696)) (node (lf 876591) (lf 6510223377) (lf 17249018081) (lf 12214362166)) (node (lf 12550856883) (lf 6510321693) (lf 3424567) (lf 12550856883)))) (node (node (node (lf 1613989) (lf 1499191) (lf 6510338135) (lf 3293509)) (node (lf 1212552) (lf 565315) (lf 9076843046387410583718) (lf 3482023)) (node (lf 25841275035655) (lf 128657491869900) (lf 2023651) (lf 10603749406)) (node (lf 15906218149) (lf 51132995625029) (lf 3178773) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 1405189058262892584) (lf 1008928926708908190) (lf 3342667)) (node (lf 51129237069845) (lf 15369576645) (lf 1117020815994978472) (lf 3375485)) (node (lf 126456052433063) (lf 8707854109071898083468) (lf 16712130743) (lf 15033172003)) (node (lf 16040452263) (lf 52232641470535) (lf 3326245) (lf 14362173526))) (node (node (lf 82209907429036952849055752) (lf 4094074909) (lf 140752589652176) (lf 3440987)) (node (lf 34636831121435) (lf 127008023060679) (lf 7315693645) (lf 9663963152)) (node (lf 97318121824421) (lf 14966972559) (lf 140754200461544) (lf 136350717116456)) (node (lf 11879653521) (lf 14967070875) (lf 3178801) (lf 16644923512))) (node (node (lf 1286293) (lf 11732412989545260630046) (lf 8707908163813707907236) (lf 3391845)) (node (lf 55528357437477) (lf 128107132035209) (lf 7449747505) (lf 98966515908636)) (node (lf 1532077) (lf 123709085556937) (lf 3195139) (lf 123157516910646)) (node (lf 29140480991253) (lf 105180088500219139439820828) (lf 3211577) (lf 29140480991253)))) (node (node (node (lf 4765048839) (lf 1396146674501828646) (lf 6376087639) (lf 3293511)) (node (lf 10404224882845128286226) (lf 1613893) (lf 128108608659657) (lf 3473779)) (node (lf 56627600613383) (lf 7315529805) (lf 1859795) (lf 123155906297886)) (node (lf 4228259887) (lf 1531274456545771540) (lf 3326235) (lf 15772221512))) (node (node (lf 42333143965709) (lf 4228341811) (lf 53332690051105) (lf 3391829)) (node (lf 33537050976269) (lf 47834058006599) (lf 876643) (lf 3473789)) (node (lf 22542605918217) (lf 7449747535) (lf 2039929) (lf 16643981347)) (node (lf 26941189333009) (lf 188022797295686) (lf 3326247) (lf 126458870415456))) (node (node (lf 936845489248256140) (lf 12685107357) (lf 15504023779) (lf 3375457)) (node (lf 999903581552459918) (lf 126458200178887) (lf 1957999) (lf 9664225296)) (node (lf 128104984289417) (lf 5436465225) (lf 25502122044) (lf 116560312827956)) (node (lf 3959857203) (lf 53332555817045) (lf 3375413) (lf 3959857203))) (node (node (lf 1745045) (lf 12819292319) (lf 1892455) (lf 3539301)) (node (lf 10773348927599370608674) (lf 1044949476249747592) (lf 202317522141232) (lf 116558702215196)) (node (lf 1925307) (lf 941365585509941392) (lf 3293443) (lf 15772074038)) (node (lf 33538661720085) (lf 123709890928845) (lf 3391803) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a3ecc2c50771 0x144c10a47db8d56 0x856082820d841a 0x9cc2b540838106) (w 0x1f7e1c283ba8fbb 0x19e42c386bd0ab5 0x132c152846f0fc3 0x1f9635d86768fc7)) (q (w 0x98c10847e78d22 0x1fae36386488fd3 0x1f723f6c6c70bd5 0x1aec35c47ef883a) (w 0x156c3f9c6610fe3 0x135c1f684470feb 0x11dc287847c8fef 0x9c408a821a88ef))) (q (q (w 0x16bc2e780fd02e6 0x15cc2bc85750af6 0x13842b4447d8006 0x34c12280ac8ff3) (w 0x1b2c2b547fb819a 0xeea3fec64d0b0e 0x14441d547ff8a0e 0x77410e43ab8766)) (q (w 0x20061c2839e8767 0x1adc401c6c70d89 0x201e2af856b100b 0xad41d74809884a) (w 0x1a42406c0891017 0x13e42ad880f8fe2 0x9ec14081809023 0x204e22d848484f7)))) (q (q (q (w 0x205636286c70d49 0x2041d648178a8a 0x206e363863c9033 0x142c2aa481d8c92) (w 0x1ad431845558aae 0x207e363865e8aaf 0x1a6c28448218d8a 0x1aac2f1469b8b1e)) (q (w 0x1a1c34b864e8bc7 0x209625785549047 0x1c42413c7810ee2 0x20a63948719104a) (w 0x1984415c6bb0c7d 0x20be2568472905b 0x81240fc81f0c91 0x19a43334831845e))) (q (q (w 0x20d635586409067 0x20de1d2882d0889 0x1ada40cc5311031 0x20437f48398d8e) (w 0x74c0c0483b8dee 0x6a40d2821a907b 0x6a615783aa834b 0x1d72157c1dd1061)) (q (w 0x1a3a418c7930102 0x2106340883f8d8e 0x210e3ac80810ee5 0x1682422c5370aa5) (w 0x1aec34845a18b16 0x15142c586ae908f 0x197431a458b8cce 0x5cc18486678ba2))))) (q (q (q (q (w 0x212e29a85509093 0x1542426c7a10f2a 0xd1c2b3484f8a6e 0x21462578552868f) (w 0x174e0b985830ba5 0x214e2f086bb0d4d 0x215e15788558a8a 0x215a42cc38f0759)) (q (w 0x14142364857845e 0x1e403d875e90b7 0x7ac108483b9076 0x63e0c7818090bb) (w 0x179a2f0c6bb0bc1 0x8142f3c6450cd2 0x1a5c321485f8742 0x11b41d088618cf6))) (q (q (w 0x2196416844c90c7 0x219e10385070745 0x1912432c8650749 0x1aac35448698cd2) (w 0x21b641586a690d7 0x21be1ff83f9062d 0x19d4438c6c70d01 0x17462e8817290e7)) (q (w 0x1b1243ac3dd08ad 0x21de27f883f907e 0x1ab243cc83f0ad1 0x162634a85430b12) (w 0x5a243dc86d0a81 0x25a43ec1d30202 0x178c35e487f80f2 0x220635586bc8bc7)))) (q (q (q (w 0x157a441c5e30abd 0x10140d4488587de 0x221e01080968353 0x1594444c0e70891) (w 0x6f40eb84fd0dca 0xc040b4870106b6 0x88c00a801300ee 0x4bc3ba81dd012e)) (q (w 0x154a445c1130072 0xf742af488d8a52 0x2246402855c911f 0x1e9a449c7ed0d6d) (w 0x157c2ae83e90996 0x6d40d7828c912b 0x1dc04b48978496 0x80244dc0311133))) (q (q (w 0x227612b83ef1106 0x193244fc3dd0751 0x228e36588a18d56 0x1aac31348a58772) (w 0x17ba454c663114f 0x86c2f7c6cb0d56 0x189c17848ab8ad6 0x9d40b948ad8b0e)) (q (w 0x1a8c2bc48af84da 0x22ce00185cf1163 0x11cc23c819709b9 0x6540cb8168916b) (w 0x1aac2e2419789ba 0x22de280814d0d26 0xc2400188b10c65 0x163c35b855a9163)))))) (q (q (q (q (q (w 0x1fd63fa84429173 0x1ae42af48bb87da 0x1fcc2af48bd8b0a 0x802460c44d117f) (w 0x1a8c31948c383ba 0x231e0f58212918b 0x1892464c4170771 0x842465c63f0d76)) (q (w 0x77410d48cd8496 0x234607c846c919f 0x1602469c8210ad5 0x140c23445818b06) (w 0x19dc46ac39d0b07 0x110a46bc5850c7e 0x107446cc6cf1066 0x1fac35b48db8fde))) (q (q (w 0x13cc2b348dd8ab6 0x1adc36584430ab6 0x19342c785870cbe 0x19a432845878c92) (w 0x5322f9c5f30b1f 0x1c41cf48df81f2 0x9cc45548e187d6 0x1de2472c41d11c7)) (q (w 0xe141dc48e78996 0x23ae45f844691d3 0x87a476c5f3077d 0x19a431548ef8be6) (w 0xa4c132827a8c57 0xdbc22548f1852a 0x23d616b877091e7 0x1af247bc2a50739)))) (q (q (q (w 0x15e400148f9906a 0x149c23945798af6 0x23ee40e88c88af7 0xe7a47ec385073e) (w 0x1e6247fc2050a0e 0xa943b249018996 0xa943b849038eba 0xc8c2ad49058ef2)) (q (w 0x24260f5820e920f 0x1712485c36b0db5 0x16342e445c58fb6 0x17d62c685f48b93) (w 0x1d92096c12d0301 0x132c3a747db8996 0x243e1b482f0921b 0x5ca2c6c58d0bd1))) (q (q (w 0x189417548b39166 0x156c35c83690b0a 0xfa43ae87db1206 0x244e454844c9223) (w 0xbaa48ac8830405 0x173c0b9491786d2 0x2466282821a8b9f 0x156c48dc8f9073d)) (q (w 0x18ce3198308923b 0x189248fc25d0301 0xa94175855b0fe2 0x1a52490c3690996) (w 0x249633289238d2e 0xa9417549278a02 0x1892495c3691253 0x1f942e1492d8fca))))) (q (q (q (q (w 0x24c60098210925f 0x1b82314c6970c51 0x34a499c36906de 0xf9c1ce49358086) (w 0x15d42b98002926f 0x15d634b85c68ae7 0x6f42e3c24b0519 0x24ee47783bc9273)) (q (w 0x1be249ec3851191 0x77410f493f87d6 0x250e20e871a9283 0x251603483dd0759) (w 0x87a4a3c3690eb9 0x11e24a4c3bd0a0e 0x141c1de494b8576 0x17ac3248948929b))) (q (q (w 0x161435c855a9293 0x5424a7c4cb0b0b 0x11402f495181f2 0x254e02480d2808b) (w 0x1d2a4aac2bb0755 0x1b042af4957882e 0x1234299855292b3 0x19a433e846e92b7)) (q (w 0x257e36385c092bb 0x29406749618bd6 0x95c038891492c7 0xaf4089893a922b) (w 0x22524b2c38503ba 0x19240fd86c70d6e 0xaf44b2893d11fa 0x23f61f485290a4e)))) (q (q (q (w 0x1a44445892b0f29 0x1aec2f686250cc2 0x1d2c265855b0d72 0xfa424682bd045a) (w 0x2542445c5270f66 0x17ac3a586c70b82 0x25c010821f005e 0x222c48a870100ee)) (q (w 0x44c1f488fd0f66 0x25222f5c1dd0a4e 0xaf408986b70d8e 0x1dc0ac80969117) (w 0x225c14686ff0266 0x222c44a824b04ae 0x149c08988ab04d2 0x14a43d1841703ba))) (q (q (w 0x19241f788b882b3 0x25c03b83bf0dfe 0x222e3d182bd005e 0x9cc36885f50445) (w 0x132c44548978fba 0x105c0ac822d0e92 0x149c2f587a30f4e 0x107444b41598a52)) (q (w 0x1c6a445c1dd0bd7 0x44c4458897811a 0x44c2f5488b8a52 0x248438c45eb83ba) (w 0x149c1f485eb0e42 0xb5c445808d057a 0xda447a415982b2 0x198449e84430eea))))))) (q (q (q (q (q (q (w 0x156c35c86bb0c96 0xfa415e841d11ce 0x1aec325893c8bd7 0x156c04686b90eea) (w 0xfa429382bd11ce 0x17ac38a85290ee6 0x14a429381590ee6 0x17ae441820682b3)) (q (w 0x222e20e8587077d 0x111c071889b0e01 0x1e5435c86bb0cc2 0x3e426587e30ab6) (w 0xaf444587a30f66 0x34a445c08f083a 0x22541258097000a 0xefc32486c70d6e))) (q (q (w 0xfbc37f87a300ee 0x23c44583dd07d2 0x23aa445c41d057a 0x237244ac25701c6) (w 0x1d241df83e9121a 0x1074047888b0e96 0x222e2948527057a 0x1adc45cc4cb0ab5)) (q (w 0x105c1df86490d8e 0x1c841f4808f0e3a 0x4bc045888b0e36 0xaf4293852902b2) (w 0x161c49e415992b6 0x14cc446458787d2 0x23761ee855a9117 0x23922c3c4170b0d)))) (q (q (q (w 0x9542ae48fd83ba 0x155c32d492189a6 0xe404b45578612 0x88c2f983bc8cb7) (w 0x24ae31182ea8be7 0x244249ec52b0aa5 0x24f415e85530a4e 0x2526446875e9223)) (q (w 0x14cc16b893d1222 0x1d7a488c159091a 0x56415e87610b0e 0x14cc246888d1222) (w 0x2446130891e82b3 0x14cc246893d02b1 0xfbc07388ea82b3 0x123637f86e3082e))) (q (q (w 0x132c48fc3ef0fe9 0x1e9c37f841706d2 0x13ea4adc7a30f26 0x7044b2c567107e) (w 0x10c4228496789ce 0x25ae14f83aa92d3 0x5324b6c4c908e9 0xe3c1d7496f8b92)) (q (w 0x24561f9891492e3 0x11aa4b9c6c70ce9 0x25de10289758a0a 0x11bc282839b0409) (w 0x177c33a855b08d6 0x25e626580f90d6e 0xfcc40088f90abd 0x25f612b807112f7))))) (q (q (q (q (w 0x1ae423781f90ab9 0x21e427d497f8cee 0x26061e2876090f3 0x260e1de85030909) (w 0xa4c14781d11221 0x261e1f98800930b 0xbc24c4c931041d 0x13842b3498b86da)) (q (w 0x263e1f9839e931b 0x26e04d809d1091 0x22ba04ec8770acd 0x1b2a333c3090cce) (w 0x14a42a848778d56 0x125a4c8c56f115f 0x264e299849d08be 0x212a465c8cb05e5))) (q (q (w 0x265e29589958ade 0x15744ccc8810cf1 0x10bc1e2499b88de 0x267e4ca8760933b) (w 0x24c60f589311211 0xe4e1c9842b0789 0xe7a4afc95f0c91 0x6024d0c7df103a)) (q (w 0x11ea4d1c25f04ca 0xfec05649a5853e 0xa540c980cb01a6 0x157441c8680934f) (w 0x20e622d84cb090e 0xfcc48dc91b0abd 0x122c41183bc9353 0x26b6079820c9357)))) (q (q (q (w 0xbba4d7c35309e1 0x138443c49b1925a 0x13ac42449b38996 0x140c24449b589d2) (w 0x26e62518552936f 0x13ec4ddc6ab0d25 0x107c42449bd8d0a 0xc7c269826b04e2)) (q (w 0x13ec2b48567067a 0x1aac34786cb09fe 0x122c34086850d8e 0x13fa4dfc4e1023a) (w 0x26f424349c18d1e 0x20e62708838937b 0xb14400881d0779 0x132c4de49c3870a))) (q (q (w 0x84a4dec45b09c2 0x1f404b89c58012 0x272621287dc938f 0x13ea4e5c87308d5) (w 0x273e23589cd8fce 0x141433486890911 0x15bc2aa46518ca2 0x95c1f988668cd3)) (q (w 0x9f44d1486780e2 0x17ca4e8c293052a 0x271a2f9c3bd0ca2 0x274e28586518a36) (w 0x1d7425488390ec9 0x1d924e9c24b13a6 0x26243ae84a9137a 0x274e28d850b13a6)))))) (q (q (q (q (q (w 0xe8c4eac8f90ac1 0x2766355867893af 0x3dc2b0899908d5 0xb144e949db89b2) (w 0xb8c1ce49d3823a 0x190424384ff0a06 0x1aec35586830d22 0x13fa4eec6b90d7a)) (q (w 0x1704347814f05ce 0x3cc2b486c50d8e 0x142c147820f04d2 0x27742af49df8a36) (w 0x11c410949dd87e6 0x1e8c0408471875e 0x92c131870113ba 0x1ecc254884d13be))) (q (q (w 0x1464285853f137a 0x1d8427085350a36 0x47429a856f13a6 0x274e4308468909b) (w 0x2136334822d1099 0x26f4265813d139d 0x1de44e7c4e108b6 0x1dd416287710952)) (q (w 0x14dc29a8669109a 0x21de43b8684909b 0x27761ad841108a9 0xef24efc0711385) (w 0x157c35c86bb0c96 0x206c36249e1870a 0x9a403485691002 0x146c285828f0422)))) (q (q (q (w 0x206c12589e09037 0x1dcc42184709037 0x146428587591036 0x27742b344718a36) (w 0x1a44364881b89fe 0x200420087729087 0x157c12b81fb0df2 0x210c35d863f0d72)) (q (w 0x1dd42b783dd08e2 0x11c629b84e10a6a 0x27231fc64f0771 0x114c22b841106b6) (w 0x273c3bc84e108e2 0x213429b86690ade 0x1a1e34b868688e3 0x206a421c3f31385))) (q (q (w 0x1b1c355868f0d96 0x138424586810d0a 0x2134238811d0ade 0x1a0612c89da88e3) (w 0x213621583fb08a5 0x4d243ac35b10e9 0xb7a4e1c22b035e 0xc2c15882fb0786)) (q (w 0x25c1e880c9081a 0xdec01a845508ae 0x1de411687648563 0x270c4eec9cf13b7) (w 0x149c28981390526 0x278e2b785510a56 0x2796355864d0775 0x1544295852713b9))))) (q (q (q (q (w 0xfcc40449dd8ade 0x1c144f4c25713cf 0x1d943d987211136 0x2774047827f139e) (w 0x15bc2a8852b0a4e 0x1e9a4eec9e304d2 0x14a425989dd139e 0x19a423885510a4e)) (q (w 0x1d9a238c56f0272 0x14dc3bd822d138e 0x14a42a889dd8a36 0x27ae265855c93c7) (w 0x279436549ed8496 0x277628589dc93cb 0x1ed439189e90e0d 0x1dec047827f1136))) (q (q (w 0x14ac2598767045a 0x4e44ee85510a4e 0x15bc4f187a90aaa 0x8b43bd49e384d2) (w 0x144c29589c30ece 0x278c14989dd0aa2 0x11c6238856f0272 0x14024eec2bd0935)) (q (w 0x1af443ac55b10ea 0x19e435d86ab0d22 0x239c237867713c7 0x8b407c8773120a) (w 0x9a42b5467793b6 0x92c229828f0822 0x1b342ad855d07ba 0x140434a86970d7e)))) (q (q (q (w 0x190433c88d493df 0x132c2ad86bd0d56 0x27bc1ad845707ba 0x19dc3af89030996) (w 0x1554251849d13b6 0x15bc2a8852b0a52 0x1a44d446418a66 0xe1404b86f70cef)) (q (w 0x1dac3b080291346 0x92c29585290ebe 0x1f2c4d1870491ab 0x1b1c35b855d0996) (w 0xe144be83bb0c92 0x132c4cd49ef8496 0x1ecc07c899b854a 0x81a4f7c24b13de))) (q (q (w 0x1aac2f4867912ea 0x1c436186bd0c22 0x3e44d186fd0aba 0x27bc3cc879f1202) (w 0xba423745e98496 0x1a4433c814f0a02 0x1af435d86ab0b86 0x3e4265855d0d72)) (q (w 0x92c2f487a70f26 0x1c6c4be86f0829f 0x211c28045e9884a 0xa94265897f0cf3) (w 0x17a43d187950f66 0x132c4ae8644908f 0x211a322c0f9054a 0xd6c02c80970192)))))))) (q (q (q (q (q (q (q (w 0x53c208845508a6 0x4c404781d911aa 0x22c11581910226 0x127409c8293051e) (w 0x144c32085290946 0x14cc2b785550aa2 0x53e0ea89d080b3 0x132c4bf89e308dd)) (q (w 0x602423c0f9054a 0x211c3e5414f829e 0x190c2f2886691ab 0x25762f383a290cf) (w 0x53c4bfc97d0e09 0x1e524f1c7cb0f66 0x1bf412b83f31012 0x211c3cf8719029e))) (q (q (w 0x95c44849e393c6 0x132c21286ff0ad6 0x1e9c3d1871b029e 0x21d20a7c9e30f5a) (w 0x1b1436386b70d1e 0x1c64362c4250ad6 0x211e42384cb0f2a 0xdb42b5883f0a01)) (q (w 0x1e8c37184cb0bd2 0x269a2f4c8470f26 0x1e7a423c1811346 0x1eca43ac7ad11aa) (w 0x17a62f487a712fe 0x21d42f48077108d 0x9e413f8269029e 0x14a4251849d04fa)))) (q (q (q (w 0x1544320808f00b2 0x53e299856f0aaa 0x1d8438984cb0d89 0x9fc047814f0eca) (w 0x14ac320805904d2 0x15bc2aa8551093a 0x1a5c33d40598a66 0x17a61ee83aa829f)) (q (w 0x1274320c5270aa5 0xdb433c467b8a66 0x16423846798d72 0x11c64dd862680b3) (w 0x941b682f30a02 0x1b160d782928c4f 0x211e130891104f6 0xa3c14a81d504f5))) (q (q (w 0x74402681ba90eb 0x984488884704f6 0x4c411541bb90ea 0x220644086a8908f) (w 0x25fe2a088d58abe 0x1a924dbc9b70779 0x15041df89e38fd6 0xfcc4bf49ef858a)) (q (w 0x27ce40a854093e3 0x27d62a089e30775 0x9e40c049f7870a 0x27ee14f82fa93f3) (w 0x15aa4fec8a30fbd 0x2410649ff93e6 0x1a44d64a01800e 0x2816436839e9407))))) (q (q (q (q (w 0xfcc503c3850a82 0x282e50387b89413 0x1502506c1eb138d 0xeba507c6970d5a) (w 0x271c2918a118016 0x1f3250ac0971427 0x140426484cb08f6 0x2c37787a106da)) (q (w 0x84c29080290062 0x1ae435d86910012 0x28543d783f30abe 0x98c386824b012e) (w 0x6d411381328d73 0x28663538540942f 0x192250dc4e10f51 0xa941de846d12e6))) (q (q (w 0x1c124b9c45b058a 0x1ea250ec7a713e2 0x1dfa50fc70713e2 0x63a510c7d70462) (w 0x27f44e4418f8362 0x278c2a04a23884a 0x289e04083ae944b 0x27fa514c24b12fd)) (q (w 0x203c2804a2b8822 0x126c25a4a2d8ab6 0x28c62068450945f 0x1f404b86b91401) (w 0x280443f46b98a5e 0x1ae251ac2631467 0x1f404b46b980b2 0x1bbc33c855c946f)))) (q (q (q (w 0x1e8450080290496 0x28dc3e684cb0062 0x284a33cc0590d72 0x1be44f887730a62) (w 0x1ae604a824b04c6 0x2802509c42513ed 0x1ae61188a370d72 0x20743ef4a398cf2)) (q (w 0x28ee1b682f2903b 0x28f628785210425 0x28fe298838f144d 0x26a2c0c5810005) (w 0x38406180c5007a 0x26e01282f2807b 0x92c061c269051d 0x9f4362822a9483))) (q (q (w 0x29162858a0c9487 0x9e40c74a479472 0x24441478295041a 0x28e40f58a471486) (w 0x29265068a38948f 0x1ee2523c07d148d 0x22c04787271426 0x291c526c7ad1497)) (q (w 0x19e452485311472 0x28744e78a1e948f 0x98c1438911108e 0x25c50081eb0496) (w 0x14c4523807d149a 0x28e4524850b0a5e 0x14ac42746798cf2 0x9f40c087d7139f)))))) (q (q (q (q (q (w 0xa54149825d04c2 0x287e0148096943b 0x72c3778a3980fa 0x6f450e8a478ade) (w 0xa4c13e8910943b 0x287433c4a49852a 0x293e2988a4c943b 0x29260f58a49138e)) (q (w 0x72c37588390dd1 0x293c098891094a3 0x92c143822b14a2 0x1f404b8a010052) (w 0x293e0f5850b0a5e 0x1b8a529c1cb0dc9 0x293c4e34a558396 0x287452481eb0282))) (q (q (w 0x1bba50ec679037a 0x14ac524c1cb0052 0x29264258a48949f 0x9ec1f988090e51) (w 0x1f5c38687bb0f5e 0x19442a8480984d2 0x293c52488090ca3 0xa54125826304c2)) (q (w 0x19e404b81bd0526 0x19e404b8a4f142a 0x288c394480980fa 0x19e45238808942b) (w 0x157a33cca1d0d72 0x44410946b987e6 0xd6c22a48098a5e 0x291e0db822a943b)))) (q (q (q (w 0x138427f847105e1 0x116c243447186da 0x211e29d88469493 0x1aa234aca0f0d29) (w 0x138427d46a99376 0x26b612589ac9377 0x1222507c2c508e1 0x26aa527c2c508b6)) (q (w 0x213a52bc4e1058a 0x296e2958a598ade 0x1b8252ec1bd0519 0x1aac3424a5f8396) (w 0x22c509871294c3 0x2996208845294c7 0x298e33c823314c5 0x11ea533c08f0ec1))) (q (q (w 0x1d94534c52d08be 0x1d9c51684c90996 0xdb44f781cb07ba 0x2c3ae86db0756) (w 0x25c00480310052 0x22c389807f084a 0x19e41198a630ebe 0x298e33c823314ce)) (q (w 0x263a533c35b0a01 0x5ec1334a6b80e2 0x1394333417b82ea 0x159c1f883e309a6) (w 0x1b2c2af855d0ad6 0x193436386ab0d6e 0x1cfc3c887d50c92 0x1ca421283850776))))) (q (q (q (q (w 0x18f4400464d8116 0x34c32483dd0d8e 0x1dc04b80050fbe 0x92c12b81fb0e1a) (w 0x19e43b684250c9a 0x1926531808b0e52 0x132c3e98a690f99 0x27451684e10992)) (q (w 0xf7421281cb06da 0x2c3d086ef0756 0x25c00480310052 0x1ca432487af00fe) (w 0x2682324ca630116 0x284404b464d870a 0x142c4d0c07f0ccf 0x23c3dd4a698a32))) (q (q (w 0x1926531864914db 0x1c4c4e889e70ded 0x14a433c876b0ebe 0x9fc13485370aa2) (w 0x6f414a824b0526 0x29424f3c64900b2 0x14a429384a30562 0x92c0a085550aa2)) (q (w 0x294602c81bd052a 0x1c644e889e90df9 0xa4c13f82690f3e 0x26a603889a893d3) (w 0x1f2a531c99b0e09 0x26a453189d11336 0x149c1c28a5113d2 0x92c0a285370aa2)))) (q (q (q (w 0x192402c81bd052a 0x18442d249a993ce 0x132c448856a8b4b 0x26a438d87a7084a) (w 0xa54134827f0496 0x14a402c81bd0526 0x192429b85510a4e 0x25c00680629353)) (q (w 0x279e01a837b001b 0x26a6324856f1351 0x1b944cd89e70f29 0x1ecc3d1824b0396) (w 0x5142938529052a 0x1642a8808f037a 0x192429b89a90ade 0x1db411887588c93))) (q (q (w 0x8cc11687809353 0xac24d4c9a913cf 0x15bc2aa82950946 0xfcc16289e08563) (w 0x23c433d86f70ece 0x288c4cd87130eca 0x1d7414a824b0ed6 0x6f40a283950562)) (q (w 0x1640e586db0ade 0x19e432489a90eb2 0x1841ab886e93c3 0xd41bd845708aa) (w 0x14a4534855080c3 0x15bc4f0875f06af 0x21be33c86491352 0x1b6c158899b0eb9))))))) (q (q (q (q (q (q (w 0x14a44ed875f0396 0x92c437899f0a4e 0x6f40a2856f052a 0x19e432489a900b2) (w 0x149c4cd89da90df 0x29924cfc24b1352 0x295c3bd49e187ba 0x1dc44cf85510a66)) (q (w 0x5141ca83850562 0x15bc0de82950282 0x26a402c81cb0dba 0x21bc11686490cf2) (w 0x1aac3658568933f 0xb1424586858d0a 0x1dc4299877b09c2 0x1dcc29480610aa2))) (q (q (w 0x9a40a0877f133e 0x1b742b781bd0526 0x19e44d480590396 0x186437822d0c92) (w 0x1dcc158899b0ee1 0x212c293852913b6 0x72c36e80610eea 0x5142b782950496)) (q (w 0x21bc1168059037a 0x16633c86491352 0xaac18488c50c29 0xac6212856a80c3) (w 0x13c2277c4c309dd 0x130426e44f18986 0x136e26084da89bb 0x2232324c52b118d)))) (q (q (q (w 0x130c4d746798a6a 0x1fa603c87e88d57 0x49a094c0ed0251 0x3bc0f4412781da) (w 0xab614b82ac83d3 0xb32155c2970555 0xa6416842cd8532 0xb3e14c82ce85a3)) (q (w 0x1172154c2970551 0x3ac07e445d897e 0x3fe07580fe81fb 0x26e2437c52d1295) (w 0x14c451348c58a66 0x65e2608196918f 0x22521a3c423068d 0x72c313489587de))) (q (q (w 0x252e25e89b48c4f 0x11f24cfc177134d 0x15fc001447d81d6 0x15de2bb80028aff) (w 0x5ca001c57d0005 0x17340b9457d8b96 0x6b62ea81ac82e7 0x7a22e5c5d903d1)) (q (w 0x17740f445cd8bb6 0x17562ff824083d3 0x9022ecc6010481 0x18bc18442418c06) (w 0x177631883088bb7 0xc222ffc6350611 0x18e41a443098c6e 0x180632a83ce8693))))) (q (q (q (q (w 0x11721e7c657079d 0x19cc22e46038cde 0x18c6338845c8c5f 0x142222ec66d08b9) (w 0x1a8428446358d3a 0x142634f85088c6f 0x17521a4c6c70691 0x1aec30045d58d76)) (q (w 0x18d635d86348c03 0x168a0d6c6970359 0x18442ca45a38c22 0x90630882408b2b) (w 0x15f2308c6b30c35 0x1acc2ed457d8d66 0x1176359845c8bb7 0x5ca2bbc6b50aed))) (q (q (w 0x1ad42ee41738d6a 0x166635185988bbb 0x16ea2d8c6a30b61 0x1a8c2fc45bb8d46) (w 0x185635186148bf3 0x180a30dc6a30c39 0x1a342d946038d46 0xe34680028b67)) (q (w 0x16b22cec65d0b39 0x197430b45ad8cba 0x187632e861e8c2f 0x17fa2bfc65d0afd) (w 0x183c2db45ff8cba 0x167e307859e8b6f 0x166a2dfc60f0b7d 0x183c304459b8c1e)))) (q (q (q (w 0x17f630785fc8c13 0x24c20f4c60f03d1 0x3c4317460f8a56 0x18be07886308c3f) (w 0x180a22ec0f108b9 0x9944cf460381e2 0x18c607c897684cb 0x158c31cc4c908f5)) (q (w 0x195e07c846e8cab 0x197607c885b0401 0x80c0f081df1165 0x17843f2865c8cdb) (w 0x19be3eb83168cbb 0x16344ec89750401 0x132c2ae86c30d7a 0x14ec24b467181f2))) (q (q (w 0x872346c12f0ce7 0x1a7636886978bea 0x77413989c9045e 0x1a861f989de8d3f) (w 0x9cc351c22f0765 0x150c42982028d67 0x1d9a35ac22f03ba 0x15e235dc75d058a)) (q (w 0xeec1df838d058e 0x214e27087668d8f 0xdb42a086a90a01 0x7440ea89f88d53) (w 0xec242dc295051e 0x184c1544975853e 0x83400780d292ef 0xe241c388b0933f)))))) (q (q (q (q (q (w 0x269e1b482f29163 0x11b2489c91305e5 0x1a4281820d01e6 0x20ac3f283a5073a) (w 0x26d629a88ae935f 0x22ce08c811f1165 0x26e60ea81d10301 0xc224edc2690519)) (q (w 0x13e24efc36106ce 0x47452444cd899a 0x12ec25e84fa93d3 0x3b4075814c93f3) (w 0x29461c3839e944f 0x112c1f3841b0611 0x872531c9df089a 0x1a41d04a6583ca))) (q (q (w 0xf7c20a844694df 0x29c6469844687bf 0x1a6a539c5070439 0xf7c5314a7588c6) (w 0x29de08e848894c7 0x15b6139841d0ad9 0x87a53cc04300c5 0x13842424a7b8236)) (q (w 0x113253fc45b14fb 0x9b42b54a8186ce 0x12ec25e84f89507 0x3c42358738950b) (w 0x132c2344a8781d6 0xa5c14e878b1513 0x2a3625d855c9517 0x96a547c9eb0f4d)))) (q (q (q (w 0x15c414a46058c0a 0x132c1f485849523 0x2a562ed86049527 0x882148c2690521) (w 0x9442af4a9784de 0x2036298880c9533 0x2a6e0cf81a10ad1 0x2a7614d82970739)) (q (w 0x2a7e29c82d70789 0xa5c15485810c31 0x2a8e25f846a9543 0x156a552c19f0435) (w 0x3ac0a84aa78976 0xa9c46b4aa981da 0x6745244aab89ae 0x53c35641a18342))) (q (q (w 0x116c2a3846b155b 0x2ac618d82a8955f 0x11ba559c45b08d1 0x159a55ac321064a) (w 0xb5c2484ab7897a 0x2aee26c846e9573 0x1572551c4bb1545 0x2afe26c8abd830a)) (q (w 0x1a6a560c35d05e1 0x18ac3574ac388b6 0x102a563c2f3158b 0x1ab2197c3af065e) (w 0x17a564c5470d0e 0x1ee418b405f818e 0x112c45482f2818f 0x2b2e1c3839c9153))))) (q (q (q (q (w 0x11a2566c8330899 0xe3c54f4acf9332 0x2b4613885d0953f 0x17fa569c5f50d15) (w 0x18ca56ac41b082a 0x140256bc41b082a 0xd2c1be4ad98996 0x26140dc891095b7)) (q (w 0x22f20ddc8750376 0x235a4c2c9af0496 0x112256ec3e90996 0x4ca492c501124a) (w 0x2b7e24b8491036e 0xbe617f800b05f1 0x11ac524813b09f5 0x20842b34ae19246))) (q (q (w 0xfa43f14821888e 0xa8c26b846895c7 0x2b9e54e878495cb 0x1e0a166c01f0599) (w 0x2ba614c829705d6 0x1502575c12b0455 0x2bbe3318aed90d6 0xf0c16d4af1888e)) (q (w 0xda4221435186a2 0x103c186840895e7 0x103e41986ae8813 0x1d2257ac0350e8d) (w 0x1bd404b807f07e6 0x115257bc89b0062 0x204257cc43306e6 0x2bf62658afb89c2)))) (q (q (q (w 0x2be416f82fb06b6 0x128c25487510e9e 0x25c00a856f0aaa 0xb7e57b808d0062) (w 0x132c4b2c4e112c9 0x2bfe14981bd15ef 0x12a43a784a30ea2 0x2c06208856f0aaa)) (q (w 0x76404b80c902f5 0x1154229837b05ee 0x155414981911602 0x3260f8856f051e) (w 0x1d2c3a7842515fd 0x1c442aa884b0952 0x14ac462875105be 0x25a064c0c90e82))) (q (q (w 0x15bc0644191806a 0x90c0bd82828193 0x1384448856882f7 0x9a416fc4cb0487) (w 0xa5412584a90e9e 0x15542518751037a 0x14a41d742f78ade 0x21e626588789123)) (q (w 0x1d443a782f71365 0x15bc2aa84a30952 0x28da064c0c904d2 0xc404b42f78062) (w 0x2c0617b874095ff 0x1d2421283f30c99 0x1a4047807f0e96 0x8bc3a1889b0dea))))))))) (q (q (q (q (q (q (q (q (w 0x1c4406487571602 0x8bc5804b0395fe 0x1d5c581808b0e86 0x138424540c98192) (w 0x132c23d874e9607 0x27842b04b058992 0x1b0423781f90fbe 0x190c43487eb029e)) (q (w 0xa941c283a10c7a 0x275e28189d693c3 0x11a40a786bf0ac1 0x95c1f989d7160f) (w 0x1d0403b86f51613 0x25c2a880690a56 0x12dc259856f0a66 0x1d1c3a782a50996))) (q (q (w 0x1e437a4b0b8192 0x156c3a083f3041a 0x92c23780f303f2 0x2c363f28a1883f3) (w 0x2bb435e89eb03f2 0xa9458586690eae 0x1d3c26580c90e8e 0x2c2e03f809695db)) (q (w 0x2bb65768b0f8e92 0x8642c786cf0ad1 0xe143a189ab077a 0x1d2c29b82c509c2) (w 0x19ec42585510ea2 0x3243a3856f0a4e 0x1f43a04219961e 0x282437a49ab845e)))) (q (q (q (w 0x1d0c04780770e96 0x1bd24d5c0691356 0x2c46125826313e2 0x8643ab89ab012d) (w 0x1d0210ccaed161e 0x14ac32849ab845e 0x193c314898a8ca3 0x266a4c5c2c5077a)) (q (w 0x132c4f081fb03fa 0x262c3a8867b0e9e 0x1d1c01086510e82 0xa436c83850192) (w 0x92c44741fd8432 0x104450087f108a6 0x15044fb87410d4e 0x1d0c0fe8757045e))) (q (q (w 0x28020fec2190116 0x1d5c11787411622 0x22c3a181fd0ade 0xb1c2bb41fd8432) (w 0x18a41d082ef00de 0x1f7c325864f1056 0x149c3a782a5070a 0x296c2fb85510e82)) (q (w 0x1cac3a182350a6e 0x15bc21280210e8a 0x7f43888a130eae 0x288c06487470432) (w 0x27aa0fec1fd0e22 0x132c3f287f103f2 0x7e436487dc83f3 0x1d3c152808f0e86))))) (q (q (q (q (w 0x1c4406487470a4e 0x1d2c2b7884b011a 0xa41bf41f983fa 0xf1422a832b0696) (w 0x212c288853508a6 0x8d420881f8846b 0x1d2c10c80c90ade 0x23438841f983fa)) (q (w 0x1d0c2fbc273046b 0x27fc4c5c08f0ca3 0x20244d5874293c3 0xf1404a808f0a46) (w 0xbc415282bd0e9e 0x1d1c10c802105e6 0x237422849ab8192 0x2bb61ad84f311bb))) (q (q (w 0x13843a885391356 0x2784208898b0ad2 0x1abc3f888030c56 0x1d5c2a086a70d4a) (w 0x7e60fe874b03f2 0x271c291800b118d 0x8bc3a081fd8a62 0x7e43a482190e86)) (q (w 0x1d042988a0c9317 0x9542e749ab8e92 0x1b1c13a826d12fe 0xeac21282b107ba) (w 0x254045800b0e22 0x1fac3a987450e56 0x26ac2a086a51006 0x3243a3874b1316)))) (q (q (q (w 0x1d5c0fc87490432 0x1d040058a3e8193 0x3240478743045e 0x7e43a482190eae) (w 0x8662b783568193 0x3260fc87490192 0x22320fcc7eb077d 0x1fdc3a7498b8a6e)) (q (w 0xe2c1d786330a5a 0x1b1c1dd82bf0706 0x111432f87eb077e 0x10641b580e507ba) (w 0x1c443a386d90756 0x1d2c01880290016 0x8bc3a1808f0116 0x1d343a987450e56))) (q (q (w 0x111603f80970192 0xf744ab8b050fe9 0xeac1b5851f071e 0x2c3a386d91122) (w 0x25c01880290012 0x1fc22287570a52 0x1122222c0c90e9a 0x207c1dd47f78fe6)) (q (w 0x112a4f0c4471357 0xfbc5784b0595de 0x103e207844a95e3 0x2252587c36b0e8d) (w 0x22f43644895883a 0x201e12b88069623 0x1932582c3691609 0x1dc50f4b1387d6)))))) (q (q (q (q (q (w 0x39437a86d9162b 0x2c5e045871101c6 0x1d2c4ab838513c1 0x1d3458b83e9011e) (w 0x2c5e22287490192 0xe7a58cc7eb0775 0x1adc31e855f03f6 0x255c1c283e91632)) (q (w 0x11143a480c90e9a 0xdbc2804b1b8e96 0x2c7e4a786c8963b 0x1d1c1b488db0469) (w 0x1902590c74907d2 0x156c4868b238952 0x1c443f786c90fe2 0x14d41f48b21011a))) (q (q (w 0x1d0c11787571636 0x1d342228749162e 0x28d43a044458192 0xb04242490d888a) (w 0x148c4e242c189c6 0x39c51c86d889c7 0xa458786d8962f 0x113403e809705ee)) (q (w 0x1bd458b83eb15de 0x11143a08749121a 0x1502587c0c90e9a 0x139c4104b1b8d4a) (w 0x96426885cf15aa 0x1fc454c855f0ab6 0x1cac1f58a630cc2 0x1d2458b87530e8a)))) (q (q (q (w 0x8dc2fd85fd0bf2 0x1d3448686f5161e 0x8de22287410192 0x17e61c183dd13c1) (w 0x271a2fdcaef0899 0x25a2fec5310a46 0x17f4463890d8016 0x8dc531c0810bfb)) (q (w 0xaaa222c4450e82 0x1132577c5730c26 0x2c12587c0e706de 0x153a590c0e3083a) (w 0x20cc5794b258a66 0x2ca63f587de964f 0x2cae24881590925 0x2cb635283831631))) (q (q (w 0x2cbe24e845f0af5 0x23c2523c1b9148d 0x2caa12fc25f1372 0x2cc6299849d08be) (w 0x2cce299849d0a9d 0xd2259ac4e50acd 0x139415f8347868e 0x116c54443499006)) (q (w 0x20fe41f84f8966f 0x21d259cc4e1131a 0x26e4146425f84be 0x1fac438898290eb) (w 0x2cee31182f09307 0xe82403c3f3100d 0xe1452b4b3d93a6 0x2cfe22d846a94af))))) (q (q (q (q (w 0xe7a5a0c8170ad1 0x15121e6c3c9079a 0x2c3454549e393c6 0x21b643685449687) (w 0xa541478247031d 0x2d1e3f686a4968b 0xeb25a4c56f08a5 0x14a45a5c3a9002a)) (q (w 0xf541eb8b48969b 0x169413980d8969f 0x3663f7841d0da2 0x774014887f0eb5) (w 0x38c31a86df0df6 0x1fbc06c86c901ca 0x23438b8b4f0f12 0x2643b7829d0536))) (q (q (w 0x36601788988133 0x2a722d2cb490f11 0x5c106487f87d2 0x10943fe83c0969f) (w 0xa5c14c891696a3 0x23ec43f49178c52 0x2d3247dc29b0532 0x2cc25a9c3d507b2)) (q (w 0x23ec3c34b5589be 0x169404c8b530f0a 0x2a7204cc3d507ae 0x20ac43f43d787e6) (w 0x179c10145a58c96 0x23ee07288f28bcf 0x27825a9c87b10fd 0x15125abc41901c6)))) (q (q (q (w 0xa7414d869b0d4a 0x1e445acc1dd045e 0xf5a5adc76f0132 0x1fa45aec6fb10f6) (w 0xa7414d869b03b6 0x20e131808296bf 0x151437d8231088a 0x2d7c31e86a507ae)) (q (w 0x2d0c29788190f0a 0xf541ec8b5b0eb6 0x2663b780990f22 0xa5c2a18aad08d1) (w 0xef21eac4cb053a 0x1e2a1ecc29b0532 0x41c1064b4388da 0x2d7e1ad845096b7))) (q (q (w 0x2ae23fdc04b0ff5 0xa645a84b618a72 0x841774b518536 0xbba5b1c2970532) (w 0x21b454e4ac5958a 0x1c41014b65845e 0x2da6353854496cf 0x2d963c283dd16c9)) (q (w 0x2aa5b5c22f0a89 0x2d0a055c24504c6 0x2ac10680f30222 0x53c5b2875b00fa) (w 0xa5c3c28a9d0c86 0x11b254ec3dd053a 0x8c42a38aad955a 0x444082878b0e8a))))))) (q (q (q (q (q (q (w 0xa5c055820d01e6 0xef25a1c07f053a 0x2d8c3c14b6593c6 0x25c314803116c7) (w 0xa6c14c83bd0c9e 0x2643b78a9d00fe 0x244e1b5891296db 0x2a4200878901ca)) (q (w 0x23436f87830e2e 0x25c01080290062 0xf7414b8b6d0f0e 0x1dbc04c8a9d00fe) (w 0xa7414b88d0953b 0x2da63f28b6896db 0xa5c14c888705dd 0x2dbe03f86af0c56))) (q (q (w 0xeac5b782b50f05 0x2bfc5b14b6f80fe 0xa6453b4b63812e 0x18ac5b14a77853a) (w 0x2dbc3c28a6f0d5e 0xa5c14d86a71056 0x832537c545153a 0x2ac5ad4a9d968a)) (q (w 0x2d161318b5c8157 0x8340798aad0a81 0x1e1414e8297168a 0x1f4055878b1686) (w 0x8c4222822f0eb6 0x2ae04c876f14de 0x194a537c2b3075d 0x128c3c646538d2e)))) (q (q (q (w 0x2d0e2c6867e955b 0x18d43254b45840a 0x1c44ae820296bb 0xeb24aec2970536) (w 0xbc04b432f865e 0x2dbe116844516c7 0x1e0c36f80e71225 0x25c01080310052)) (q (w 0x1bec1f7807f052e 0x245c28449138f12 0x1fa43c1875b03ba 0x14a414e829b15fe) (w 0x1e443b78523010a 0x1e4429486670156 0x244c3c480850156 0x244e0ee869a8a13))) (q (q (w 0x92c5b8c52b1311 0x76c0ee855f0eb6 0x18f4434869b0d82 0xfa414e829b10fe) (w 0x14243c287890ede 0x2ba2284c0ab0f22 0x2a2a5b9c6430c52 0x14ac1084b758a4e)) (q (w 0x2be45b9839c96ef 0x1e3c2008785062e 0x2dce1ee82970536 0x18d45bcc5ed0439) (w 0x2ddc3ad81dd16de 0x2b403b8249048a 0x1c5c139829d0536 0x2b606e80a98152))))) (q (q (q (q (w 0xd6c1958b730819 0x2d242b788af08aa 0xf62054c0ad0152 0x138424286890b1e) (w 0x1e34056c29d0532 0x2a429a85330f0e 0x37643b84848153 0x2a2c3ad89130ce9)) (q (w 0xa7414d852b0a4e 0x9261348292848b 0x3744c643d9837a 0x37614e829909c2) (w 0x1e4404c80a90edd 0x18da04cc5090156 0x2a614e829b03ba 0x1d14545887314ed))) (q (q (w 0x2db407c8b448157 0x2ae25780aa8a13 0x13e206ec0dd0f19 0x18fa31bc4690fce) (w 0x18fe2518783122e 0x23a23f3c29b0532 0xa6429487850b4a 0x91612285508b4b)) (q (w 0xa64175892d1515 0x17d410f48e9852e 0x2aa345c68b1227 0x105c4c640ab8952) (w 0xa6446488a3122f 0x14b453748a38536 0x8745a38544925b 0x2d1612b820294df)))) (q (q (q (w 0x80a5b6c1dd0c69 0x8bc5a24b6f83ba 0x2d643ad4b7383ba 0xf742008ae696b3) (w 0x2dde13180ce95cf 0x29da5bdc2b30755 0x151a5bec2311592 0x20543ee4b7f8462)) (q (w 0x1d125c0c545102b 0xc5a5bec78d16fa 0x12b45be4b838f1e 0x66426e4b7d893e) (w 0x66451e847a8333 0x2df41804b858a5e 0x4445c2801896fb 0xddc5be4b8580fa))) (q (q (w 0xc415b876f170a 0x25c01c874496fb 0x2043c583d50462 0x8da5c2cb7d0ede) (w 0x1dbc1ea82310cb6 0x1f45c28b7d0f16 0xa645628540846f 0x1e0c04b8021052e)) (q (w 0x2e0a11bc07d046e 0x2d621eac42b085e 0x257211bc76f046e 0xbea4aec6fb04ae) (w 0x12bc3344ac58062 0x32602c80c916fb 0x1e32068c04701a1 0x15443c84b8594ee)))))) (q (q (q (q (q (w 0xa6453f4b87846e 0x115a5c4c78b10e2 0x142403886fb15ce 0x1e34252874500b2) (w 0x77433e88691712 0x1d6c3c28a8b0f16 0x2e1c29585290a4e 0x142611b87910ede)) (q (w 0x14242998a7d0f19 0x8dc3c8829d0532 0xfec4ae450990e2 0x14242aa495d87ba) (w 0x1e42284c2370f22 0xf02573c2370aaa 0x212c3c384550822 0x138424286890b1e))) (q (q (w 0xa7414d829916ea 0x142433a82370f22 0x2e1e295855096eb 0x1e2c3a288d10eb6) (w 0x1e34299849d094a 0x142433a8ae716ea 0x8dc3c8829d052e 0x142611b87910ade)) (q (w 0x1e423c5c44f0aa1 0x1e443c582371692 0x2ab23c5c509046e 0x264c54540ab8156) (w 0x54c53b81130f1a 0x188c2e487e510e2 0x94176862d0c4a 0xd2c3c186df0396)))) (q (q (q (w 0xa645c1837306ea 0x264e02c835b052e 0x29dc341882b07ad 0xfe41fd87850df6) (w 0x146429983db0f1a 0x1e4404c876f0a2a 0x7744ae43d7846e 0x14a41ed875b0f0a)) (q (w 0x1e2c28685110a56 0x2643b7899307ae 0x16428482370f22 0x1c5c1398b508133) (w 0xd343c38b83085a 0x14243b7809907aa 0xf5625285528133 0x1e443b7856f0489))) (q (q (w 0x18ac5744245846e 0xa6417084850d12 0x14cc3c684e1053a 0xf5c412878287af) (w 0x2643a2850906b6 0x15bc11b8791048a 0x23a204cc2370f22 0x8dc3c885550956)) (q (w 0x2641bb878306b6 0x2cbc54542458a12 0x1f944388a770f1a 0x9417686250c46) (w 0xa5c14c82450e8a 0xd6c11b87910ede 0xddc3c1832d0652 0x142404c83790dbe))))) (q (q (q (q (w 0x26611b87910ade 0x1e1a11bcb850e89 0x1f9c06e42459192 0xbb604c8789082e) (w 0xbb42a9853301b9 0x2643c484170b4a 0x12ac24e823681bb 0x188c3f288711516)) (q (w 0x23a211bcae90c4a 0x1e0c11b85530a4e 0x3743c385350ede 0x1d6c43480a8846f) (w 0x154c3c2852b10fe 0x2643c4876f0cf2 0x2ac06e87870a6a 0x2ae3b782370153))) (q (q (w 0x2ac1b480a90f05 0x2a604c87890ede 0x128c16b853515bd 0x14a403d88588157) (w 0x2044868a3e81bb 0xa6c14c8245046f 0x1a943f580990f12 0xbb616e83c4848b)) (q (w 0x33a194c081012d 0x2d4c3c4432d80f2 0x26605487910132 0x2a43c882450a81) (w 0x1e445ac80990f0a 0x232204cc76f0152 0x20442c40a9944a 0xf5e0478098848b)))) (q (q (q (w 0xef2284c25712fd 0x1e1c14d8299144a 0x4bc0b2450d87ae 0x2b404787868a2b) (w 0x2b604c867b0f1a 0x1e422d2c07f15fd 0x2b6056850d8a1a 0x1b7e545886110fd)) (q (w 0x105c451863f0f19 0x14dc36f8785111a 0x2b404c829b0532 0x18fc05487908c7f) (w 0x18d2054c29b0532 0xf5c3c3463f83ee 0x8cc5b440a98152 0x1b7e2b7855087af))) (q (q (w 0x2640548a590f11 0x8417787828153 0xa5c14c80971136 0x1c41f983a28e2f) (w 0x1c5a3b7c2970536 0x21a43b786fb00ee 0x2b4545867d0c56 0x14a43c2852b0eb6)) (q (w 0x84a054c50d0152 0x10da056c0810a62 0x128c334450d861a 0x2c00a80968df7) (w 0x1dbe0718af08e2f 0x2c8a3c1c537115d 0x14bc109478b8a6e 0xa6453e478d83d6)))))))) (q (q (q (q (q (q (q (w 0x16ec09447e7853a 0x21fe083878c90c3 0xc5a451c7ff043d 0x11c06648e98f5a) (w 0x6cc27840478806 0x41c0f6820e819b 0x20f60e7883c841f 0x2d924aec53b0455)) (q (w 0x14e416d4993870a 0xc2253bc493092a 0x212253ec3250792 0x1a32545c26b04e2) (w 0x2c342344aad88be 0x1bc2c04ae78996 0x2bc61f488bc95d3 0x157c2ae858114f9))) (q (q (w 0x221612b8884965f 0x112a5a8c2550abd 0x2ab25a9c36b01ca 0x29ec07e4aad8942) (w 0x17442e7857f0b62 0x87c00f83bc96b3 0x1ac435285f50fd6 0x1c3c472872e96cb)) (q (w 0x3bc076808d011e 0x23cc2e2814a96d3 0x1b5c39580e50396 0x3ac0768029005e) (w 0x2da439a84170042 0x15d40e5814a8b8b 0x17c45b4c72b0297 0x1b5c397821f005e)))) (q (q (q (w 0x17143878b150116 0x3bc07680970042 0x2da436b45c581d6 0x87c014802f0be2) (w 0x22c04b872f0042 0x2da607580ef01da 0x1c3c4728a0d0e5d 0x227439680ed16d2)) (q (w 0x3ac07785c50de6 0x1bcc44e872d0a56 0x3bc2b787370b8a 0xc9c02045c581d6) (w 0xc9e03485c48083 0xefa472c38512e5 0x208e1628a4f1046 0x7ac4b9c07d1011))) (q (q (w 0x2bae13e8aea96d3 0x12225bac41d088d 0x2e0e07880ed058a 0x1ce45c2c4cb08d5) (w 0x2e265c1873b093a 0x263420e808b0e1d 0x138424386870d9a 0x296c39b80f101da)) (q (w 0x14dc49e4b8b8e76 0x1bcc1f7855a971b 0x2a1c0a787e90d7e 0x2e3424e87390996) (w 0x14ac52d87371716 0x1f845434b8b83d6 0x121a3f0c7390996 0x2e3e39d8b8d89c2))))) (q (q (q (q (w 0x2e4607880ed093e 0x2a1e39c84cb150d 0x1a9443887e51722 0x2e2c39f85410d4e) (w 0xa9446387329723 0x3c4075846d053e 0x2e4c5b487389727 0x18d41c18b910e62)) (q (w 0x3bc2a086a70fca 0x2e465c5873f01e2 0x2e4e2ba86ad0a85 0x8340b2812b1221) (w 0x1cf403e8105005e 0x161435341059722 0x2e461c286348257 0x3c407785310e66))) (q (q (w 0x2e5e1ee8818972b 0x1bcc4f8873312fe 0x844125851904c6 0x2e2c39f81eb0a16) (w 0x284c40687329733 0x3b421288230e62 0x1cca406cb8b0e7e 0x203439d482393ee)) (q (w 0x7ac13e822b0262 0x22c387808f0e6a 0x20365cc8b690e72 0xe0c2128b5d0775) (w 0x1c3c07880ef101a 0x203604787350116 0x14ec098827d0455 0x203603e880c8263)))) (q (q (q (w 0x1cd429884191045 0x22c04789890e1e 0x244402c873703d6 0x4143958b8b0e7e) (w 0x2172082c80d0e7a 0x1f439a8911172a 0x1a9c406873d011e 0x4145c5873f0a92)) (q (w 0x3c40768b8c820b 0x208e2918212901b 0x151c4c4c9130d61 0x24b25aec0ef01da) (w 0x117c55c4b8b871e 0x2e3619182ea9573 0x15a25cac10102c5 0x170c5134b998bde))) (q (q (w 0x236c046870e944f 0xda4082872f07d2 0x216404386f28e1f 0x21e29583dd07de) (w 0x1c3e38782370e65 0x1f841f480870e65 0x154c38787310952 0x1cda043c5350a56)) (q (w 0x21e2958087132a 0x14cc387c80d0e75 0xe1439988af1737 0x3c407788710d36) (w 0x2e7433a846a973b 0x2e7607880eb0996 0x1cc402c868b1705 0x1274254872b0e76)))))) (q (q (q (q (q (w 0x19a407780ed0956 0x41439780870e6a 0x1a2c5ce87388d17 0x1a2e2b780870e6a) (w 0x2e4607880ef1721 0x11ac33a88711019 0x12a439d87390996 0x2e7607880eb0946)) (q (w 0x2e7e07780ed043d 0x17c43f286871711 0x2e2607880eb0bda 0x2e240828b9f0e5d) (w 0x2e7439880870e6a 0x1a24315890e9713 0x231a344cb83058a 0xa94399808109c6))) (q (q (w 0x19f431582f3053e 0x127439c84cb08d6 0x3ac01086890e76 0x21c39a852b01e2) (w 0x1cc4345873706d2 0xca439944e3973a 0x14040a482f3054a 0x19f43f2862b0d22)) (q (w 0x3c407584cb08d6 0x1a2c39b8b8906d2 0x138e2718b9d0e62 0x52434784e109fd) (w 0x1cec5c1868910e2 0xda42718739093a 0x1cdc04387351712 0x138e5ce87310d16)))) (q (q (q (w 0x1cec26589cb1705 0x1cac25584a50e72 0x3ac5ce873109c6 0x138e043873501e2) (w 0x1a2629989170e75 0x159c4c68b550e75 0x2034445873a9397 0x1b2c5308b910e66)) (q (w 0x138c04387350d92 0x2e2620b8566901b 0x14ac40686890aa5 0x1cdc27180870e6a) (w 0x1f45b140878d16 0xa944c28a1889c7 0x3bc07689128d13 0x1cfc082872f0462))) (q (q (w 0x1ac42a1468b810e 0x138c39582310d16 0x21c39f81050e5e 0x4160958542810f) (w 0x65a345cb5d0e5d 0x11d423c802f0662 0x14bc12e820e832f 0xcc601c8168841f)) (q (w 0x1ec10382570de5 0x1cb407580ef00d2 0x52c2f8480d810e 0x8401a821f0dae) (w 0x3ac07780ed012e 0x124c1a982da8297 0x26165b1872a8daf 0x2034043872d0466))))) (q (q (q (q (w 0x24344484b9d8bc2 0x20345ce873f173f 0x18d41c187330bc2 0x1cfa5cec0ef01e2) (w 0x2aa25aecb9f16ba 0x1ac42e48985110e 0x171442749858a8a 0x1cbc4c2873f0a52)) (q (w 0x1ccc4068b9d16ba 0x3c431a83830bc2 0x12ac543498581de 0x2d7636b868c9553) (w 0x1c3a5cec9851431 0xe0c1d6470f8946 0x20343f0869b07ba 0x2a1c33f86750b1a))) (q (q (w 0x1cc45c1873b093a 0x3bc5cd888d0e1e 0x14a44c2868301e2 0x1c3e3998b9d0e7e) (w 0x1b2420b89cb0fc1 0x1cc24c2c70f07d2 0x1cda3f1c7390fc6 0x272e5c88669130a)) (q (w 0x2e443874b9b8e1e 0x1cac116821e973b 0x1a0c5c1873b094a 0x1cb407780ed173a) (w 0x52a5c1cb9b010e 0x8b42c6820500d2 0x12bc543872b0cfe 0x3bc5c187310952)))) (q (q (q (w 0x21c3968b9b01d6 0x151c5c886a68297 0x52c39f822f0e1e 0x17b20a5c0870e5a) (w 0x52e387814b1722 0x3c407786351431 0x17aa50cc70f070a 0x3bc12b807107e6)) (q (w 0x17ae043872d01d6 0x12bc39c899b0e61 0x19a433a8aa88e63 0x3bc1f487370d36) (w 0x12bc3f14aa981e2 0x2aa44e580eb0956 0x286439f870f070a 0x3bc31a89848fc7))) (q (q (w 0x286439f838501e2 0x18d451349858e1e 0x15bc02c89d1037a 0x17ac37989850e6e) (w 0xe14078873d01de 0x1cbc50c873f0e1e 0x52e3f1872b0296 0x8121f3c3e71501)) (q (w 0x1cb407580ef064e 0x1a44b54327810e 0x1bce125828e8bd7 0x53c543849d171d) (w 0x3b42ef85e510e2 0x23c39740f181e2 0x12ac395822d0e1f 0xeb41ee873d8fc2))))))) (q (q (q (q (q (q (w 0x212c078880d0b8a 0x14a41c780870e5a 0x14d4446814b0e6a 0x1ce22e2c14b0e6a) (w 0xfa42ad84cb0c82 0x1cd429a856f0e6e 0x1b0c2e287330296 0x149c54347e38b1a)) (q (w 0x1532406c5e5029e 0x52c39a85350fc6 0x1cf2078c0f1101a 0x1cb42b7873707d2) (w 0xc9c0a58735010e 0xc9e2e2873301e2 0xc9c42585270e61 0x1ccc0a5873501d6))) (q (q (w 0x6f44de454d8b8a 0x1cec2a6824b052a 0x149c39c80ed094a 0x52c39a83271096) (w 0x1cc60de82948a9b 0x8b4100814d0496 0x1534395808f0e5e 0x149c543867f0b92)) (q (w 0x3ac07780ed1096 0x21c396814b0e6a 0x1f82075c32701e2 0x154c39b852707d2) (w 0x52c39a85350cd2 0x3ae07585c50e66 0x52c39a808f0d15 0xbf2076c0eb0e7e)))) (q (q (q (w 0x1c3a077c2b70062 0x1cfc0a58735045e 0x3b4043872d01d6 0x34c00883aa810f) (w 0x3b642a820081d7 0x3aa078c24b0529 0xa74317414b8496 0x153614e8602864f)) (q (w 0x11722e2c29d0c3d 0xcd40cc429d853a 0xcd629488588333 0x2caa122c5310489) (w 0x98c196445d8a66 0x180e25d8a7c865b 0xd2230fc3f11555 0x145c24c43498846))) (q (q (w 0xd7c1a44495892a 0x126600a82fc8693 0x2342317c0f910ad 0xf5e1eb868b88b6) (w 0x244a31fc63f0741 0x1cae08e870f83ba 0x7742e087ed043d 0x13d4235472d823a)) (q (w 0x534397c72b0cfe 0x3e422d811d0e5a 0x1cbc4f4472d93d2 0x1cbe22d811d029a) (w 0x8e42e7894b0a99 0x15ac2b3818d0356 0x18043678aa70ab6 0x192c2c787f10c6a))))) (q (q (q (q (w 0x2640f280650fbe 0x1960438385042e 0x15ac0c6823915a1 0x1fc43678aa70ab6) (w 0x1cce043864b0b1e 0x17fc1e780b5013d 0x15ac2b3823909ca 0x1fc4367859d154e)) (q (w 0x192c2c788a10e66 0x85c04c80650fbe 0xa841528a23070a 0x1adc31e855f073e) (w 0x18f2032c3851632 0xe14032839d1632 0xa94465839c80cb 0x21c577409f870a))) (q (q (w 0x153e29b854e8b3b 0x1cce3f687eb1145 0x1cd61028b4308d9 0x141c2af88f9131d) (w 0x8e411d821a8e6f 0x1cee48c84868e73 0x116c39ec2c50909 0xbac1c189748e7f)) (q (w 0x18ac35287eb0772 0x1f2c18b47e18d5e 0x203616383bc8fc7 0x2b9242ac2c50779) (w 0xf8c1ce48598a06 0x21c2c0859d0612 0x232e0f2821e9147 0x20ac1f889070739)))) (q (q (q (w 0x165c03948d18fe2 0x3fa489c0870ae6 0x278c3ef49198306 0x25d60408b6292d7) (w 0xfbc1b580e70bf5 0x107420b871c930b 0x278e56385409397 0x27fa4f4c4cb0d51)) (q (w 0x289e2128a1984e6 0x1bc253ec7f113d5 0x1b4a540c6d501ce 0x2a0654080e301ca) (w 0xdbc3cf89b90dc1 0x1bb418b4a8786d2 0x110c40f87de9553 0x69c27f481f87d2))) (q (q (w 0x1f943184ac7833a 0x18c41cd865695a3 0x1a9c2c687e50b0a 0x8cc26585430d62) (w 0x235646a854495df 0x2122595c22f1701 0x11b42358323099e 0xb5c1c9446d810e)) (q (w 0x107c2b343938a72 0x188631082ce899f 0x21b61ee886d073d 0x21c20f84231091) (w 0xde41ba83169687 0x143c28f83b086f3 0x235e46b86a69703 0x26fa01ec0870079)))))) (q (q (q (q (q (w 0x21c4a549bf810e 0x19b6043866c9297 0x15ca459c0871165 0x21c0014573810e) (w 0x15de04385768007 0x1602458c0871161 0x21c2bc4581810e 0x15fe043857e8af3)) (q (w 0x174a2e8c0870ba1 0x21c2e745d3810e 0x15f6043857c8b9f 0x1b1a0b9c08702e5) (w 0x21c42446c7810e 0x2a860438aa09093 0x2cba545c0871515 0x21c5744b2f810e))) (q (q (w 0x21e0438b5895d3 0x2d6625284ab0f8d 0x21142a985330ef5 0x2e3e01986ea9707) (w 0x2ae25c8c3d1086d 0x15fc2e84ab9893e 0x1ecc07c874a9737 0xcc62578330973b)) (q (w 0x13fa2c8c5730b21 0x1f0c18b4ba186d2 0x105c4fe8b889747 0x2e9e2c08308974b) (w 0x151a5d4c2bf05d5 0x14142434bab8466 0x2eb62fa8871043e 0x13ac1388b99119d)))) (q (q (q (w 0x3e41024b998242 0x59c0048162975f 0x26c64d884689763 0x2ece2ed865907ed) (w 0x43c23b43cb8796 0x159c19e84f8821f 0x248c352880309ca 0x7fc2374bb58d5a)) (q (w 0x1a9c41587e50742 0x122a5dbc2a50a82 0x1534163812309d6 0x2124184863315d2) (w 0x108c15f83b88247 0x3b607d80ec9773 0x2e9a07dc7f10d71 0x1fc1d54bbb8542))) (q (q (w 0xbea5dfc2b5177b 0x3e45714bc1800e 0x277608989dc9787 0x2f162998289170d) (w 0x55438580211131 0x53c02c85c910ce 0x2f0c32b87c30cfe 0x1d5426582a501f2)) (q (w 0x128c25287ad0f3e 0x19ec2aa85290fc6 0x14cc5e2876b0aa2 0xc54189830f037a) (w 0x27a455448678512 0x6f4577875503ae 0x1f5c18a8313061e 0x28145b549e990ce))))) (q (q (w 0x4bc3dc877f070a 0x130c253849316c2 0x23fa502c7d7098a 0x1ac4353858d1056) (w 0x1d5411980f90a8e 0x282a47fc7d7140a 0x23fe3eb88ff0a72 0x2816038889b0e15)) (q (w 0x23fc1ee8a2b08a5 0x219c3eb828904d2 0x27a64f4879f140a 0x1d5422b823310d9) (w 0x281414481d706f6 0xef415e80ee90db 0x2d843dc863d0fd6 0x3be26184c5093e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510701574),(6,114361021636744),(30,3166850113202627131669033295454382120826470417),(32,1207024626472026125),(34,7674638263315883761806),(35,8301958157414907936913),(44,15099961385),(47,66800826171962781559038094),(48,262473514794756239832910438466),(50,3468402264857574449207),(65,12148088989),(67,3456759802112509794809805772585385953121837074),(76,1491011),(77,12101424440460393652241),(78,60479448416304),(79,30528771538038851413549064),(84,67),(85,75264155684704446714396840),(86,117110136520868),(97,17181409343),(99,981902380337037398),(100,136904298799161),(102,16040706225),(104,8117490733720444027025),(108,1384605),(110,1121517267924459677),(117,990909028627619988),(118,36573732555892189389275181),(119,12581737931191308853330),(120,17181311037),(125,229253879136285),(126,1315106069726691365),(127,1315106070263595045),(130,66527701991480),(135,1062977070777794733),(145,2194612942272303310653909368070985887322629674280457437205),(147,10847144907794660253702),(148,10847144912193109417990),(149,25300926556),(150,8634116660276118233255),(152,127005875388591),(165,990909026547171389),(167,3481957),(172,1121523314164293729),(185,1769972931565568044),(189,7047507516554260758684),(199,1053947328648847525),(200,13490094225),(203,9003056068993060511908),(204,1941645),(208,1612345298225864751),(210,11437233557518980341775),(212,959379434061930644),(214,128452426897000134244352014),(221,1153050159615303825),(244,15089697890763104739346),(252,227055460081734),(254,14295670921),(262,103366241058964),(263,125906632220841),(266,103366241099924),(268,16711950549),(282,118208774602782),(283,14430150837),(288,15975159623998677336090),(289,59380540620860),(290,120960709206197),(292,17181311039),(303,1153050158138892433),(306,9445746370773809078420),(317,128655679651999),(328,140750106263615),(334,213861857525859),(340,1459212463857270853),(341,1459221259950293061),(342,1459221260487196741),(343,11363739315200122454036),(344,210012559884319),(352,1612345298024783945),(358,12027664488512367419431),(359,12027736546106405347334),(360,12027736550504854511622),(367,56631627333692),(374,74357424408490929508958408),(379,1646773),(380,127557309112518),(388,15053020595190753755202),(403,222108194734179),(404,14295670920),(406,120958427046042),(407,73752740119739232385466516),(408,1121506819946389668),(410,1121517267924459668),(419,1022653928924204386568060395590),(420,227054990254153),(424,14966915271),(427,17181909205),(444,1053966022494265489),(457,1040455223679312073),(469,120960574849172),(473,1396149973103861813),(485,2150173130585244568318257590927387),(486,1531276106215890964),(487,15495688410864638640154),(490,1121531563521925289),(491,4464575992129231691817),(492,17180385329),(495,1585320401255964704),(499,1585320400853245984),(516,123160135106716),(519,1697910392141512736),(546,11274756136),(558,9187550532977523703905),(566,59152795997940253360276976861945643044),(568,3800358080443094016008),(571,1062977070777794724),(574,3456759802112509794809805772585384853140291590),(582,64078824472298022133989436),(586,1071984270166769830),(588,1044945627757322376),(614,1657385142790520909),(615,210014103625815),(621,15906668716),(622,15906472108),(625,1482921),(631,16040902862),(632,16040706222),(644,66526627930141),(646,1008928925903593630),(650,8560329682331811217544),(678,218259904036963),(679,1153058410180968631),(682,17181909224),(683,12950091770787864870978),(694,1720435537305067551),(697,213859440934918),(698,3481897),(699,216058464190470),(700,218257487446022),(701,9187541525778134745284),(702,1751958533056086060),(703,222655533957126),(704,224854557212678),(705,1603340847750471748),(706,27985281116),(707,53332153114694),(708,24764162104),(709,23690420280),(710,3547445),(711,3514711),(712,145689720012806),(714,3547409),(716,3252501),(717,3350805),(718,30225949719762043970666502),(719,3350811),(720,3514653),(721,3547421),(722,1745097),(726,3318049),(728,3252517),(729,3285285),(731,3350821),(733,3252519),(735,3350823),(738,224307217989731),(739,12752126013),(740,3547433),(741,14757656497436332810258),(742,14905230450026009223186),(743,1783483730447679532),(744,1819512527466643500),(745,1842030525603495980),(746,15384863813639971684378),(748,15495544278082228994074),(749,14352044320389790793794),(750,14499618272979467206722),(752,3416373),(753,3121461),(755,12580949705037439189012),(756,117111142907997),(757,120960573808661),(759,3137847),(761,31133049957879183223218214),(762,3547447),(763,968366283089698856),(764,8154411193433619882016),(765,544988887400448032),(766,14295670932),(767,14942340130748496445506),(768,15385007946422381330458),(769,15053034108739421585474),(770,14314948152665208881180),(772,3350845),(775,136901815623861),(776,3187015),(778,3252549),(779,3318085),(781,3252551),(782,3318087),(783,229254953082957),(784,15053002574194771812358),(787,486428896494166033),(788,3481929),(789,3514697),(791,4464566959640202780692),(792,881506399244252696448139075604),(793,14610298737421724516418),(794,229254751731762),(795,4058770140507771895876),(796,9003042556542897651821),(799,1032544755074619082245658812453),(800,136905708339429),(802,12581134368566422183977),(804,1121496924677243028),(806,423388948346871828),(808,968373986717589544),(809,1544768760807088178),(810,940908182781512208340897988668),(811,13134568224770857803817),(813,13490266260),(814,126034243243405744561102889),(819,134154714497172),(820,16712007905),(822,51177427936563469323099978281175384070),(823,1117012568181407864),(824,454896551471783977),(825,8560329705973257527462),(827,671083079225802781),(828,136904768676053),(829,16711999717),(832,3726683706233366847517),(834,24092983358),(835,3481959),(836,6678266345769281429577),(837,13134545706772720951337),(838,8560329705973257527465),(842,3022969),(843,1950092727270432818),(845,227055728476210),(846,1724912745901908018),(847,544983387359059999),(848,3800421139085892427805),(849,1396182409099534389),(852,544994933439070225),(853,16040648878),(857,1396182408629755935),(858,544968543952085012),(860,208912914022429),(861,8486403092793753395252),(866,140750240473255),(867,14648255077280830267458),(875,609136625549358436973268230310),(879,136905708437729),(889,17181425725),(893,136904701649097),(903,1950089428668424230),(907,197),(917,15975344269384107860009),(918,108202661339682847685255209),(919,7261835529744121306507266079662116),(920,17181409329),(921,15237433991081576816678),(922,250093509127236798688449036308),(923,3394583748519655612436),(924,11437256077716543168550),(925,886458763938100011655152197670),(926,13208364209366475923529),(927,13208364209366677250121),(951,544988887534264349),(961,140754200207543),(965,136904567234743),(966,1031424932129833108),(1004,12618036868861838114889),(1005,125356406054964),(1006,210013029589023),(1007,188022797295701),(1008,62644818754065449564296782821318008902),(1009,1026940575633997924),(1010,3416421),(1011,24025817155),(1012,134152566751389),(1013,3383639),(1014,3383607),(1015,210013230915615),(1016,3416445),(1017,3121505),(1018,486442092378947664),(1019,14056855885013754445856),(1020,25636429886),(1021,8117549289861515813012),(1022,23019110462),(1023,188022797295667),(1024,1531274456680013844),(1025,3383679),(1026,3137917),(1027,423385098378190877),(1028,125906229543060),(1029,1098995421161267348),(1030,1540278906820042759),(1031,3121521),(1032,60480388038736),(1033,1612349146651205702),(1034,207264250519583),(1035,25703686200),(1036,120960574963893),(1037,14094969937729558528048),(1038,187473041481813),(1039,436900846740611152),(1040,495449291633688608),(1041,1098994319703179412),(1042,140754200109225),(1043,9445552713788258058294),(1044,9445444600455944798238),(1045,3416405),(1046,2892117),(1047,73753182891143743537709225),(1048,900801844728102964),(1049,3514721),(1050,3449173),(1051,240188780772708476631948460052),(1052,56631627317286),(1053,81919253839900),(1054,128655344148649),(1055,210563859578960),(1056,3023207),(1057,3800421139085892231188),(1058,136905574121655),(1059,1040435979809603759),(1060,262470492037476332793191841836),(1061,140754200461527),(1062,1153045214363574429),(1063,140754200461495),(1064,1121531563521679529),(1065,126455917699124),(1066,1540287703248683081),(1067,544965795038658580),(1068,1603336998251765833),(1069,1153050160085262481),(1070,1098981675453816980),(1071,210474592166826171374978236436),(1072,14647174191377277050886),(1073,30528992889958886600376340),(1074,29319845709414273399390228),(1075,1121525515335229617),(1076,3514709),(1077,3449209),(1078,39050636416052353923804680145123033141),(1079,1044961022799683748),(1080,3383655),(1081,2941285),(1082,1053946779027325073),(1083,3137895),(1084,60479918030896),(1085,2793593),(1086,1044934630963486856),(1087,1031424932129874068),(1088,3121529),(1089,20737392700),(1090,208913719271453),(1091,1212425),(1092,106389051217826614903808017),(1093,136904768807125),(1094,136905708339413),(1095,25503178812),(1096,1121513419298078868),(1097,3121463),(1098,53329870970909),(1099,118211727753246),(1100,1286280),(1101,1646749),(1102,3578920581019199635485),(1103,1098995421161226333),(1104,3449175),(1105,462801633311871895403208335080766761484294),(1106,1724930340168548422),(1107,3449161),(1108,29319919473868721810046984),(1109,3468267139824309649446),(1110,1896059428487610376),(1111,140754200477909),(1112,32039670540121858879537158),(1113,262474420603587145679918915602),(1114,73753109117679898526843076),(1115,32643948860874751408914468),(1116,25502195804),(1117,486442092378849357),(1118,27985150012),(1119,23690182716),(1120,436899746759016480),(1121,11363464596172743024676),(1122,136905574113481),(1123,117112082825397),(1124,1540284404713799750),(1125,1396146674501730323),(1126,1098977826827305021),(1127,11437260579666835972134),(1128,229253879316557),(1129,23690199102),(1130,66526627987512),(1131,13909331475868269846596),(1132,1724931989905834064),(1133,436899746758975519),(1134,1711491568358785132),(1135,89464237146016167670128678),(1136,12544222866021097578525),(1137,3468240117676453969951),(1138,3800484190580992712740),(1139,125356540272694),(1140,981901280825409620),(1141,436900847075950624),(1142,170980367065158),(1143,1544765462205055014),(1144,1153050159279759517),(1145,1585320401456857105),(1146,8523364145387318870070),(1147,12544240884268099321929),(1148,3121493),(1149,1585320401456848913),(1150,3578920582118912606239),(1151,5030619483346960522644732590333972),(1152,125357748232264),(1153,8412616116498780954676),(1154,8412616117598292582454),(1155,208913383923781),(1156,1098981675453816996),(1157,6641476438213530296372),(1158,1613972),(1159,1477234008990990344),(1160,128655545508014),(1161,2435204420304856301574),(1162,382836758209249309),(1163,210013633912919),(1164,1315106070263636005),(1165,414377900465684500),(1166,486439342995816468),(1167,486442092378849309),(1168,25501802541),(1169,3481969),(1170,32644576221334235246886944),(1171,194071050715184),(1172,12101519022650443767878),(1173,1855527031841275972),(1174,1031441426750709908),(1175,2924841),(1176,134153036554421),(1177,109960827248721),(1178,990895282651824273),(1179,12544222866021097775172),(1180,12751183921),(1181,26297162157929036849233958),(1182,136905708339381),(1183,6715317457704702353462),(1184,1396146674501853222),(1185,954849988931477588),(1186,1098995421160382485),(1187,900818888030822452),(1188,9187586561771118952500),(1189,33551491928950896100589612),(1190,188022327394355),(1191,27985223772),(1192,89464237146016167200342024),(1193,990895283725639828),(1194,125908847075476),(1195,963862685744357416),(1196,28723347516),(1197,68916667879370493281443924),(1198,1040435979809603750),(1199,2810153),(1200,2548009),(1201,8117553784115361456276),(1202,59380540882992),(1203,59379936518185),(1204,1013430876867526815),(1205,544987237797503032),(1206,9003056068993060470893),(1207,15975132595802635288612),(1208,1098996520874180756),(1209,15369412786),(1210,14295670953),(1211,1747442840008982597),(1212,15200572027032037662761),(1213,391859900852183060),(1214,47834460495901),(1215,8120926268),(1216,74357129206533206764601396),(1217,1860047126156468294),(1218,544988886124961809),(1219,1531271707766267924),(1220,1697887849535651878),(1221,136904768659639),(1222,25636429918),(1223,1531270608053313556),(1224,136905708282069),(1225,544983389372465208),(1226,136905574064343),(1227,136904298913973),(1228,3121509),(1229,454910296508039204),(1230,9076811512392852299974),(1231,990895284262510740),(1232,16376307922),(1233,128655545450653),(1234,9003074083391569952837),(1235,1477234008990973960),(1236,1116992775226073129),(1237,194070111248466),(1238,99515734925349),(1239,126037453485803870320500804),(1240,32644723813290777401393160),(1241,56631627333680),(1242,140754200223957),(1243,13209409044479287541798),(1244,128655344148625),(1245,202317388111920),(1246,56631627218982),(1247,262474421378404452066816032809),(1248,226506777952304),(1249,74357424264358147099336872),(1250,1098977826827305097),(1251,16376045746),(1252,210012559826975),(1253,117658348167263),(1254,196270208417840),(1255,140754199961781),(1256,1153050159749660829),(1257,1535786853340037188),(1258,187473981046844),(1259,32644649999299481734447124),(1260,3449189),(1261,12617908287),(1262,9076870067985173766183),(1263,15053020599039849799746),(1264,3579091739247999860768),(1265,544979540276445192),(1266,210562785665106),(1267,1116992766971650089),(1268,581901642232106592049111408693),(1269,25502195772),(1270,25502916709),(1271,544992186069606473),(1272,66526158225437),(1273,3137657),(1274,66526762426450),(1275,66526762426453),(1276,24696938544),(1277,936859236700323909),(1278,210562785665109),(1279,8120942654),(1280,12617949321),(1281,103366240018453),(1282,1058456419055345685),(1283,544986138285875220),(1284,544983389372129300),(1285,8670933551490374737940),(1286,16376062133),(1287,3800421132487144644616),(1288,1098995421160833161),(1289,66526292647967),(1290,9150296695277598974007),(1291,12819169447),(1292,66526762164255),(1293,126458065182804),(1294,140752589668433),(1295,1212561),(1296,1117021912418426921),(1297,47834460512287),(1298,2809977),(1299,66526292402207),(1300,12684566620),(1301,14966267966),(1302,59379802570800),(1303,5030646720144626139966433471561894),(1304,68010268689592899077767324),(1305,12617949341),(1306,1482909),(1307,1482888),(1308,1482897),(1309,1477220814515478536),(1310,124806717800596),(1311,118211795779765),(1312,17180385341),(1313,1153056756819443887),(1314,16577388725),(1315,1108016912255041711),(1316,1612349146651205670),(1317,129204898177109),(1318,129206844842105),(1319,13208332683068834390054),(1320,1531274456948449300),(1321,963849490866249769),(1322,954842291477291049),(1323,463918596079820838),(1324,136905574064311),(1325,136904298651829),(1326,12752224305),(1327,900799095143538729),(1328,3449191),(1329,1745077),(1330,1396149973103861779),(1331,202324166148144),(1332,2023637),(1333,1531270608053510173),(1334,136351723749462),(1335,544969643530838066),(1336,436900847075967008),(1337,1396161518378614839),(1338,15237501552774313713714),(1339,71939646596776409689555110),(1340,936845490053587080),(1341,11437233557518980292615),(1342,27985223740),(1343,196819494412358),(1344,711654512695975969),(1345,210013029621791),(1346,24696938576),(1347,900822191934546001),(1348,195719848542276),(1349,262470492037476332793527459884),(1350,25502244924),(1351,1711493216954122300),(1352,136354475770032),(1353,229254953181269),(1354,17614096554156082120650568836170743836),(1355,11437233557518778941471),(1356,208913383776285),(1357,25635987503),(1358,9445786911418336108692),(1359,1040453574143418569),(1360,3099395317541934088198),(1361,195720251220004),(1362,93693817303195487094300710),(1363,25502244956),(1364,981897982155816976),(1365,1878056576125411405),(1366,1040457421293019305),(1367,4464598511229094789156),(1368,1459212464192815173),(1369,1603340847884836932),(1370,1603336998922854436),(1371,25636462686),(1372,9076870067985376272585),(1373,1603336997244870692),(1374,208914457436205),(1375,208913987674157),(1376,12101501004952929615880),(1377,1860043277731512370),(1378,114362699792580),(1379,202315508604967),(1380,24093073464),(1381,1531274456948449348),(1382,1932097572630560800),(1383,1715930838434857028),(1384,1032535084037069089985832230932),(1385,2941239),(1386,14942340134597927993410),(1387,14610298741271156064322),(1388,202316918161456),(1389,1008921229187940551),(1390,1878056576460955716),(1391,74357498236005667501949096),(1392,8620910554218544978298013603348521),(1393,454916894383218724),(1394,1603336999258398793),(1395,66527232278596),(1396,15089819494550180372486),(1397,1107986125593895081),(1398,1711491568357990481),(1400,229254684647484),(1401,1585320401457348681),(1402,756684461185761320),(1403,56631627595824),(1404,1153045213558153375),(1405,59380540866640),(1406,56631627579472),(1407,1646740),(1408,110512193306664),(1409,196819494158374),(1410,544988887534608416),(1411,3984951637365871902780),(1412,32644723754741232325337108),(1413,1745032),(1414,2924665),(1415,1585320401322614801),(1416,25703448636),(1417,3579091736499086139412),(1418,1286289),(1419,6678478012749254500381),(1420,227055460081746),(1421,3375225),(1422,1657384043010195473),(1423,25703522396),(1424,544988886124978205),(1425,136905708314825),(1426,1153058410180968679),(1427,1932097572764876873),(1428,227055460081749),(1429,544987235649757215),(1430,207272102576215),(1431,940866469896341487660124225542),(1432,1121527164602982497),(1433,1153058410180960485),(1434,25636356175),(1435,195719982784580),(1436,59380540883024),(1437,1855527031841275912),(1438,32644723813297375276466196),(1439,1603340847884836900),(1440,66527835963448),(1441,262472003526792244406432153644),(1442,11363446580124630360084),(1443,3088695),(1444,136904298971356),(1445,134155184283858),(1446,136903963353298),(1447,108314513285268),(1448,208913383727149),(1449,12986944728737324982289),(1450,1121523316177100897),(1451,3579082729299630088221),(1452,1121524411662123108),(1453,1031427680908943508),(1454,4990047236500344315685012268982438),(1455,123709958094929),(1456,8781695141208057897161),(1457,1384596),(1458,113944468601473584639393799),(1459,93090424327065744601137181),(1460,15369429173),(1461,206716306645045),(1462,1878054926186635317),(1463,11363464596172743024660),(1464,136901815607474),(1465,11363739315200122396692),(1466,1585320401322639391),(1467,990891434361176212),(1468,1873531533605134386),(1469,1031445275242733716),(1470,136904298799273),(1471,206716306645033),(1472,1022438075987951764),(1473,1121530463203934262),(1474,195719848542244),(1475,140754200477877),(1476,210014103674967),(1477,1031442526463664276),(1478,12101555048698482335814),(1479,1035920832222511120),(1480,1008928926910234782),(1481,19932323896),(1482,8560104498502420471974),(1483,117112082702429),(1484,463901551636160559),(1485,32038969451239472898392070),(1486,8412679160296561352741),(1487,136903493566612),(1488,1657385142522028080),(1489,1008926177124515936),(1490,60479649800277),(1491,32039854985043497655091206),(1492,12101455969506814402628),(1493,206716306628649),(1494,130881457479341079869710374),(1495,93091014604860055328464916),(1496,127555161366694),(1497,2150173130585465956269840052797468),(1498,25300926543),(1499,299614134230816775455837233205),(1500,1540278906820091977),(1501,2150158272886700121074969509773318),(1502,14765695172),(1503,14765695177),(1504,936859236700815509),(1505,3726679198787327926313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc0ab850b0925 0x3bc1d0829f08ee 0x1ee41c2886d03b2 0x5e424f8a0516c2) (w 0x1314260817d0986 0x219c3eb89e90f96 0xdfc515845481df 0x11d2436c313061e)) (q (w 0x21b24f4c473002e 0x3bc43387d704d2 0x13044f4486d8512 0x23414149e9898a) (w 0x285c24d82db1496 0xc4c0bf817d0986 0xecc3bf4a17898a 0x17d41348a170a76))) (q (q (w 0x1d5411985490d62 0x1f5c077886d03ae 0x93c42440ef90ce 0x12e4273897f082a) (w 0x134c22183450f1e 0x2e8428083e909a2 0x1abc35688331246 0x6f4543854910db)) (q (w 0x1d54119879f02fe 0xc4c5d188670fae 0x150250bc315061e 0x75c554836b10da) (w 0xc4c5d181bd142e 0x219c3eb8315061e 0x2d84505486d8f3e 0xfa447f87cb093e)))) (q (q (q (w 0x3bc5d1886d140a 0xc54189830f0986 0x3be43387d7098a 0x1a9440184170ad5) (w 0x29ba436c2690a82 0x1dfc11788ff83ba 0x21b4063808f140b 0x2e8c43387d704d2)) (q (w 0x282e18a830f0626 0x285e04782691409 0x1fc42af82570e15 0x114c36483dd0802) (w 0x9fc39384390562 0x1ee413483150626 0x282c1348a17140a 0x3bc3d688670fae))) (q (q (w 0xac439340ef8512 0x281607c815490cf 0x8445a78523118d 0x285e29880811417) (w 0x4ca505c5311415 0x1e43854a2b82b6 0x186c1674aef9412 0x1a45774b618c66)) (q (w 0x28de5008a3695df 0x3bc3b58285850a 0x8c44b786b081df 0x2bbc3d6496f96fe) (w 0x105c0324aef8102 0x1fb43528b6a978b 0x25864b08152978f 0x2f26116811d119e))))) (q (q (q (q (w 0x6f4010815f0eaa 0x149c57b87e282bf 0xc54189830f0aa2 0xc44f7879e95ef) (w 0x25ac3d6807f012e 0x2bde57b87d70466 0x1f5c41286a10f3d 0x25c03f87ad1426)) (q (w 0x1d5406c802f0e16 0x1c9c3dc842515ee 0x6f413f808f0452 0x1dac07787d10512) (w 0x132c5834229850a 0x116c350c25707e6 0x1e7c3f18a13854a 0xc4c18788250956))) (q (q (w 0x8bc5374af7862a 0x5943d68af70fae 0x1c2c04b801300fe 0xa2413480d9005e) (w 0x1dac0ee817d026e 0x1f44114877f050a 0x2d143854a6f81de 0x57c04b806900ee)) (q (w 0x8b410e85ed0bc2 0x5423b415f83ba 0x3cc07c80970f96 0x57c5e4814d0042) (w 0x47410e85f10aea 0x7745378755045a 0x13040de82290efe 0x1dac07787d104d2)))) (q (q (q (w 0x47446740ef850a 0xacc296847282bf 0x552114c4c50982 0x8ac3bf42859726) (w 0x1772537c113023a 0xdc4037863b079a 0x7417385031146 0x121c2b384d1067a)) (q (w 0x13844dd84ff0916 0x1e3c25c85710876 0x20ac43888031246 0x150c35386a50d5a) (w 0x1dac3d687d702a6 0x14bc296852714de 0x3bc0de850b0a26 0x1f2c0ec80530eaa))) (q (q (w 0x11ea57bc17d02f2 0x13040a680f30e2e 0x25a583c755098a 0x8438b847b0026) (w 0x31a5c9c4c50982 0x107420b87270122 0x2e8c54384e1013a 0x5fc0de84b50ade)) (q (w 0x11fc18a8313061e 0x3cc23a847b056e 0x4743bf8b9302aa 0x13040de8af7160e) (w 0x2bde3aa87cb098a 0x2a1c583c5351645 0x138427f8b89018e 0x150c3eb856f1746)))))) (q (q (q (q (q (w 0x172440186ad0d32 0x6f457b85c10aea 0xc54189830f02fe 0x149c4f446998f96) (w 0x14d41c782ec95ef 0x246048877e85db 0x156c0c684d11516 0xbb43d683e90abe)) (q (w 0x200c39380c70ff2 0x105c20a841b0fe2 0x1a443478411083a 0x1e7c5438ba1013a) (w 0xc4c187817f037a 0x11fc3c784b9062a 0x20ac1ce4b9389c2 0x1eb436483e9070a))) (q (q (w 0x15ec1148b89053e 0x2e4c58384a90f72 0x15c426284c109c2 0xc3c34c80591746) (w 0x1f2c3aa83150626 0x10f4379897e8453 0x200c491856709fe 0x15ee27086a50d5a)) (q (w 0x1ab440189231035 0x1d5402c85430d4a 0x15ec2a046998fae 0x1f5c27086991746) (w 0xc54189830f037a 0x21222bdc22901de 0x149c425469989a6 0x206e25485548de7)))) (q (q (q (w 0xb144df884f0efd 0x1bcc3dc881b0f3e 0x1d543c784b9037a 0x1f2c2bd85270452) (w 0x4d609a822a8453 0x29ba2bdc2bd14fd 0x1cb2379c53d03d6 0x2e12537c5c110e2)) (q (w 0x3e422d85c30fca 0x1dfa5c9c2290eaa 0x53408e8bc9811e 0x8a40de80f91726) (w 0xc4c18a80c70eaa 0x1bcc3bf4b93861e 0x31c379c9bd023a 0x2f2e1878313062a))) (q (q (w 0x6f45e58b930ed5 0x2e4e114875501de 0x1d545e5c22d1791 0x2f3e0f58134979b) (w 0x2e4c5e686f30ed5 0xc4c18781bd018e 0x8a43aa80ef062a 0x2e4e29b8bce8de7)) (q (w 0x2e4c3bf811d1379 0x1d540be80ef08fe 0x1e7a5c9c1bd0452 0x1bcc1148a4f05ee) (w 0x2b243aa877f023a 0x2e4c3eb87551442 0x293c5228bce949f 0x291623f80ef02fa))))) (q (q (q (q (w 0xeec162838d1541 0x1c9c212896b077e 0x1fac0a6811f0116 0xc8c35886a50b92) (w 0x6f41eb8547155e 0x8cc11480f90de6 0xf5e522876b0eaa 0x2e8c265841712c9)) (q (w 0xc54189830f0ade 0x4d42898551149f 0x6f41eb87d70a6e 0x1bcc23f80ef02fa) (w 0x29bc0a641358452 0x1dfc08e822d07af 0x29143b580f9026a 0x4d63aa8229037a))) (q (q (w 0x292c0178b0b0f59 0x62411c85d28453 0x11ac4f582c10612 0x1fc443883c915ca) (w 0x1a3c57d81a30fca 0x26f44d984cb0d22 0x1f8c04e84ff08b6 0x15543cf84ab06da)) (q (w 0xc54189830f104a 0x1bce270878f0972 0x62411c83c91091 0xb040d1855b08d6) (w 0x26f42658ae513d6 0xb063c784b908b6 0x1f8a522c4ab15ed 0x200c2b48a450582)))) (q (q (q (w 0x1a3c3f287f110e2 0xdb404e84ff0d22 0x138418a8313061e 0xdbc22a87c28583) (w 0x263427f841106b6 0x1a9435688031246 0x1bcc3eb854109c2 0xc5418981d71552)) (q (w 0x1bce0de8135061e 0xe432d80150601 0xe043cf84af002b 0xc4c554856f0582) (w 0x52160c30f062a 0xdb43e5879f095a 0x26ec27f84cb06b6 0x1f5c2a086ad1246))) (q (q (w 0xc541898aa90582 0x75c0de84e1061e 0x76200ac6f3026a 0x16043104135894e) (w 0x18860bf8a868583 0x1bce334845d1745 0x1402522c069012d 0x15bc5d184cb0c42)) (q (w 0xc54189830f037a 0x2a1c4f6828e950f 0x19c43b54a8781de 0xa3c2a8824b0a56) (w 0xeaa550c56f00b2 0x2e4e03d8af7921a 0xfa41f787ad0e16 0x1f8c26587f507ba))))))) (q (q (q (q (q (q (w 0x2f36189830f062a 0x2e8c3108bcf882e 0x128c3f187551542 0x14cc379849d094a) (w 0xc3c26185410fae 0x3bc26283150626 0x1c9a5e8c0150fa2 0x2f5620e8bd3811a)) (q (w 0x2a845d18621179a 0x129425187e30eaa 0x131426186f3093a 0xc54063853901de) (w 0x543e8830f0626 0x31c2a087d6818f 0x142c23a4aa197a2 0x3cc07c84930f96))) (q (q (w 0x130c0a981550226 0x1c3a5d1c4c50982 0x44c097877f045e 0x1f4437987d70d62) (w 0x2a8426184c5002a 0x29dc189830f062a 0x1f4426283130986 0x4c32d470f802a)) (q (w 0x250253bc03902ca 0x4bc3bf8bcd845e 0x17d43878a770226 0x1bcc3eb8aa10d62) (w 0xc5426280150fa2 0x1c3e261830f0626 0x4cc04789930f71 0x14b424887ad057a)))) (q (q (q (w 0x3cc3e584750a16 0x5f4089814d11be 0x1f5c3aa82330982 0xc4c18a84c50de6) (w 0x221a4c9c4c3061e 0x1f8c3178a7780d2 0x142c29d89e90efe 0x8cc5d189930926)) (q (w 0x1bcc3eb870f0eaa 0xc4c18784c3037a 0x543e884c5062a 0x1bce55086b10b92) (w 0x2622387c38d0c69 0xaba4c4c1dd045a 0x1634010813f148a 0x2a8435887d71312))) (q (q (w 0x1c3c3dc413f8eaa 0x173c393854d011a 0x12e410e826b04e6 0x4540ee85f50d4e) (w 0x3d407c80151312 0x2a8435885c902aa 0x8724c9c1bd045a 0x264c23e8a4584d6)) (q (w 0x4fc0aa80f901ea 0x12e40de89890236 0x8b40ee85f50f1e 0x2a8435885c90eaa) (w 0x128c54387e2827f 0xc54189830f093a 0x1a9c3f880150fa2 0x264e55086ad1246))))) (q (q (q (q (w 0xefa09fc6f3027e 0x1ee43938a87884a 0x126c047808b057a 0x130c09f877f0a76) (w 0x1fac00a87d1098a 0x293209fcaa10d4a 0x54c01087d71616 0x44c3aa87d70466)) (q (w 0x6f455086b10b92 0x26243bf4a4d827e 0x4fc0898993149a 0x4fe3798aa10eaa) (w 0x129c3cf836d15b1 0x248c0de81d71552 0x12843f18aa10d5a 0xc3c18a86f3027e))) (q (q (w 0x4fe00a87d10626 0x4bc4c98973096d 0x4fc3b581eb12ba 0x3be00a87d101de) (w 0x5e407781910269 0x543e8807d02fa 0x2a1a077c13f0ed6 0x1c9c0778491057a)) (q (w 0x14ec047808b0f72 0x543e884c50986 0x3be55086a50fd6 0xb6a09ac0590889) (w 0x646189808d05ee 0x6460c8813f0ed5 0x2722379c4a31115 0x3bc352877f1006)))) (q (q (q (w 0x64439387b91542 0xd4420684528323 0xc3c51b82630516 0x1f440c882d7062a) (w 0xd4609f876b002a 0x1f2c297811108f5 0x1884175829f054a 0x13041ca83510f86)) (q (w 0x4fc3b582bd098a 0x1e7c55086af0c56 0x543e8819105ae 0x282c1ee8a2886a3) (w 0xd443d6807d048a 0x4fc063876b0fae 0x2642063c191076a 0x28ac24841918a66))) (q (q (w 0x5f426183518936 0x31c00a87d1098a 0x2e5c2af44c181de 0x146428d82110496) (w 0x14c404087f10982 0x4fc550876b0d4e 0x188612586b88983 0x18841088069130d)) (q (w 0x14e43f487b90e16 0x1fc41a8850b0a36 0x3bc3b586a71056 0x5f4261813f1542) (w 0x31c00a87d1098a 0x8aa00ac4c10f5a 0xe2c1dc40c783d6 0x6240c6846a81df)))))) (q (q (q (q (q (w 0xd46289822a827f 0xf5e08e80f907ad 0x1a2a260c03505fd 0x16440134621854a) (w 0x164616589b6804f 0x156a345c5b10b9d 0xfa4223498987c6 0x2cfc439872c9327)) (q (w 0x21ce265872d81f2 0x1d543b589e90f96 0x146c3f4832e936f 0xcbe44680810a32) (w 0x1f444f4c4e11749 0x1f0c26284c308ba 0x154a505c5550ade 0x26dc3bf4a2b8a6a))) (q (q (w 0x221438580d91316 0x1eb43f8832f0ed6 0x1ee45c48a0b0d92 0x1f4427083151456) (w 0x130c2b787c308ba 0x13024dbc555098a 0x1e7c37688710af6 0xd6c1b4836f0d6e)) (q (w 0x132c1f488110ab6 0x149c29487cb0f5a 0x1f4427089b70983 0x130c2b787c308ba) (w 0x1c2a2bdc555098a 0x8b4442875501b2 0x262c197877f0ed6 0x282c36487ad0fe2)))) (q (q (q (w 0xc5451587b91712 0x1f0c22e87d109c2 0x155426284c30ade 0x1f4427084c10af6) (w 0x130c2b787c308ba 0x1982197c555098a 0x105c59344c195ba 0xda42308bce8987)) (q (w 0x9143d6457b8f3e 0x72c51683dd07d2 0x2e7a122ca390dda 0x95c1c7870b00f6) (w 0x1dac5e186710f5a 0x132c2bd87b9048a 0x128c3aa879f06d2 0x1c2a4dbc32f094a))) (q (q (w 0xda457d4a0b84c6 0x4ec2434a2b8996 0x28de3f28a61167e 0x12bc36486cb0eaa) (w 0xcbc527857b1712 0x293627084cb08b6 0xfa420882ed0f59 0x1e7c1b48a2b1672)) (q (w 0x293e26587d10626 0x1afc43889d915c1 0x2a1e22d86b70d7a 0xfbc3d680dd0e15) (w 0x2a1c2ad83dd07d2 0x1ee452784af0eaa 0x1384265832f149a 0x26dc2a88a4d8fa2))))) (q (q (q (q (w 0x1d545e1879e936f 0x293e19784a50946 0x130615284c10885 0x1e7c54384af0ea9) (w 0x132c2708a2b0ab6 0x1eb41f48a4f0fa2 0x26dc29585290ed6 0x1b7c3e149b7865e)) (q (w 0x92c4cd4a2b936e 0x1d543cf80f9052a 0xcbc00a84a50946 0x1f0c2b788af0f5a) (w 0x28ac295876b136e 0x200c13487f8949f 0x132c15284690cea 0x541494aa188b6))) (q (q (w 0x19d440187f89553 0x1d5407c8b3f15c3 0x9a4550879f095e 0x293c3e884cb1552) (w 0x1eb4515852b0ed6 0x26dc3e1856f115e 0x3c441c49b7865e 0xd7c5454839802a)) (q (w 0x13ec3fc84cf0306 0x1b345728b3f09f2 0x21c434387e50d1e 0x20943cf873f0d06) (w 0x138441c811d0eaa 0x1dfc3dc845b0996 0x152c29b85350fa2 0x1e3c25c89b70a66)))) (q (q (q (w 0x149c2a8473f865e 0x1fe241cc73f0f96 0x92634386cd0492 0x138408e82c50916) (w 0x14dc29a877f0f72 0x12ac3aa80151072 0x12a43cf849d0fa2 0x1a1e197873f0f96)) (q (w 0x20e63ec85030e79 0x2e2436588a114c2 0x47410f49b7882e 0x263436885f50122) (w 0x1494208843703b6 0xc4c263838f05da 0x1d5429384c5062a 0x26dc3dc854b0956))) (q (q (w 0x1a1c2b787c309c2 0x12743e884a90f3e 0x246197873f0f96 0x13844db808d0f71) (w 0x1e7c343856f0f86 0x1f2c24e87d10952 0x22aa262c32f0e7e 0xa342e8826915aa)) (q (w 0x1c9a263c24b049e 0x1eb41f488db098a 0x15bc3e183690122 0x1f2c254879f0d0e) (w 0x1ee2048c32f0e7e 0x13844db84c5811e 0x1e7c343856f0f86 0x1f2c24e87d10952)))))))) (q (q (q (q (q (q (q (w 0x2443bf832f0e7e 0x14961f7870a8123 0x1ee41228bcb0ed5 0x1f0c1b487550af6) (w 0x128c3cf84a5026a 0x12743e584cb0122 0x92c16f4245865e 0x54149829504d2)) (q (w 0x12ac3e582450fa2 0x3c44f542df865e 0x15ee00a84cb150e 0x212c3cf89b70f71) (w 0x15ec3e585270952 0x9143e8832f09c2 0xb7c09a87c30eaa 0x23421b40918122))) (q (q (w 0x26dc3dc83150626 0x29343e584a90f3e 0x1f44270856f0f86 0xb7e1978091048a) (w 0xfa45e488db17a5 0x1ee416f82ed0f5a 0x12a43cf8369136e 0xcbc1898a4d0f96)) (q (w 0x1f44270856f0f86 0x110a048c2450122 0xb7e1b48245882e 0x23da176c7ff0d39) (w 0x2632197c55b11f2 0x298439e4437914a 0x263421b86cb0a06 0x17a22bdc2c509c2)))) (q (q (q (w 0x3e41004687853e 0x1cfe1ee8a2c8e7b 0x1f4622d80f91709 0x92c131852512fd) (w 0x802292c0910fae 0x13a42b347ff83be 0xf8c56548a58836 0x68c0a94a2b854a)) (q (w 0x173c08d8578949b 0x2a861e4855a949f 0x2124554c24f0ab9 0x2e1627385ce964f) (w 0x15aa5cbc1851091 0x61c27c4817902e 0xc7427c4b9f89fe 0x1fc42688ba38ab6))) (q (q (w 0x2f2635689230d4e 0x219a5e5c38511a1 0x1f2a433c26904fe 0xa3412589eb12e6) (w 0x13140f5801510ce 0x2a2c5a18b3492e7 0x1c2c1f284d109a6 0x92c131855f0aba)) (q (w 0x9a41358271051a 0x2f3e00a878f0972 0x2bbe0488aef0fad 0x27aa5e8c24b0419) (w 0x1e3c25c846d135a 0x78c0d388090f96 0x87411081db0a0a 0x15a41a2841f15de))))) (q (q (q (q (w 0x1ac42fa8bcf102e 0x200c4b9877f0fca 0x150c35387f10d4a 0x1c9a236c0910fae) (w 0x26b620884310fba 0x98c51f837f1461 0xa0c14682f70e2e 0x1ee451c89ad011a)) (q (w 0x200c4b9877f08da 0x150c35386a50fe2 0xc4c187817f02fa 0x2443eb8015062a) (w 0xc3e00583aa82fb 0x292c3d6808512a9 0x157c4f583dd0f96 0x219c146824b04ce))) (q (q (w 0x1fc400a817f02f2 0x150c35288030d4e 0x131404887d702fa 0xc9c135815e82f3) (w 0x1a6c5b2857f08fa 0x1e3c25c838500de 0x77435885f50d4a 0x57c2a6417f81f2)) (q (w 0x2ee41e48a8b0c66 0xe0c3cf869b1632 0x14b41d583ad0566 0x3e43e5817f0f5a) (w 0x1ac42fa878f0972 0xf740ee86a50fd6 0x2d8c3aa417f80d2 0x1a40c5832502fe)))) (q (q (q (w 0x157c35a855d0402 0x1a9c3f886b10b1a 0x2443eb81dd0a86 0x5e43bf817d0ed6) (w 0x4600880d282ff 0x99e200807b01d5 0x233c2b481a71685 0x2f2c1468269102e)) (q (w 0x95c38582670f5a 0x5fc1258255049e 0x1a9c00a878f0972 0x1a9440186b10bea) (w 0x1f5c0be876b0a86 0x5fe0bc877f0122 0x23410e82730e4d 0x7740bf87b904cf))) (q (q (w 0x1ac42fa81790efe 0x1f0c0be876b0a86 0x4d20bcc0910fae 0x95c4f8417d89c6) (w 0x1dfc114813482ff 0x1f5c0be876b045e 0x5e63e181790122 0x276a0bec3dd05bd)) (q (w 0x1f5c00a89ff0a4a 0xa4a114c1790122 0x5e421d80150ae2 0x1f5c0bc886d0122) (w 0x1a432d43138122 0xc96285849a862b 0x2122236c803122d 0xf7406744b987c2)))))) (q (q (q (q (q (w 0x1c2e09285908a4b 0xa32262c3130989 0x5e400a80e71416 0x1bb2393c17911e6) (w 0x1abc41987271472 0x2443eb85490ddb 0x17d4133877e8e4f 0x1dac0ee85430d62)) (q (w 0x1f5c262877f0e4e 0xc4c3dc82690122 0x99c0478a2084cf 0xc4c3dc80910eaa) (w 0x1f5c376854084cf 0x582376c2690122 0x5410f8113005e 0x17d42c6820101e6))) (q (q (w 0x1dfc0ee85430d62 0x1bb43b58267098a 0x1dfa133c0910fae 0x1dac133822f098a) (w 0x99e04887d70dda 0x99c04889ff0fad 0x17d44ed821c84cf 0x92c00a8b6b0d62)) (q (w 0x2443eb822f04ce 0x1ee4047877f03ba 0x2f54114876b0626 0x560bc83130f72) (w 0x2461a2833d09fd 0x2b2a0bcc3410779 0x186418482ab0792 0x99e1a185668453)))) (q (q (q (w 0x2352189c4230772 0x13642ae44c587c6 0x5540ce81288ddb 0x7c0a8472782a2) (w 0x1dae1ee894e8eab 0x107c545813f0dd9 0x54c0b581288ddb 0x5ae393891901fe)) (q (w 0x15dc2bf85b90b6a 0x1e3e0c285008eff 0x1e7e0a8891902a5 0xc222e6c57f0b99) (w 0x1eb620f84231796 0x1ee603c8263133d 0x16fc0b547c38e06 0x1f2e14e85c50b5e))) (q (q (w 0xdc23ebc2bf174d 0x46442443718396 0x21842e748678592 0xcec1a184f890c3) (w 0xd0e3dc87048677 0x1c9a436c4bf0d35 0x6fc2e748f38b72 0x1dfe152877e837f)) (q (w 0x1c9a48cc27f051d 0x15aa393c2e5058a 0x3d423e497384d6 0x15aa4cfc0f903ba) (w 0x17fc19349ad8472 0x282e15f82c513b7 0x18430982c90539 0xc8434d8a0b0556))))) (q (q (q (q (w 0x28c6193869a9443 0x292e0e381c10b9d 0x2b2e1f883e30c65 0x5420dfc1c5037d) (w 0x173c0df819d004e 0x1ffa0cec0a90af2 0x2b0c09441bf849e 0xb943bf416d82da)) (q (w 0x9442b0477f858a 0xdc61b884f88fff 0x2a4459819d0299 0x2b0e0cf85ce9167) (w 0x2bbe15082c70fad 0x1d561de801d0ea9 0x2c6607a82530411 0x1ddc5dcc08b0e3d))) (q (q (w 0x180c0f08580979f 0x3e41cf8631040a 0x2f4e054838502f2 0x2d02459c1df1165) (w 0x5bc25e842504ee 0x2f543eb83bc97ab 0x77c2ce80030c1a 0x1f5e054838503c2)) (q (w 0x153408c894b0915 0x1a6c21186331092 0x80c07a824f1442 0x21c43eb886d040a) (w 0xe841e6839f07e2 0x1a9c35287eb1056 0x8cc2a386b10b1a 0x54a3ebc3850152)))) (q (q (q (w 0x212401181170382 0x7cc546817900c2 0x1d5407a80a903be 0x28841de41178466) (w 0x1f5c08b886d03e7 0xe841e6839f07e2 0x1fc435287eb1056 0x151c35885c90d4e)) (q (w 0x45e1c280a90466 0xc8c2ce87270779 0x16e40fa839b0ac2 0xe140fb87550aee) (w 0x2b2a2cec0a900de 0xe143aa857902f2 0x1f5e054806f0e4f 0x18342ce839d17aa))) (q (q (w 0x77c0fb87550006 0x1fc435885c90152 0x1a9c41586a50fd6 0x1bc1c282330a8e) (w 0x2ba43d64003822e 0x21b435380a903ef 0x8cc2a386a50006 0x25fa2cec117070a)) (q (w 0x17243f5875503fe 0x1a941cd859d0d62 0x8cc08b83850a8e 0x5e4184459d93ee) (w 0x1836054838515d2 0xbbe163802305dd 0x153408f82cb1605 0x21c40548acb0d36))))))) (q (q (q (q (q (q (w 0xe142a386a510da 0xf241f8860d0846 0xc436859d073a 0x1a943f589f7022e) (w 0x8cc2a386a71056 0x13644594003870a 0xb0422d8aaf0d36 0x183447b8305077a)) (q (w 0x1d545e9806f0fae 0xc07c861f1546 0x17244fb80a9070a 0x1f9441586b10b1a) (w 0x151c35287eb0d4e 0xf340f940038466 0x20ac3f5839f0742 0x774352886d0d4e))) (q (q (w 0x45e11983850a8e 0x45a0f9c11d0915 0x1a9c4fb80a903ee 0x7745b286a510da) (w 0xc11983850a8e 0x237c0cf88ce822f 0x9542bf85d1022a 0xabc100806f049e)) (q (w 0x21b45b2811701f2 0x17242c6800303ba 0x151c35886a50bea 0xe05483850466) (w 0xef442a82e502d5 0x5ae20b89f6822f 0x28c20cfc87b0741 0x62c0aa430589c2)))) (q (q (q (w 0x5e440680608b3b 0x16d42de81168c1b 0xe143bf83bc822f 0x17fc08b45b58152) (w 0x2a41c282a10c1a 0x1d52030c0a900c2 0x19c2e6878d01e6 0x2a40b8886d0f92)) (q (w 0x1c4a08bc7eb00d2 0x1a6a0b8c7590116 0xc9c2c085cd83ca 0x232c2c0477f870a) (w 0x1dfe08e877e8faf 0x21ee08d801d0f3d 0x1f5c308811d059d 0xaac2db861310f6))) (q (q (w 0x8a618183070452 0x9ea0c0c0150301 0x54478427b802a 0xc1e00a88b48607) (w 0x268a2dbc0151221 0x544e84611802a 0x63e00a818e90f7 0x216a18bc015062d)) (q (w 0x544dc485b802a 0x6ee00a81ba9167 0x2a7243ac01510e9 0x5412f48b5802a) (w 0x20f600a883c84bf 0x4b21bcc01506f1 0x78c34d4015802a 0x23c64658072825b))))) (q (q (q (q (w 0x1d8a07fc18b01fd 0x1643bb87bd16d2 0x1a6c11d85ca9223 0x3fc2d785b3053a) (w 0x2a9c0308aa1098a 0x41cd86a70fe2 0x1a943f581790eaa 0xc2a386b10b92)) (q (w 0x1f2a262c38513ee 0x19c1de869b05ca 0x172400183850b6a 0x151c35287eb0d62) (w 0x184c14e869a85cb 0xb9445182ab00ce 0x1a9c41580a9070a 0xa7626285470d4a))) (q (q (w 0x45e3b481170ef9 0x1fac4fb81790539 0x1a9435885c9022e 0x241c1c280030a8e) (w 0xe6c2a386a70fe2 0xa76001816b1222 0xb962cb81790bb5 0x2a40008073022e)) (q (w 0x282c34d41178fd6 0x19c1a08b61098b 0x1fac0548913077a 0x22c3924117822e) (w 0x109448881170efa 0xe741f983c907e2 0x1a942e4882b053a 0x24442a386b10d4e)))) (q (q (q (w 0x5ac4fb8003070a 0xef41638228822f 0xc4fb83850c1a 0x1ac42e485f50152) (w 0x1a943f586a71056 0x1eb2114c2310a8e 0x27dc114829d8b02 0x2a411885470d4e)) (q (w 0x27dc1c2806d02f2 0x8c42a386a50fd6 0x6345454179822e 0x299420f897f0ab6) (w 0xef41a082291226 0xc4fb838502f2 0x1fc435885f50152 0x151c35287eb0d4e))) (q (q (w 0x2a9c1cd81170462 0x8c42a386a70fe2 0x1fc4483839b022e 0x45c11885470d4e) (w 0x14bc46641798736 0x21b43e4856103b6 0x1fc435284bb0ed2 0x173448942298d4e)) (q (w 0x166c478854d0236 0xe143d683f31596 0x17d435380a90006 0x8c42a386a50d62) (w 0x20ac0bc839d13ee 0x45c11885470d4e 0x16be4fb8423070a 0x14bc1f987e90e11)))))) (q (q (q (q (q (w 0x21b43e485b383b6 0x5e41ce85af0ed2 0x151c35386a51056 0xc1c281170462) (w 0x92c4f88702822f 0x14bc0f5885d0fd2 0x8c43de87630eee 0x5ac034800300b2)) (q (w 0x108c5e5806082d7 0xe141f9839d083e 0x1ac42e4800313ee 0x1a943f586a71056) (w 0x1bc20bcc16b0a8e 0x7ac3f485af8116 0x446088820c8b6b 0x14bc2da86f904c6))) (q (q (w 0xf740b883438686 0x108c5e58061073a 0xe140bc8425083e 0x172403489f70006) (w 0x1fac353882b0d62 0x1860b585470d4a 0x1644054829d13ed 0x232c35287eb10e2)) (q (w 0x1ac42fa8117023a 0x5ac2a386a700c2 0x1f242d9822880c3 0x1a94030876910da) (w 0xc1c2816b0a8e 0x1dfc3eb406180d2 0x5ae2d786f8822f 0xf740b580790685)))) (q (q (q (w 0x183408b416b82e2 0x2a41c287ad0bfe 0x1a9c4fb8423083e 0x1fac35885f507e2) (w 0x45e11885410d4a 0x1da40b8c52f0fd1 0x21b43e4870903b6 0x20ac1d0816b022e)) (q (w 0x281c50486a70d4a 0x18400183850a82 0x29d2030c9f7084a 0x2a643d6855b03d2) (w 0x1a9441587f1073a 0x27dc1c285410d4e 0x1b403080a90006 0x4fe09f825a822f))) (q (q (w 0x5ae43381a10299 0x118c03980670d35 0xe743d6855b0b36 0x1a9c352882b0fe2) (w 0xc4fb83850a82 0x281c08b80610152 0x5e63e18762822f 0x8a60a982e70a01)) (q (w 0x8a40a384f705e5 0x96c11c816d0ad2 0x27ac2ac846f01ee 0xef434d845b16c2) (w 0x200c3f5800100ce 0x16fc2cd860900e6 0x2a41c284230f5a 0x1a941f889f70792))))) (q (q (q (q (w 0x1fc43f286b10b92 0x248c357862b0d4e 0x5e409a85470d5a 0x1841ee83e907e6) (w 0x45c1cd81390006 0x79c0b585d080cf 0x21c423584d90d36 0x15f4302416b88b6)) (q (w 0x1574233816a82db 0x1a6c0f3813f077a 0xef20b5c7eb08b6 0x1fac000816b16c2) (w 0x7a20b5c0a90bfe 0x119c34d855d0476 0x5ac2c0875508ca 0xa9421187ad0c12))) (q (q (w 0x1fc43f580670742 0x1a942e4882b0fca 0x4d42a386b10d4e 0xf241f983f102f2) (w 0xe1408b83dd07d2 0x4e4054800313ee 0x2c34551406780c2 0x1e4131820d01e6)) (q (w 0x1a9c3f88aa6822f 0x105c3e081350a8e 0x1da408b870907e6 0x4e44fb800300ce) (w 0x107c5b0406780c2 0x2a400088cb023a 0x187c35885f50462 0x2dfc353882b11ee)))) (q (q (q (w 0xd041c2806100ce 0x2b0c0a9416b93ee 0x740f1822101ee 0x16645b2811b0eaa) (w 0xef40b580731226 0x2a40018385073e 0x1ac42e485f50462 0x1a943f586a71056)) (q (w 0x5ae030806716fe 0xa9454580f71575 0xef408e834116c2 0xe1400088cb14ca) (w 0x1ac42fa82310152 0x1fac353861f0fca 0x1840338b7f0d4a 0x1c9a0f3c9f70792))) (q (q (w 0x172411889f70152 0x2dfc35287eb0d62 0x7a60b581e700ce 0x15e4303813f0ab9) (w 0x1a9c3f887e50152 0x119c0b581e70006 0x1a940f48465025a 0xe14033806116fe)) (q (w 0x8841a086ec827f 0x119409f811b077a 0x8c4054838503d2 0x1fc43f286b10bea) (w 0x1a943f586a70c3e 0x27dc030806716fe 0x7a6265846e827f 0x4fc1d082e500e5))))))))) (q (q (q (q (q (q (q (q (w 0xe140b583c903ce 0x20ac054800313ee 0x1a943f586a70c3e 0x4fe030806716fe) (w 0x6742e7811512dd 0x118c26c812d02d7 0x1ac42e486a50462 0x676054857916fe)) (q (w 0x1ac42e4823102d5 0x5ae054857916fe 0x1ffc0b582590ac1 0x17241188755033a) (w 0x1fac35387f10d62 0x156a0b5cb7f0d4a 0x263c036816b08ce 0xe14415839d11ee))) (q (q (w 0x1a9c3f8813f07e6 0x4fe030806716fe 0x263c2b0806917a1 0x3cc08b870907e6) (w 0x4fc25d87691546 0x1f944158003070a 0x19c5bf86a70fe2 0x44c524400380c2)) (q (w 0x132c095854080c3 0x7741178b6480cf 0x1c12095cae9022f 0x92c32a413f81b2) (w 0x41c2978b5b147a 0x9ec41e828c82d7 0xa3c13c883c833b 0xe1409541e7852a)))) (q (q (q (w 0x6602180188257 0x1d0c033816b0ef1 0x1fc450380690006 0x1a9c415839d053e) (w 0x17120b5c3850a82 0x120409342298ba6 0x16e026805a84b7 0x242212dc25b0d35)) (q (w 0xbca14ec52f020e 0x23dc39042e586b6 0x9e40c043438e32 0x13de0018b0089b3) (w 0x232c53281a3024d 0x17d442a8581024f 0x22c3a1880d0d62 0x1a943f584250e22))) (q (q (w 0x1d143d685bf070a 0xc22285470d4e 0xc222874712d6 0x28c0ce44f789ee) (w 0x2ddc1068101033b 0x674067410184c6 0x87c138825a833b 0x40437c425b843a)) (q (w 0x5ac38a83dd07e6 0x157426587048203 0x854125826313e2 0x150435387f110fe) (w 0x1fe4193812c82d7 0x132c2698a8b1686 0x92c2db855d0336 0x200c3f88385042a))))) (q (q (q (q (w 0x1a9c5e585ff0d4a 0x2a4211841f0a82 0x1f4212816b0202 0x254c0ce410189ee) (w 0x23dc1ee83f30dee 0x16040f286351416 0x203441580a9077a 0x5ae1c2808b0eb2)) (q (w 0x7942658a0b0c69 0xef43ac82c70b02 0x5ac125855d0116 0x1fc43d68bcb0fd6) (w 0xe142a086a70d4a 0x1094389841f0152 0x40427b865b0eba 0xa540e9827a82d7))) (q (q (w 0x1dc37b419d851e 0x4040b580691412 0x5ae13e84d88203 0x15a2080c10113ed) (w 0x196c3b8427d89ce 0x1a943f5880c89b3 0xe141f184c489ef 0x10cc18b44c58532)) (q (w 0x7dc1d04591885a 0x150435384f71056 0x7de0548101070a 0x1a432d808b0e31) (w 0x7dc2128385033e 0xe8403484d8833f 0x67c2a086a71056 0x1c420cfc38503ee)))) (q (q (q (w 0x67c0fbc7430116 0x1c8a0cfc4250006 0xef442a82bd155a 0xe14152872109ef) (w 0x150435287eb084a 0x166c44d87188b37 0x22c21283f30de2 0x118c091459b833e)) (q (w 0x1c6451284f68247 0x1a4415865b0686 0x22c2a08a070d4e 0xd0e21283850b36) (w 0xa5c57781e10989 0x1a943f583bd054a 0x1504353841f1796 0x118e0cf83850202))) (q (q (w 0x1be4231807709b1 0x1504353882b14d6 0x118e1a183850202 0x1a434d812309b1) (w 0x156c5a881f5049e 0x21c4231897f140e 0x1a9c35287f11796 0x107c08083850a82)) (q (w 0xd0c0cf82970846 0x67e27384fa8247 0x7da1a1c08b0e85 0x48e0018123084a) (w 0xe7403785791595 0x1bc5cd41f78742 0x48e09189f688c7 0x2972262c5c50c69)))))) (q (q (q (q (q (w 0x2edc07644d984d2 0x5cc30186350b8a 0x16e42df81a304d6 0xb1412d821f043a) (w 0x2640ee822f070a 0xbaa076c423042e 0x3b41de41a3863a 0x1a9c1c281170006)) (q (w 0x1a943f586b10bea 0x3b6080812316d6 0x187431a8481059d 0x108c12d821f0b7a) (w 0x8bc00180ed077a 0x1a9c1c2811703ba 0x1ac42fa86a50fd6 0x25ac091810116d6))) (q (q (w 0xe0918101045e 0xc6c191830509f1 0x107c2118309054e 0x1ab449186a503ba) (w 0x45c2bf812b073a 0xe7c03782170132 0x1a9c41583850006 0x25ac080812316d6)) (q (w 0xe0918101045e 0x2a341258a5d13f1 0x200c491856904d2 0x1a9c35286ad0fe2) (w 0xe00184bd0a82 0x21ec076c1cf0c21 0x95c4ea410183ce 0x125a091ca6b07e6)))) (q (q (q (w 0x124a095c4a50dae 0x6e4355425b8d56 0x23dc47c88b8854f 0xa4c07681e6859f) (w 0x1d8c389856f04fe 0x40213fc417084a 0x6340b643058ade 0x156c11c83238356)) (q (w 0xfa42b585670abe 0x13de0348b628903 0x157a2cdcaeb0b6d 0x21a436082150496) (w 0x1c3403e83f3131e 0x166a10ac3850006 0x14dc307859b83d6 0x20e27b8083042a))) (q (q (w 0x8562c786cf1319 0x21a440186c10901 0x1d8c1f4839f0c7a 0xe14057830504fe) (w 0xfcc265891c84ff 0x1f6a2d7c5270eca 0x16ce2b7854f0956 0x16cc3b188531711)) (q (w 0x263c31e891d1006 0xc3b6838507e6 0x1d8c20b8b128b67 0x16cc252854f0ade) (w 0xc3b683850b5e 0x20c3b6827f0dee 0x2c92041c00309ee 0x2d543b3427f894a))))) (q (q (q (q (w 0x27aa27bc98d0ace 0xfcc16745af901e 0x157c05c84808b67 0x192c2c787f10d9e) (w 0xfa432687df13c2 0x19ba240c385082e 0x21dc52445b587f6 0x172e5ab87288b7b)) (q (w 0x2cea2e6c4330cdd 0x2f12301c349057e 0x16cc381460587d2 0x4da2d9c3850c0a) (w 0x1c8a303c165035e 0xe1442a46099446 0x187627089b68c1b 0x1dc43bb86558ef6))) (q (q (w 0x1bb654d819e8daf 0xf52160c01f0581 0x4942f943d58a66 0x134434c41258596) (w 0x26c453b8b3c8be7 0xe143b386bb08b6 0x1a6648187650eba 0x1a64393c4a50cd1)) (q (w 0xc3b687630996 0x18343b346998eca 0x1836001876d094a 0x4dc22e84df1741) (w 0x5940b481bd035e 0xcc485809e826f 0x3cc09b41af8042 0x248c001876d15c6)))) (q (q (q (w 0x18f43f586430c1a 0x6bc041838511ee 0x2a2209bc4e307d2 0x190c0a7813708b2) (w 0xe1434c83e911ee 0x138c48187650eba 0x6be2558668826f 0x1d640d786050ec5)) (q (w 0x1db409b875d0106 0xe72041c00309c6 0x12043b1413793a6 0x138c001876d16fa) (w 0x69c2b440838106 0x120620185b4835f 0x18fa2dac3fb062d 0x2154472864b1056))) (q (q (w 0x183622d82a5070a 0x4fa24ac4df0929 0xadc23b463f80e2 0x4aa34cc4ad0212) (w 0x145c23c412b825e 0x11e608482b70a16 0x1f7c10f83410581 0x1e6a160c385077a)) (q (w 0x24a23aac4a5095e 0x1a14524477f8c4a 0x181e30381688d0b 0x1c323d6c0d90e05) (w 0x2a2c2b447c381b2 0x1adc5e586cf1242 0x192c2c78423083e 0x21542bd82c51306))))))) (q (q (q (q (q (q (w 0x1f0a3e5c38509c2 0x1f0e001808312fa 0x1f0c2b7897d0f59 0x128428a47d78106) (w 0x217627288488fff 0x228e1f883e31091 0x5a2320c4ab0c81 0x156a466c1d70942)) (q (w 0x2472472cb8909e6 0xfa41c28b8909e6 0x20ac40186610886 0x2392478c39f0c7a) (w 0x192c2c787f10d9e 0xfa420b87df103e 0x23c23ebc7d7103f 0x239620b83e9070a))) (q (q (w 0x110a478ca150f01 0x4aa416c39f105a 0x149c2a7412b8a6e 0x12942aa454f8956) (w 0x9fc287812a91ef 0xfcc4eb81368257 0x92c15284cb00e2 0xc140f3879b0e0e)) (q (w 0x19da09bc7bf104a 0x79c04b86fd0496 0xe14412802f01b2 0x1834095813683cf) (w 0xe141da81e705c2 0x67407683028257 0x182409bc70701db 0x1dec26583850246)))) (q (q (q (w 0x3b438f41e78256 0x2c222d9ca230b66 0x16cc3bb460980e2 0x79e0f3812b0e4e) (w 0x79e0f387550aa9 0x27b40ce45b38c1a 0x288c34d88290d6e 0x116c0018139070a)) (q (w 0x209c04187d703ba 0xc09581e70b66 0x4ae3e187d70106 0x4ac0f3c3e9059d) (w 0x137c5d245b3870a 0x1e6c13f850f08ba 0x16cc4f48755104a 0x4ae3e187d70256))) (q (q (w 0x2d622d9c8250f31 0xc1433487051086 0x153c3de85b30c7e 0x2d643e58778860b) (w 0x153e05480830956 0x1efa306c6690f79 0xb8433486d70f96 0x153c306852704fe)) (q (w 0x1f0c09583050152 0x155213fc0830fae 0x153e2d983058956 0x4ac3e187d704fe) (w 0xaf424a412b903e 0x125632987de84ff 0x1ca207ec68b01f9 0x92c06945b38116))))) (q (q (q (q (w 0x11e625684788c7f 0x194e1a4868f09f1 0x8142ef88710e5d 0x8160ee80f914de) (w 0x24ea33bc8ef0775 0x26a345c11b058e 0x12a43bc46d786d6 0x9448747558ee2)) (q (w 0x1f2e20b87de8f87 0x1ba4390825f0e09 0x207e28288628faf 0x125214bc2971775) (w 0x18c224ac42504e6 0x191c321858d029e 0x190e58c866c8c63 0x19da412c3dd08a5))) (q (q (w 0x26ac22146778236 0x20a607289e0904f 0x1112421c9ab05bd 0x200c4c648ef8466) (w 0x31401f803c91f3 0xfe12d8496807b 0x9fa12dc22f16dd 0x257c0aa427f8226)) (q (w 0x24264e68b3e920f 0x2702485c99f0401 0x24461af834909ca 0x24d2489c0f50401) (w 0x14e455c493580ee 0x254e2938b329297 0x9a458c29b1161 0x8b41eb40278152)))) (q (q (q (w 0x23ee20e88fa87af 0x21ca39bc3f30e6d 0x8b45374873845a 0x25ae14c8aee92bf) (w 0x49a2f9c4bb0be5 0xd7c30140018002 0x180e07c872e824f 0x267a397c29910cd)) (q (w 0x2a41604867845a 0x57e116815e8583 0x180a07dc25701f5 0xa941d04603845a) (w 0x25be1b28ba68743 0x15d643885750c05 0x7ca3aac7550cd1 0x10b42e6499f90e2))) (q (q (w 0x122656984888b9b 0x1be24b7c96f05d5 0x26ae3ac89a380e2 0x26c637e80710eb9) (w 0x4ca4dcc0710e0d 0x1784568405180a2 0x4a600d81288267 0xeaa4e0c37508a1)) (q (w 0xde402e49cd8026 0x60202ec0a501b6 0xddc18040a58362 0x4bc29d8b5c81b7) (w 0x117c084886e93a3 0x176021805c93a7 0xf3e20f838b079d 0x93612682530ba1)))))) (q (q (q (q (q (w 0x1b1c1c588590c65 0x77c10148598776 0x126c290895c93ab 0x15ac15e84df04d2) (w 0x1fac40183bf0ace 0x9fc2b349e98a76 0x87c00f83be84ff 0xa6414d83b893db)) (q (w 0xa6e2bb88f28533 0xee62a48369081d 0x77407c80f5010d 0xeea07ac2170132) (w 0x15de20f840f8716 0x2a42b9859700e9 0x13fc26a8b848ae7 0x18cc52583650a02))) (q (q (w 0x23ce1c683ba89ab 0x45446749f18ae6 0x291443349f784e2 0x11aa4fcc1dd14f6) (w 0x17ac1044a0781f2 0x1ac2bf45eb8cba 0x2f1c359424d849a 0x269626489a48cbb)) (q (w 0xeca504c1dd0e79 0xa0a476c27311da 0x11120bac17502ee 0x141c4644177845a) (w 0x87c28184888507 0xa7c32b44899276 0x7e616281f89193 0x1742476c42511d9)))) (q (q (q (w 0xbb42b5493b84d6 0x1ff613982ed8ffa 0x4ee59f813b1491 0x29ec479826b1215) (w 0x242e55b856b03ba 0x4ea505c08b0e41 0x1a9c3f289bb09c2 0x1ab449186a510e2)) (q (w 0x28561c183ba8277 0x4a2148c1bd0521 0x1a92094c14d0b7e 0x1ec1d545bf91f2) (w 0x11dc22f84b491f3 0x13240798a2188f6 0x26c2808155053e 0x26e17081cb004a))) (q (q (w 0x2ee05e80bb0d69 0x2162512c5730d69 0x12b41804859857e 0x1212518c2b30072) (w 0x1a921dbc503076e 0x2b240f94a3d9306 0x29cc42a4a458462 0x29be27089829493)) (q (w 0xefa2dfc5bf0a81 0x14ec063485990b2 0xaec23d40c7825e 0x175e2be85d694e7) (w 0x1ff253ac83b012d 0xa9456e47fd884a 0x281e50387c894ef 0x218a544c3691509))))) (q (q (q (q (w 0x3e415287350a0e 0x218e44085428e6b 0xf12440c0891011 0x23c3be4a8d871e) (w 0x2ab628883c4953b 0x124254eca9d0f6d 0x95c4754aaf8946 0x293e08a8a4e91d7)) (q (w 0x18cc56583e50ae5 0x27022b9c0a90af2 0x132c27d49c18866 0x9c409086849573) (w 0x80c2f185608243 0x158612b807107e6 0x179e03885e714d5 0xc1a0dac1b50d89))) (q (q (w 0xd42342c50b0a2e 0xa9455943518a16 0xaf426f8a2e8d8b 0x2aee13a827c945f) (w 0x14e41e2851f0935 0x2b265a388ce9587 0x1b2a556c50b1559 0x13844b286c9146e)) (q (w 0x28de265845b131a 0x2b4636d80350eb9 0x25c01880290dc1 0x244e12a891295a7) (w 0x2122575c1e30439 0x14040a6831d0312 0x21241fa816c8313 0xf120c4c189038e)))) (q (q (q (w 0x26a18ec51b0a46 0xd9c2664aef86da 0x28362958a0c899b 0x2a3a580c2570ce1) (w 0x2c0e12b82070bc6 0x1af428289d908d5 0x132c12b89eb1606 0x1d24581c0f90f4e)) (q (w 0x1a4506875f094a 0x19ec3d380770dfe 0x19ec58187a6961b 0x4c58685150e92) (w 0x1a404a80770dfe 0x34a28aca0d0ebe 0x25c52180050c22 0xda44ad87f507ba))) (q (q (w 0x132c2518793082e 0x145429b849d0f4e 0x213c289808f0f46 0x1bfc132816a92b7) (w 0x19c41258257051e 0x256c3d281350116 0x1d2428a8a0d0ebe 0x256e24e87a7094a)) (q (w 0x1b8c52a892711f5 0x22c38d80970052 0x1e4c1b487a70996 0x29561f78a2c924f) (w 0x256c2b789270f49 0x128c25287490a2a 0xe2c3194515893a 0x1fac1a483bb0d8e)))))))) (q (q (q (q (q (q (w 0xb7c3fa865f09a2 0x1454422492786d2 0x259c12784b892b7 0x2a3c2ad8921099a) (w 0x1b343a487f11246 0x2e2419c868d0d92 0x291c27886ab0996 0x149c22e87a709be)) (q (w 0x272c4ad850f0a26 0x1e14047808b0f46 0x28343af85370f56 0x19a43d244b98a2a) (w 0x1ea225cc5150972 0x23c3d184b90c3a 0x286c2de8b888a2b 0x14543c9878b0f4e))) (q (q (w 0x12e43d4808f0f46 0x56c4e145158226 0x1e942b786690526 0x14dc11382250a2a) (w 0x40c0b0415b8972 0x28dc0de8749005e 0x5ac265842512ca 0x213c29383510f4e)) (q (w 0x1e8c045871b0ade 0x56c25c87a9011e 0x187444d879282b7 0x1b243f888850dfe) (w 0x56c3d28a1b1712 0x12e43d48a0d0ebe 0x1f620adc08f0f46 0x12c2112c38b083e)))) (q (q (q (w 0x5840b2883d041e 0x68e19081a2844f 0x15e2214c5570851 0xe241cf44b180de) (w 0xda446d44b980de 0x6f443c451587d2 0x16f64f985668aaf 0x110a260c3e90981)) (q (w 0x175c0e6487987d2 0x13061b484c0839b 0x17ca2ebc26b0ad1 0x13442ad495b84e2) (w 0x121c16684849387 0x28364778670859b 0x1792547c3e10ab5 0xeaa2bac5df0aea))) (q (q (w 0x16bc27d45df8802 0x1572581c4cb09c2 0x66626481990c7e 0x11a231fc3e30abd) (w 0xfc44e142e385c6 0x2c4e29683ae961b 0x125c24881b709e1 0x17d4368898c9633)) (q (w 0x1360268610964b 0xc1a2f4c0690bd1 0x1402599c4a90a4e 0x295a59dc36f0396) (w 0x29dc3bf4a57823a 0x7fc2ae477f86d2 0x1f943f883a108de 0x212259ec2a51056))))) (q (q (q (q (w 0xf9412882590dda 0x4bc25b4b5587ea 0x110a25bc49b0922 0x2cd2209c3690826) (w 0x9642ae40918122 0x15725abc5d30be6 0x71612c81c50b3a 0x132c45c880f09f9)) (q (w 0x2ed45aa89ea89fb 0x1a9c3f884cb0ab6 0x1ab449186a51006 0x128c16a82f88b3b) (w 0x81c283891a85ab 0x95c2f3491b9106 0xd8c1f6844c8bcf 0x2d5608e894086c7))) (q (q (w 0x18424e6c0171399 0xb1424441d183a2 0x1fc5b14489823a 0x2d861c7889096bb) (w 0xe3c00b80131121 0x2dde257888c96cb 0x14e424883550789 0x14e416c899c86ab)) (q (w 0x19ce22f8672933b 0x158a5bfc24f149d 0x2d8a5c2c25909a6 0x15c41474ba58026) (w 0x177e03d85de974f 0x162c2264bb7921a 0x2eee56a85d08b17 0x102e18583110815)))) (q (q (q (w 0xc5a1c0c34d0701 0xd3c16a42d385a6 0xc5a16acaaf1632 0x2abe1e8834d0656) (w 0xf741f7883b0759 0x29044d94bc5872a 0x9a412149b39606 0x6f414a82930496)) (q (w 0x1d9c121c4cb1366 0x26442b785331367 0x22c3ac4b038eca 0x1d9a032c065178f) (w 0x12a42518765146e 0x115420880650eba 0x1da42aa80830e82 0x13f2032c08d0ec2))) (q (q (w 0x1d9436d88530396 0xd6c254837b0946 0x213c52b875889fb 0x1d043b384b30a4e) (w 0x295e3ae87690106 0x295c24e82cf0ec9 0x1d041c284fd0eba 0x1d843b485550106)) (q (w 0x922032c065011a 0x9264df81f3037a 0x206c25586bb0e82 0x1d643b388531606) (w 0x14a4457884f0a66 0x2343b080650ebe 0x1963b4875b0aaa 0x1d8442986bb0491)))))) (q (q (q (q (q (w 0x1d9c3b4875b1096 0x149c427875912a6 0x19a425483050e82 0x100c3fd42498ade) (w 0x1dc2da830d861a 0xa540bd829289fb 0x267427e8a2d037a 0xcba0bdc3dd011e)) (q (w 0x5ec3b084fd870a 0x26442a8875f0a22 0xf74032875d0a66 0xd6c12487650996) (w 0x1d944d9856f08aa 0x1d7a0bdc2490ade 0x24c29b899109fa 0x132c2b780650ec2))) (q (q (w 0x1f72049c2490eca 0x23c3ac84fd963e 0x1c4c0bd84110126 0x1d943ae856f00ca) (w 0x90a032c3dd0492 0x128c3b380938ade 0x9243b2866900ca 0x5ee44d86f680cb)) (q (w 0x214c54388b907e6 0x1d043b3875f0996 0x19a425784a3177e 0x1fee03282490eca) (w 0xdb412585af0a01 0x1436d80d30396 0x25c03b84cb0052 0x1d7403282490eca)))) (q (q (q (w 0x12ca002c0770ff6 0x19a412481390322 0x1945a445af8ff6 0x11a4281832e80cb) (w 0x26ce45c86bd13b2 0x132c3fd89030eba 0x1d7c1f982490eca 0x1600286f70b5e)) (q (w 0xdb40de800d0db5 0x104459c896506b6 0x1294017876700ca 0x1d9426580050e82) (w 0x1fec3ae86690492 0x1960478758800b 0x249a124c4e51145 0x2d843b085af882e))) (q (q (w 0x128c3ae87690eb6 0xf7400287631116 0x249e26588108ff7 0x13f23fdc90d0ff5) (w 0x92c2ae490d883a 0x192c37b87f1126a 0x105c2d783bb07de 0x1b6c26587690eb6)) (q (w 0x1d8414f84cb0c4e 0xeb419a83ab0706 0x128c3b2875d0ff6 0xf543a0888b093a) (w 0x16be29480050ec6 0x26dc3a0865b0eb9 0x1d8c20b84e1146e 0x16bc3b38761000a))))) (q (w 0x222e04687128ff7 0x295e30d8ad71319 0x222a581c0050ec5 0x16c456b4bd1883a) (w 0xbd38f3e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165047054264762387),(1,8120885333),(2,136904298627124),(6,114361021636744),(8,990900232534597780),(10,1040433780048076967),(12,7231862353554629075080),(19,324269069849141254),(30,3166850113202627106908418604445470220431294481),(31,9076843046387410387110),(32,1207024626472026125),(34,7674638263315883761806),(35,8301958157414907936913),(38,851267751284711567),(40,7637771794018121015439),(44,15099961385),(45,6494042131301458346120),(46,8301750991832115978376),(47,66800826171962781559038094),(48,1612380483202375781),(50,118209580023860),(51,8121000028),(65,761166616981053492),(67,3456759802112509794809805772585385953121837074),(72,210031417614384),(73,136904297996389),(76,1491011),(77,4103783616181501415114185394263097689241886737),(78,60479448416304),(79,30528771538038851413549064),(82,105015844151468),(84,67),(85,75264155684704446714396840),(86,117110136520868),(93,4464530930843183751197),(97,17181409343),(99,1040435979809628329),(100,136904298799161),(102,16040706225),(104,8117490733720444027025),(108,1384605),(109,8560302672830822645896),(110,1121517267924459677),(117,990909028627619988),(118,140748831056029),(119,1540282755714834502),(120,17181311037),(122,51509734915701448700046742871064485906),(125,229253879078941),(126,32040223829836485148082213),(127,1315111021287211045),(128,140749770662045),(130,66527701991480),(135,1062977070777794733),(136,125906699329684),(139,113945723002602888676941831),(144,495452590638030895),(145,486435494503555101),(146,3800421137435886804999),(147,47834058006536),(148,67962785130303199864809363265345060873),(149,92915846799445),(150,1860040527677186103),(152,127005875388591),(153,126034501646439364973371412),(154,15100870713),(155,9445768886572989333532),(157,1697916440059617321),(159,125355667783708),(165,990909026547171389),(167,3481957),(172,1121523314164293729),(173,136903426236500),(175,11437445230550093045801),(181,12819292332),(182,32038784983802034472189980),(184,125906229543069),(185,1769972931565568044),(186,105015575683230),(187,92362802389045),(188,1008927269252923420),(189,110512998613020),(190,1585388571379556425),(191,66526158168093),(192,12483674284),(196,2256054939517047290581659141443461270534648353613335044134),(199,105015844151461),(200,136904701649109),(203,9003056068993060511908),(204,1711498165293916308),(206,140750106206367),(207,202317387661359),(208,1612345298225864751),(209,1477231810236194886),(210,11437233557518980341775),(212,959379434061930644),(214,128452426897000134244352014),(215,210010882039847),(218,17181302951),(221,140749636362385),(223,1387141124581662756),(226,940923892433778512262898786312),(230,32038674262801896899411984),(232,103915728380049),(243,454916894383292489),(244,195719848296484),(249,13208364209364596613161),(251,6896281734222595728917461140414470),(252,1860043277261791305),(254,14295670921),(258,31133566349611409837727764),(262,103366241058964),(263,125906632220841),(266,23019184222),(268,16711950549),(274,1540287703517159497),(275,614087780099689331463759888520),(276,32040297805993102333558828),(282,118208774602782),(283,14430150837),(288,15975159623998677336090),(289,17180713061),(290,1585320401323090000),(292,274854728687051448666814791724),(294,262463237855265752723526688774),(301,11363739317949035880468),(303,140748159950993),(306,9445746370773809078420),(307,210013029785671),(317,12819202207),(318,25636093999),(319,14094357434427549212711),(321,1540284404713701427),(322,4464364293807875063816),(328,140750105337905),(331,262470492295739760873408970758),(332,188022797295683),(333,49183504813246471907401932282905296902),(334,1031427681043259561),(339,16040648895),(340,1459212463857270853),(341,1459221259950293061),(342,1459221260487196741),(343,11363739315200122454036),(344,210012559884319),(352,56830784619348350871534152232666021906),(358,886463599641378489965073776712),(359,454914145604223049),(360,12027736550504854511622),(361,981902929958609095),(362,75264709114057053536067782),(367,1585320401323089993),(369,107598382897339361682595911),(370,1477295581642129416),(374,423386197889843255),(375,12101455965657785245703),(379,1646773),(380,127557309112518),(385,140749300818077),(386,140754200338601),(387,9003056068993060798660),(388,15053020595190753755202),(390,1013422626704695444),(391,120960574455945),(393,1720563079983022159),(394,13490266133),(395,14631420108),(398,122060220711091),(401,274855635860932423614562992156),(402,9039976579837755703462),(403,222108194734179),(404,14295670920),(406,120958427046042),(407,3984951634066867372105),(408,1121506819946389668),(410,1121517267924459668),(413,202317387915335),(417,92369647484968),(419,1022653928924204386568060395590),(420,227054990254153),(424,134702926586022),(426,70126220951342273326080198),(427,17181909205),(433,1585320400316342304),(440,61151302968112410296877011224295252009),(444,123709689569425),(448,1008928926104912016),(457,1040455223679312073),(464,12544240880419607224340),(469,120960574849172),(473,1396149973103861813),(475,13208364209366274596947),(476,4464548966683512340512),(485,2150173130585244568318257590927387),(486,1531276106215890964),(487,1891562427138105370),(490,136905574113449),(491,3800484172986658979881),(492,17180385329),(495,1585320401255964704),(499,1585320400853245984),(516,123160135106716),(517,123160135065756),(519,188022797328471),(521,12986944727639021772873),(532,2150173131189928875084353894891550),(539,463922444504809542),(546,11274756136),(558,9187550532977523703905),(561,2150145887743171664255145149112326),(566,227056064143447),(568,3800358080443094016008),(571,1062977070777794724),(572,135805055606953),(574,3456759802112509794809805772585384853140291590),(576,9150598491985956544632),(580,31133049917339089525686313),(582,64078824472298022133989436),(586,3210116305583805448223),(588,1044945627757322376),(600,14647097636781151133702),(603,5030646720144552362011631673721015),(604,1531274456545533971),(608,454916894987296841),(609,1932097572630618185),(610,15386422082203537784882),(611,16077700082177641593341194530323416975217707548710),(614,1657385142790660173),(615,210014103625815),(618,8032745358954830512807285652668457),(620,12616982577),(621,15906668716),(622,15906472108),(625,1482921),(631,16040902862),(632,16040706222),(635,115461603283169070765817908),(638,454915245585391647),(644,66526627930141),(646,1008928925903593630),(650,436895897998516255),(658,846763051944411229),(678,218259904036963),(679,1153058405146722376),(682,17181909224),(683,97314161860670),(688,3984879556679472398365),(694,1720435537305067551),(697,32039965665507936892502022),(698,11400551763843150684201),(699,22951977047),(700,218257487446022),(701,56631157776457),(702,1751958533056086060),(703,222655533957126),(704,224854557212678),(705,1603340847750471748),(706,27985281116),(707,53332153114694),(708,24764162104),(709,4464548965584470474784),(710,3547445),(711,3514711),(712,123710025072799),(714,3547409),(716,3252501),(717,1107989424464371881),(718,1697915340413485085),(719,3350811),(720,3514653),(721,3547421),(722,1745097),(726,3318049),(727,9187518997331348455476),(728,3252517),(729,136351723749406),(730,1013431426019328157),(731,12685058222),(733,3252519),(734,8121073758),(735,8121016414),(738,224307217989731),(739,12752126013),(740,3547433),(741,614066016483078871639887855645),(742,9150598493085333971064),(743,1783483730447679532),(744,1819512527466643500),(745,1842030525603495980),(746,15384863813639971684378),(747,210014103363639),(748,15495544278082228994074),(749,14352044320389790793794),(750,14499618272979467206722),(751,123709353918621),(752,3416373),(753,3121461),(755,3136315818489950912541),(756,117111142457365),(757,69292256807204660901575868386531156004),(759,3137847),(761,4021795574920528740398),(762,3547447),(763,968366283089698856),(764,8154411193433619882016),(765,544988887400448032),(766,14295670932),(767,14942340130748496445506),(768,15385007946422381330458),(769,108209781791927237838544937),(770,436896998315597879),(771,8560325178182428033160),(772,3984951630217435586589),(774,1121523865865715808),(775,136901815623861),(776,12685000861),(778,3252549),(779,3318085),(781,3252551),(782,56631359103049),(783,229254953082957),(784,107598198429891477224464425),(787,486428896494166033),(788,3481929),(789,3514697),(791,4464566959640202780692),(792,103064911073761410653954068),(793,14610298737421724516418),(794,229254751731762),(795,4058770140507771895876),(796,9003042556542897651821),(799,208913316880444),(800,136905708314793),(801,419245489656327940694835022077740082954246),(802,12581134368566422183977),(804,1121496924677243028),(806,423388948346871828),(808,968373986717589544),(809,4058770132809982533705),(810,8486321982370728190006),(811,13134568224770857803817),(813,13490266260),(814,66524144902175),(819,134154714497172),(820,16712007905),(822,51177427936563469323099978281175384070),(823,1117012568181407864),(824,454896551471783977),(825,8560329707622524969126),(827,232759024547746369773009969159),(828,136904768676053),(829,16711999717),(832,3726683706233366847517),(834,1112516666678935748),(835,117107921231941),(836,6678266345769281429577),(837,215426352508435134311181918215),(838,8560329705973257527465),(842,3022969),(843,1950092727270432818),(844,129757741654185),(845,227055728476210),(846,1724912745901908018),(847,544983387359059999),(848,3726683702386619752477),(849,1396182409099534389),(852,544994933439070225),(853,16040648878),(857,1396182408629755935),(858,544968543952085012),(860,208912914022429),(861,8486403092793753395252),(866,13134568225872584286281),(867,14648255077280830267458),(875,12101501001654058950673),(879,136905708437729),(886,210031417851951),(889,136904701550793),(893,136904701649097),(901,13209409044479287418887),(903,1878054926522138643),(907,197),(915,136904701649065),(917,15975344269384107860009),(918,32644797613768524266119209),(919,17614360255194815450199064448174727207),(920,17181409329),(921,15237433991081576816678),(922,250093509754502660037707898900),(923,382838957098115092),(924,11437256077716543168550),(925,886458763938100011655152197670),(926,93091014622876103306788905),(927,121503283281968),(938,9187491958685784670262),(949,27986206821),(951,544988887534264349),(959,454916894383218758),(961,140754200207543),(965,136904567234743),(966,1031424932129833108),(967,1657384041869451309),(975,732948758531378035581132259336),(982,123156644495388),(988,14765432989),(993,12101501001654193168401),(997,188022998622293),(1000,1603338098971156521),(1003,9445759841431925784592),(1004,12618036868861838114889),(1005,125356406054964),(1006,210013029589023),(1007,188022797295701),(1008,62644818754065449564296782821318008902),(1009,1026940575633997924),(1010,3416421),(1011,24025817155),(1012,134152566751389),(1013,3383639),(1014,3383607),(1015,210013230915615),(1016,3416445),(1017,3121505),(1018,486442092378947664),(1019,14056855885013754445856),(1020,25636429886),(1021,75263528436839900422905908),(1022,47832514355231),(1023,8523427186985137373320),(1024,1531274456680013844),(1025,3383679),(1026,3137917),(1027,423385098378190877),(1028,125906229543060),(1029,1098995421161267348),(1030,1540278906820042759),(1031,3121521),(1032,60480388038736),(1033,1612349146651205702),(1034,207264250519583),(1035,66526762221624),(1036,120960574963893),(1037,140754200338633),(1038,187473041481813),(1039,30528513261094473547677716),(1040,495449291633688608),(1041,1098994319703179412),(1042,140752589668445),(1043,3579091739247999860816),(1044,29319919527919614859403281),(1045,3416405),(1046,29319919527918515348176916),(1047,73753182891143743537709225),(1048,900801844728102964),(1049,3514721),(1050,3449173),(1051,240188780772708476631948460052),(1052,108211478923908318638039113),(1053,81919253839900),(1054,12483698857),(1055,210563859578960),(1056,3023207),(1057,3579091739247999860809),(1058,136905574121655),(1059,1040435979809603759),(1060,262470492037476332793191841836),(1061,140754200461527),(1062,1153045214363574429),(1063,140754200461495),(1064,1121531563521679529),(1065,126455917699124),(1066,1540287703248683081),(1067,544965795038658580),(1068,881516675039932465394288762946),(1069,140750106321041),(1070,274854728576330451827911147564),(1071,210474592166826171374978236436),(1072,262474118076966323544475885574),(1073,25569468472),(1074,29319845709414273399390228),(1075,51509734935509093791522631834990166022),(1076,3514709),(1077,3449209),(1078,227056332455986),(1079,1044961022799683748),(1080,3383655),(1081,463926290647785513),(1082,104466222629009),(1083,3137895),(1084,1585320401457291344),(1085,140749770719389),(1086,1044934630963486856),(1087,1031424932129874068),(1088,125908377051314),(1089,20737392700),(1090,208913719271453),(1091,1212425),(1092,106389051217826614903808017),(1093,118209580007454),(1094,136905708339413),(1095,25503178812),(1096,1121513419298078868),(1097,3121463),(1098,53329870970909),(1099,118211727753246),(1100,1286280),(1101,1646749),(1102,3578920581019199635485),(1103,1098995421161226333),(1104,3449175),(1105,262471398990104467996261335084),(1106,210013633912911),(1107,3449161),(1108,29319919473868721810046984),(1109,3468267139824309649446),(1110,1896059428487610376),(1111,140754200477909),(1112,3911092595229719101446),(1113,12483698833),(1114,1153024870847832212),(1115,32643948860874751408914468),(1116,25502195804),(1117,486442092378849357),(1118,27985150012),(1119,23690182716),(1120,436899746759016480),(1121,11363464596172743024676),(1122,136905574113481),(1123,117112082825397),(1124,13134969048988199067689),(1125,1396146674501730323),(1126,8523427179288220278920),(1127,11437260579666835972134),(1128,229253879316557),(1129,23690199102),(1130,66526627987512),(1131,13909331475868269846596),(1132,1724931989905834064),(1133,436899746758975519),(1134,1711491568358785132),(1135,89464237146016167670128678),(1136,12544222866021097578525),(1137,3468240117676453969951),(1138,53332153114644),(1139,125356540272694),(1140,981901280825409620),(1141,3579091739245717749789),(1142,3210048751589394915359),(1143,92367097372725),(1144,9150404802561591402581),(1145,188022797295635),(1146,8523364145387318870070),(1147,140754200354985),(1148,120960574849181),(1149,193520556302353),(1150,3578920582118912606239),(1151,544969643530838069),(1152,125357748232264),(1153,8412616116498780954676),(1154,8412616117598292582454),(1155,12654718662534915981320),(1156,4058770141607484588068),(1157,4259907890711128915433778833520477408720232489),(1158,454916894852833311),(1159,1477234008990990344),(1160,47834058006576),(1161,11363446580124630491177),(1162,382836758209249309),(1163,210013633912919),(1164,140750106321055),(1165,3394583748519789887508),(1166,486439342995816468),(1167,486442092378849309),(1168,25501802541),(1169,3481969),(1170,32644576221334235246886944),(1171,60479918276688),(1172,12101519022650443767878),(1173,1855527031841275972),(1174,1031441426750709908),(1175,2924841),(1176,134153036554421),(1177,109960827248721),(1178,120958896808081),(1179,12544222866021097775172),(1180,12751183921),(1181,14905446627756126617644),(1182,136905708339381),(1183,6715317457704702353462),(1184,1396146674501853222),(1185,954849988931477588),(1186,1098995421160382485),(1187,900818888030822452),(1188,9187586561771118952500),(1189,1071983720276877513),(1190,188022327394355),(1191,27985223772),(1192,89464237146016167200342024),(1193,140754200355045),(1194,125908847075476),(1195,963862685744357416),(1196,28723347516),(1197,32946549349748971776983095),(1198,1040435979809603750),(1199,10957829906074121445417),(1200,11474127041817504694280),(1201,8117553784115361456276),(1202,59380540882992),(1203,59379936518185),(1204,1013430876867526815),(1205,262470492369558262365773406226),(1206,9003056068993060470893),(1207,54500497985452321684511886754214723590),(1208,1098996520874180756),(1209,210013029621815),(1210,14295670953),(1211,1747442840008982597),(1212,15200572027032037662761),(1213,391859900852183060),(1214,47834460495901),(1215,8120926268),(1216,74357129206533206764601396),(1217,1860047126156468294),(1218,544988886124961809),(1219,1531271707766267924),(1220,208914457780309),(1221,136904768659639),(1222,25636429918),(1223,1531270608053313556),(1224,136905708282069),(1225,1585320401457291296),(1226,136905574064343),(1227,136904298913973),(1228,3121509),(1229,454910296508039204),(1230,1040455223410835663),(1231,15237506057472647290921),(1232,16376307922),(1233,6715317451105015078933),(1234,9003042556540749717573),(1235,1477234008990973960),(1236,1116992775226073129),(1237,6715425576530815139861),(1238,210013029638203),(1239,126037453485803870320500804),(1240,7379508363184359145493),(1241,3984951634066867298372),(1242,140754200223957),(1243,495452590369857609),(1244,8486204891529061244949),(1245,202317388111920),(1246,56631627218982),(1247,262474421378404452066816032809),(1248,1013430876330254481),(1249,25502122061),(1250,1098977826827305097),(1251,16376045746),(1252,210012559826975),(1253,117658348167263),(1254,14765695141),(1255,140754199961781),(1256,70126220951341722898981033),(1257,1044962122512638121),(1258,11363464597822077575188),(1259,32644649999299481734447124),(1260,3449189),(1261,262474119626695511910847709250),(1262,9076870067985173766183),(1263,15053020599039849799746),(1264,3579091739247999860768),(1265,544979540276445192),(1266,210562785665106),(1267,1116992766971650089),(1268,15238051037014467002455),(1269,25502195772),(1270,846844682090599971607034609671),(1271,544992186069606473),(1272,103366625956796000781901830),(1273,3137657),(1274,66526762426450),(1275,11437233557519181668393),(1276,6287809440369688638746682680713234),(1277,936859236700323909),(1278,210562785665109),(1279,8120942654),(1280,12617949321),(1281,103366240018453),(1282,89464237146016167670128648),(1283,107602810147447198309589033),(1284,93091014622876103441031209),(1285,125356607307806),(1286,6198650999850685341737),(1287,3800421132487144644616),(1288,1098995421160833161),(1289,3800484189480675614749),(1290,188030649090135),(1291,14295728309),(1292,66526762164255),(1293,126458065182804),(1294,140752589668433),(1295,1212561),(1296,614092012668439745799516389540),(1297,47834460512287),(1298,299606879163130949701845794822),(1299,66526292402207),(1300,12684566620),(1301,1531279404750774345),(1302,59379802570800),(1303,5030646718633210493919930423828551),(1304,1031441426616492201),(1305,12617949341),(1306,1482909),(1307,56631627595817),(1308,1482897),(1309,1477220814515478536),(1310,1697917539571130438),(1311,118211795779765),(1312,17180385341),(1313,1153056756819443887),(1314,4464607518426269147177),(1315,1108016912255041711),(1316,846844682422641374280125186103),(1317,1783483730447704105),(1318,89462835193463816898027528),(1319,262463237744594294381817946130),(1320,1531274456948449300),(1321,963849490866249769),(1322,486442091439063069),(1323,115464480421259484091482178),(1324,136905574064311),(1325,136904298651829),(1326,12752224305),(1327,900799095143538729),(1328,3449191),(1329,1745077),(1330,1396149973103861779),(1331,202324166148144),(1332,2023637),(1333,1531270608053510173),(1334,136351723749462),(1335,227056064061510),(1336,436900847075967008),(1337,9003074083391570354340),(1338,74772428259356),(1339,1878056576460955721),(1340,936845490053587080),(1341,11437233557518980292615),(1342,27985223740),(1343,196819494412358),(1344,711654512695975969),(1345,210013029621791),(1346,24696938576),(1347,14056914439506230026281),(1348,202317320953929),(1349,262470492037476332793527459884),(1350,1108007568553976006),(1351,208914457829467),(1352,136354475770032),(1353,229254953181269),(1354,17614096554156082120650568836170743836),(1355,11437233557518778941471),(1356,208913383776285),(1357,25635987503),(1358,7181353014),(1359,1040453574143418569),(1360,208914457813083),(1361,195720251220004),(1362,93693817303195487094300710),(1363,25502244956),(1364,208914457518133),(1365,1878056576125411405),(1366,134705074331846),(1367,14967087313),(1368,1459212464192815173),(1369,1603340847884836932),(1370,1603336998922854436),(1371,25636462686),(1372,202317522313264),(1373,25635971103),(1374,208914457436205),(1375,208913987674157),(1376,12101501004952929615880),(1377,8781690632659889864870),(1378,114362699792580),(1379,202315508604967),(1380,13909124285543915888678),(1381,14610298739071461736514),(1382,1932097572630560800),(1383,1715930838434857028),(1384,810723254305456144),(1385,9932701712),(1386,14942340134597927993410),(1387,14610298741271156064322),(1388,202316918161456),(1389,1008921229187940551),(1390,1878056576460955716),(1391,74357498236005667501949096),(1392,23958708286),(1393,454916894383218724),(1394,1603336999258398793),(1395,66527232278596),(1396,15089819494550180372486),(1397,1396149973305196599),(1398,1711491568357990481),(1399,500950148459655934462180834256782610472977),(1400,229254684647484),(1401,1585320401457348681),(1402,756684461185761320),(1403,14765695124),(1404,1153045213558153375),(1405,59380540866640),(1406,56631627579472),(1407,1646740),(1408,454894352247103517),(1409,136901278040116),(1410,544988887534608416),(1411,136904567349449),(1412,32644723754741232325337108),(1413,1745032),(1414,25502064717),(1415,1585320401322614801),(1416,25703448636),(1417,1031441426750668948),(1418,1286289),(1419,6678478012749254500381),(1420,9076843046387410649286),(1421,3375225),(1422,1657384043010195473),(1423,25703522396),(1424,544988886124978205),(1425,136905708314825),(1426,20871700574),(1427,63140520562491190380812954459311554604),(1428,227055460081749),(1429,544987235649757215),(1430,207272102576215),(1431,940866469896341487660124225542),(1432,1121527164602982497),(1433,9187509997280530342084),(1434,25636356175),(1435,195719982784580),(1436,59380540883024),(1437,1657384043010138129),(1438,126034501646455309838393397),(1439,1603340847884836900),(1440,66527835963448),(1441,262472003526792244406432153644),(1442,11363446580124630360084),(1443,3088695),(1444,136904298971356),(1445,134155184283858),(1446,136903963353298),(1447,108314513285268),(1448,208913383727149),(1449,12986944728737324982289),(1450,11437445227251558162473),(1451,8296446394363245077441348670701597),(1452,1121524411662123108),(1453,1031427680908943508),(1454,1745065),(1455,123709958094929),(1456,1121514519011033236),(1457,1384596),(1458,136903627808933),(1459,93090424327065744601137181),(1460,15369429173),(1461,206716306645045),(1462,1878054926186635317),(1463,11363464596172743024660),(1464,136901815607474),(1465,11363739315200122396692),(1466,1585320401322639391),(1467,1121531561441304745),(1468,1873531533605134386),(1469,1031445275242733716),(1470,136904298799273),(1471,2150098844510410864820870543892498),(1472,1022438075987951764),(1473,1121530463203934262),(1474,208913383661597),(1475,140754200477877),(1476,210014103674967),(1477,1031442526463664276),(1478,12101555048698482335814),(1479,1035920832222511120),(1480,1008928926910234782),(1481,14765695133),(1482,8560104498502420471974),(1483,2150158270771006118243477641109550),(1484,463901551636160559),(1485,32038969451239472898392070),(1486,8412679160296561352741),(1487,202317522141229),(1488,1657385142522028080),(1489,1711570175923159117),(1490,1384613),(1491,136354475786428),(1492,12101455969506814402628),(1493,206716306628649),(1494,130881457479341079869710374),(1495,93091014604860055328464916),(1496,127555161366694),(1497,2150173130585465956269840052797468),(1498,25300926543),(1499,123709353599124),(1500,123157584019486),(1501,262472608284849956900372332588),(1502,14765695172),(1503,14765695177),(1504,936859236700815509),(1505,3726679198787327926313),(1506,9002970490146122342452),(1507,98966717251636),(1508,25300942925),(1509,229254013558861),(1510,1396182408629755942),(1511,123151745204254),(1512,968372882441494580),(1513,3300654585723424279130376888531597793486487560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cee2fa8a610e75 0x1d9209dc4cb0275 0xdb4265875d1462 0x13fc27d86db06b6) (w 0x2f1a518c1bd03ae 0x92c2ae84d31516 0x1da43ad8a31051a 0x1094211871304d2)) (q (w 0x248c2678569131a 0x1ab45e487f11006 0x1d9c2a086a70d4a 0x1db4001875f10a6) (w 0x8fc3974a31800a 0x116424284870c6a 0x8fe26484d308e6 0xacc11f83711375))) (q (q (w 0x29ba11fc52d05c2 0x4ec3b2823f0d76 0x108c1db85dd0c76 0x200c49184cf131a) (w 0x1a943568bc910e2 0x4d42a18b410d4e 0xc3af8a310e82 0x1d9c3b4875b10a6)) (q (w 0x8fe002876d0876 0xdc6389808d0ec1 0x17cc4248abd1375 0x9d41368421084e) (w 0x200c491898d06e2 0x1a943568bc90fe2 0x1d6c2a18b410d4e 0x1d9c09a823f0ed2)))) (q (q (q (w 0x8fe002876d10a6 0x21c44ec82e31025 0xb8e22d86b70d7a 0x65a1b8c41d06e1) (w 0x105c1b841978212 0x1db40028763076f 0x18ee1f4875e890b 0x20cc33c86bb8886)) (q (w 0x263430e86cf0ec2 0x200c27b472f86d2 0x130422187650cbe 0x1d92518c36907d2) (w 0x1fc440188b909ee 0xb7c27bc6610cbe 0x14cc518894894df 0x2ce2397c72f0ece))) (q (q (w 0x12ac3b387650996 0xda4242872f094a 0x12163b680050ec6 0xfa457181451459) (w 0x16ba397c4cb06d2 0xfa41f7875f1076 0x1d8c30e8a6f0ece 0x1fc44845af800a)) (q (w 0x5144ec846f053e 0x2f1445c8a2d0d7a 0x13043af8529071e 0xda433d87650fb6) (w 0x149c5b28a729123 0x20cc24384590d76 0x1b3c264814114c2 0x2ce404e87650d96))))) (q (q (q (q (w 0x1d9c4298a37131a 0x16bc3b083691122 0xedc00287630e82 0x1db40028763090a) (w 0xfa45df875e800b 0x107427e814187ba 0x23404787130eb2 0xede3ae8b070eca)) (q (w 0xdbc22480e702f5 0x121e03f875e890b 0x1a424384170c99 0x13dc2428ad1012e) (w 0x1d741db8761082e 0x2dec3fd8764890b 0xfa41f7875f1076 0x1d741db848507ba))) (q (q (w 0x1d740648763076f 0x1d9a002c76d000a 0x121615e82d714fe 0x214c2578a870e81) (w 0x2ab446285530ece 0x14d435b8871090a 0x121e58387650996 0xfa42d7c8bf0885)) (q (w 0x1b0c5d686b68c9b 0x22460f18a4e8d77 0x12a63b284a90eb9 0x2526135827102d9) (w 0x15a4368873b0d95 0x2bec24389468e77 0x105420d85f30ab6 0x9c4135875b0822)))) (q (q (q (w 0x2bcc3ae44878e76 0x13dc51b8765160e 0x1bda243c11d090e 0xfa41f7875f01ba) (w 0xeda06ec48707ba 0x374243c761136e 0x11fc429876d000a 0xe3c44f88b881bb)) (q (w 0x105c2f687610fe2 0x14a40f188ab0436 0x3dc3af8a8b1092 0x11a4235829f1206) (w 0x2b943b4875b0996 0x62227bc75d0eca 0x1afc45c89eb0e72 0x53c2fa85c90d22))) (q (q (w 0x1d6c27b867f0fca 0x13943b284cb0ed2 0x3dc0e388b68313 0x159445d8a8a89ef) (w 0x227e1c78b4c8e73 0x22e43af88b787ba 0x17b43b087f114ee 0x1ce4455821b082e)) (q (w 0x1da43ad81890a0a 0xda427b84e709ca 0x6263b284cb0eba 0x6241f084150fe9) (w 0x1d741b487650996 0x3743b3867b000a 0x143c2a941898eda 0x1dfa10dc53308ba)))))) (q (q (q (q (q (w 0x14a424d875f057a 0x13de3ae85330a1e 0x28b435e81431159 0x78c34b48ab8ab6) (w 0xbc442487390c5a 0x1da43ad8143038e 0xf841f684e709ca 0x29d20a1c3691156)) (q (w 0x1a4c453890f0042 0x22ac1f781430a02 0x1d9426580050efe 0x1d741b481890cf6) (w 0x1d9c26f821b0946 0x1615e876d01ba 0x50e20884171301 0x1fd45e284c10ebd))) (q (q (w 0x1424d851f0286 0x6241b4811309ee 0x132c10d84a30eba 0x19ec3b2853309be) (w 0x163b680dd0ece 0x13e20a1c67b0fb5 0x1d7c379875d06d2 0x1fc4491855b07d2)) (q (w 0x1db40a186c90d9a 0x2e241b885668287 0x3743b380050286 0x376518875e800b) (w 0x12a2032c00500c9 0x1d9c42989b7146e 0x3741db4143882e 0x1fea06ec4170eda)))) (q (q (q (w 0x29bc1f783951076 0x19ec25187650eba 0x37429485530286 0x14dc0328761082e) (w 0x163b680050eb2 0x21c43ae848505a9 0x20443b086b706d2 0x1d7c1f480831172)) (q (w 0x86c287852909be 0x1da429983d5094a 0xb32032c7650996 0x21c440180dd94ae) (w 0xb8c1b383610287 0x20c45c88110d6e 0x132c3b4875b07d2 0x19e4243418988b6))) (q (q (w 0x1d9c42981890ebe 0x143a0876500ca 0xe3c5a542e38eda 0x26dc408876107ba) (w 0xb8c257875d06d2 0x214c0c4875f0a52 0x1d9426580650ece 0x19600287410eda)) (q (w 0x20bc34283330751 0x20c3ae875f0566 0x146429a8761136e 0x154c3b388530a2e) (w 0x19429384ab0cf6 0x143a0876d0ed2 0x1960e38500800b 0x216a0c4c503159d))))) (q (q (q (q (w 0x2c0a0e8c87b03a2 0x1c4a002c76d000a 0x13406f42e38fba 0xdcc1c98316809b) (w 0x1abc419824486c3 0xdcc1b8c7630a82 0xcac1ee835b062e 0xea65578a9f0ec2)) (q (w 0x1d841d483f906e1 0x2abc1ee835b153e 0xea634c876486e3 0xb5c20383d30789) (w 0xc3b0853906c2 0xcac55783710ebe 0xa45d288cc86c3 0xe24527821e86e3))) (q (q (w 0x2a5c2e843b78a0e 0x263c036857f149e 0x1d0409a8023076e 0x24a4178876506e2) (w 0x1fc43158a99170a 0x1a9c35785f51056 0xaf438985410d62 0x23c1e2808d0eb2)) (q (w 0x1bdc00187610a72 0xfe41fd83d30ebe 0x1da43ad831706fe 0xcac55783dd06b6) (w 0x2bba1b8c3610eba 0x119c3b2845f064a 0x55451d85010226 0x1724315892302a6)))) (q (q (q (w 0x152435886af0d5a 0x1d0409a81cb004a 0x253c35343258a7e 0xc4e9875e876f) (w 0x128424885390ec2 0xd3c1db876508be 0x1b6c19285410696 0xdc41a7834b06ea)) (q (w 0xd843ae83dd06b6 0x1d8c0be875c864b 0xc942a086af1066 0x14e4546417d86c2) (w 0xc44203817d0ec2 0x2abc192837d15b6 0x2e2a0bec3610656 0x2bf43b2432580fe))) (q (q (w 0x1d9c1ee835b064a 0xadc417432582fa 0x132c5a08765026a 0x2bec42982730992) (w 0x2ab41e287130a2e 0x23c3ac8767011a 0x132c1d4823e86c3 0x8fe3b38afb0992)) (q (w 0x8fc192889b0811 0x5f41ee835b05ea 0xc5c1e98360847f 0x8fc195835b06e6) (w 0x8fe1ee817d155e 0x1c4c11f88db0ec5 0xd6c047808d0eb2 0xa4427f423f87ba))))))) (q (q (q (q (q (q (w 0x25fc42987f90496 0x200c1ee835b089e 0x150435689230d4a 0x2522148c17d0ece) (w 0x2bec3fc8759031a 0xe3c1e2853d12fe 0xc442058407015e 0x1da4148837d15b6)) (q (w 0xcac55783dd06b6 0x8fc2a086a51006 0x2d0a11fc17d0ece 0x263426884ff0386) (w 0xde44298a990db6 0x1d8c20083f90dee 0x248c2ad818d048a 0x1ab43f888031066))) (q (q (w 0x150435386a50d5e 0x1d84001875f12fe 0x1d6c0be8767047e 0x5f61ee835b0ed2) (w 0x2cca0e1c5351519 0x8fe49682b30a3e 0xc441a581c3080d 0x5f400241c38656)) (q (w 0xa461b7888882fb 0xc4626f894b10a5 0x117c24f81b7092d 0x13bc278853905ae) (w 0xc96185850c836f 0xb42195c2a1126d 0xb4617582f3003a 0xd2e20d835d0885)))) (q (q (q (w 0x200c2ad83230acd 0x1a9c35282390fe2 0xc8e2a089ff12fe 0x2842015c02b14f1) (w 0x16743b2435d80fe 0x177c58985430dee 0x254017800b026a 0xd861c787690eb6)) (q (w 0x162a187c095061d 0x1db44d4836b01ca 0xf743a086db0eba 0xc4005871316c2) (w 0x254187802f0052 0x110a1b8c08d011e 0x1db21bac56709e6 0x2c3b18b6106c2))) (q (q (w 0x256585809506e2 0xc5a1b0c84109f1 0x23aa1b8c3f907fe 0x91c052437987de) (w 0x91e03b830c814b 0xa9426585830741 0x25ba186c7e51056 0x1cda1bec38b071a)) (q (w 0x1c021c5c91500e2 0x1e8c3b083a9922a 0x1db448a870c876f 0xc3b043d38f5e) (w 0x1522203c75f0eda 0x1802205c2a511ae 0x1d92227c38707c6 0x2d1c110446795ce))))) (q (q (q (q (w 0x2032242c2730a86 0x13ac5cd44878a0e 0x1ac42fa8a488923 0x12a62a186a50fd6) (w 0x9ac2b288f30921 0x26425e870b0952 0x1a9443887eb042e 0xc7c5c644918a86)) (q (w 0x1a9c3f881a30ab6 0x68e2a086af0c56 0x12a62b581ab0acd 0x238a275c0a301bd) (w 0x14d449e44ef83ba 0x13de116872c89e3 0x27da286c4ad13a5 0xb641aa4553845a))) (q (q (w 0x70e1a681c285b3 0x28321aac2570715 0xa64363438b8272 0x12de29d84b68b07) (w 0x3d201ec0e10079 0x14cc16a40e1845a 0xa6614c885881eb 0x2e5216ac13915dd)) (q (w 0x31c13c816b107a 0x9f42e840c7825e 0xc2c20642798bfe 0x21b44ed8634881b) (w 0x15740c588c28c03 0x1fc4358858d04aa 0xfdc2ad418b8d4e 0x196418485f316ae)))) (q (q (q (w 0x9645d943f78bb6 0x235232cc55b0aba 0x23bc46a467987d2 0x14ac42846858496) (w 0xf242af46938a6a 0x14040c1846a8d33 0x1afc49186bd13b2 0x2a940a641838a06)) (q (w 0x8ec11c821c8d8f 0x1c2e03e820c8477 0x15d607c85751185 0x270a133c34104cd) (w 0xcf42b3472d8642 0x62c2a2433d867e 0xd4194418b845e 0x6342688a948653))) (q (q (w 0x1ce62af855b0476 0x77410e8a410405 0xe861c283a08fb7 0x115c1e8840d0871) (w 0x207c42f43d188aa 0x83c41e8162881b 0x1fac1604163820e 0x10e620b8b288583)) (q (w 0x5440a681cb004d 0x230c12682ae804f 0xe2414b424d845e 0xa5e1d2839f070e) (w 0x1fee2818ae51161 0x141c1c38a8b0439 0x20be45c82aa903f 0xc8a420c07b012d)))))) (q (q (q (q (q (w 0xc8a428c44701c6 0xf3c223897f0166 0x1abc419886b07c2 0x105c25440b3882e) (w 0x1d74071817a879f 0x140407989a482f7 0x140c14f846690b3 0x20ec1dd88f916f6)) (q (w 0x1d741ee83ef0dee 0xc280855b06d2 0x1a943f586a70fe2 0x12233c6ad1246) (w 0xaf425b485f8a7e 0x2cfc17884590ece 0x137c0a2814908d6 0x18ac49184f90a02))) (q (q (w 0x1a9c35786ad0fca 0x11843ae83690a82 0x4e409a87631352 0x12de265885f0eda) (w 0x12dc26581410b09 0x4d43b185410d4e 0x50609c885f0eda 0x25da25bc08f080d)) (q (w 0x23743b1486d8bb6 0x222421e894e9113 0x1fc41ad84cb0822 0x3dc14f81e89113) (w 0x26b437b816d0bbe 0x1d8c4f5859d033e 0x248c280888908ce 0x1ab43f287f11006)))) (q (q (q (w 0x101c2a186a70d4a 0x5043ad8769076a 0x2226002853f0996 0x172418481290509) (w 0x1ac45da80f704e6 0x150c11c816d0e26 0x27ac40b89670862 0xfa41f8876308a2)) (q (w 0x1d6c3b483dd07e6 0x1426589890282 0x22243b080950ebe 0x504431835b1172) (w 0x150c00240f7800a 0xa7c16b82fa8253 0xdbc56e875d15a2 0xd6c04a875f14ee))) (q (q (w 0x1d8c3b584509157 0x104409486a71156 0x1624280835b01ee 0x132c0a088890ec2) (w 0x24d207bc0050ece 0x156c4f583dd0496 0x1a9c2ce87f10dee 0x5043ad87690a86)) (q (w 0x3dc0e586db0996 0x4ec2a140f7800a 0x1607b8141000a 0x212430b89891561) (w 0x2b0207bc31b0ba2 0x143b24129857e 0x1fac4a6821c8277 0x266436241418fda))))) (q (q (q (q (w 0xaf455645898ab6 0x185e260877f0822 0x12640ac801302c9 0x12844e84159895e) (w 0x2cb42a146c588be 0x109403f82bb075e 0x1d7c296808b0e26 0x4d404787610006)) (q (w 0x217c3b687630272 0x1dae1878b0a8db7 0x12da36dc6db0275 0xf7442844b790be) (w 0x1abc1c188330762 0x105c3b4854113ea 0x14b415d885f0eda 0x4ec03f80950ec2))) (q (q (w 0x12dc36d808b0e26 0x23c5ae84068277 0x4ee09d874110be 0x2ef42398333060d) (w 0x217c203852d0566 0x1db44f98b888567 0x156a183c85310be 0xc7e1f68443063e)) (q (w 0xcce2ed85a701d1 0xa8408d802317a5 0x1d6c3b483a5052e 0x4ec42f89a90eb2) (w 0x46c011879e8763 0x1d643ad85b10af2 0x46e09d885f1352 0x135413581e30bb1)))) (q (q (q (w 0x2e403680b10236 0xd2c22184150762 0x1d643ad876907d6 0x1ac42e4886b000a) (w 0x1abc41986a71056 0x26a42a486ad1246 0xda442f876d0276 0x3a415086d68163)) (q (w 0x1ca05cc5ab0c66 0xa1208dc32b0712 0x940e58b1d01fe 0x46c2ed85a701d2) (w 0x106c05c85990b62 0x1d6c3b4841d082a 0x18ac353882b000a 0x152435689230d5e))) (q (q (w 0x217c3b6813b1352 0x1abc41988790162 0x1db409d89a90a92 0xec2058c36910be) (w 0x2c443c841b087e 0x1ac42e480050ebe 0x1abc41986a71056 0x4ec3a089a90a92)) (q (w 0x1d8c1b4885f0eda 0x2c41f4844c8163 0x1abc419875f06d2 0x1d044d487630a92) (w 0x2c642f876d0276 0x159c1388bc91775 0x175c1f4855b09a6 0x2c43ae83111682)))))))) (q (q (q (q (q (q (q (w 0x1d7c3ac875b0ed2 0x1fc40028765080e 0x152435288030d4e 0x4ec3a089a90ec6) (w 0x192058c85f0eda 0x117c15940b989a6 0x143b28307093e 0x163a080950ec2)) (q (w 0xda427280b91515 0x15ac18f80050eba 0x1d8420b8b890166 0x200c4198923012a) (w 0x1a9435786ad0fe2 0x1d6c3b485450d4e 0x26a43b687630eb2 0x2c409d885f0e82))) (q (q (w 0xe45d28168800b 0x132c23340b1800a 0x2c428681bd0eca 0x1db418384a7082e) (w 0x2543b0876310be 0x217c3b68541000a 0x217c001876c800b 0x29c2058c0050ebe)) (q (w 0x1c4c139841d02f6 0xb8409d8759011a 0x1d8c002875f07d2 0x17ca002c0b10ec2) (w 0x2f4422140b1882a 0x1504357883306d2 0x217c3b680050eba 0x1d8c04a863b0ec6)))) (q (q (q (w 0x2a2c3c7855c81ff 0x20cc491831f0be6 0x9ac13887f10692 0x1a9435786ad0166) (w 0xda42a089ff0d4e 0x105c3ae875b0ed2 0x217c3b6813b0eb2 0x1d8c00280ff0ec2)) (q (w 0x145b18134800b 0xc3af807f0167 0x3fe42f876d0ec2 0x1fc44018b0d04f1) (w 0x94412c84270842 0x25fc4ff86a70d4a 0x1db43ad87690a82 0x1d6413983f310be))) (q (q (w 0x1dc37b811b8276 0x1c4c04a875f0166 0x732059c0ff011a 0x3fe27c84ff030e) (w 0x2b0c38981130909 0x1d6442f876d011a 0x5ee26f80b30276 0x1044218880305c5)) (q (w 0x1d642a1817b0d4a 0x1db405980050276 0x103c1fb417b90be 0x10442c889730632) (w 0x139c21d875b0ed2 0x1fc4002800309ca 0x272438987eb0d4e 0x4ec3ac86a51006))))) (q (q (q (q (w 0x217c3b6817b0ec2 0xd64028849a839b 0xebc0be83710a32 0x1fc5b182bb0756) (w 0x200c4e4871309be 0x1d642a181cd0d4a 0x1d7c29680b30276 0x1db40bd87610006)) (q (w 0x14622f800510be 0x140455f823b02d9 0x16741ee845106b6 0x1d944f584cb1172) (w 0x1fc449181cd00a2 0x1ac435386ad0bea 0x1d643ad87690a86 0x1db427380b30276))) (q (q (w 0x101a028c00510be 0x1c4c0bdc395011a 0x2cc5a0817d84e6 0x1db409d875900a2) (w 0x134c32c41cd90be 0x1d845a184cf0846 0x734159c75f012a 0x9c43f888030ace)) (q (w 0x2f2435386a504d6 0x1da402885431682 0x10ec09d87590eb6 0x217c3b680b3000a) (w 0x1d6c3b482b280a3 0x2f240e6c0050876 0x1fc45a0827104d6 0x1a9440185670d4e)))) (q (q (q (w 0x1d6442980b30a86 0x5ec42f876d0276 0x214c5a082730e26 0x2cc09d875900a2) (w 0x1d82028c85f0eda 0x1a9402882bd0282 0x2cc09d87590a86 0x1ca0a0c85f0eda)) (q (w 0x2cc09d875914ca 0x2cc2a186b10bea 0x228a039c85f0eda 0x14041cb8185025a) (w 0x1394273855d0ab6 0x5ec57585f282f7 0xc342a68aed05d6 0x1a94273800500e6))) (q (q (w 0x1a9c3f886b10bea 0x1ab449186af0c56 0x104409d87590a86 0x18cc2cc80b3102e) (w 0x68c3ad876909ca 0x14415e885f0eda 0x234389811b0842 0x25416b875f0eba)) (q (w 0x11fc02888170282 0x1ce059885f0eda 0x25fc19180b5073d 0x17cc4518387089e) (w 0x139c3ad876909a6 0x150c353882b09ca 0x2d6059885f0eda 0x21240c28aed0a01)))))) (q (q (q (q (q (w 0x10c405a855d1312 0x1d6c3b48395080e 0x1a9c3f884e509ce 0x2cc2a186ad1246) (w 0x1db40d18713000a 0x2d602882bd10be 0xfdc04a80ef0ec1 0x1da40d180b50ebe)) (q (w 0xaf4002843b0eb6 0x1fc427284e700a2 0x150c35287eb0d4e 0x16059885f0eda) (w 0x1d7416b83bf0ec1 0x1fac02882bd000a 0x217c3b685430d4a 0x9cc2b2826b0166))) (q (q (w 0x1609d875900e6 0x222a039c1cd0acd 0x5f4039409584e6 0x1a9c3f886a51006) (w 0x2f245a0826b04e2 0x2cc09d87590a86 0x16002885f0eda 0x15a44c180950ec1)) (q (w 0x214c02882bd1006 0x142a486a50ece 0x1d6442f876d0166 0xcfc54540058276) (w 0x96c2b5856704a6 0x1ac4352858d1006 0xe941c385450636 0x21a403888e1045e)))) (q (q (q (w 0x1461f588330886 0x1ce06580a310e9 0x1b1a04ac1350a85 0x2ce08a85f50b92) (w 0x1205ac07116e5 0x2b245b540ef8b6e 0x4ee10780048237 0x9ec2db810d0419)) (q (w 0x9ac2ea41418502 0x121c53d417b83c6 0x10b421987e282fb 0x83e1fe8962839b) (w 0x15ac2b4834504f1 0x9e6140861084a7 0xa062b58b351515 0x22cc0ea827b09d5))) (q (q (w 0x63405f804083ab 0x2fe26586568083 0x2b2159c1e51121 0x95c46040ad83d6) (w 0x135c26342e387d2 0x15d45cc81bd030e 0x7741eb811d09ee 0x56404b4187845a)) (q (w 0x244c2f18b5082b3 0x2ae28780aa860f 0xfa41c2841713c1 0x205c18f8a8a8623) (w 0x20cc35387f10316 0xc6611785450d5e 0x114a18dc24f11a9 0x23241d543238802))))) (q (q (q (q (w 0x220a195c3dd0ab2 0x2d419fc25707e6 0x14c45a78970816b 0x1844145805a86b3) (w 0x97c016804300e6 0x16e0f0870e805b 0x1572039cb430ad5 0xa2e12b81e190c6)) (q (w 0xdc638080030dfd 0x1ed41cbc0030f51 0x200c20e83748763 0x156c35788330d4a) (w 0xfa42a086a70fe2 0x9b413a884886eb 0x42e085870a87af 0x101e1f483ef0dfd))) (q (q (w 0x9da216c0030f49 0x1eca13bc1730c16 0xda4260882d070a 0x19141d0443187d2) (w 0x1e5c3d887bd0e9a 0x228414182008867 0x2e2436886cb0b1a 0x1a3415384928403)) (q (w 0x1294299850f06a2 0x12944224283825e 0x23d458c42838506 0x2e243ba82d90c2e) (w 0x137c45c86b71006 0x1ddc22e877307d2 0x15bc28785110a52 0x14cc23f88f71706)))) (q (q (q (w 0xa0c33d8779094a 0x10441c183c48507 0x267418b42a7857a 0x4cc034832a86a3) (w 0x2122195c7e50b0a 0x2ac46243c592ce 0x2a4c3648b888157 0x1dc4251821b09be)) (q (w 0x1de41c283e9059e 0x18ac17244538cf6 0x195c1ee867d08ae 0x843b88905059e) (w 0x1404b856f0df6 0x19ec3bc84cb070a 0xb9603484530eee 0x24143138a390db9))) (q (q (w 0xb9429588c50ee2 0x1d0c33d87790996 0x14cc36f42e58506 0x1dc2233c4530eee) (w 0x1431883a10df6 0x4d417284670a56 0x1d0c26584530eee 0xb9633d87790506)) (q (w 0xf740de8a6708ad 0x141c12583a3052a 0x15bc2c68baf0412 0x18c432b86910cfe) (w 0x82626580f90266 0x824229c9970009 0x8263bc81350e86 0x2134288824706a1))))))) (q (q (q (q (q (q (w 0x265c4d5856f132a 0x2ac482808d0412 0x19ec14182e50eea 0x1dfc15381e68413) (w 0x8243bb82a78982 0xb943ba80ab0ee2 0x19ec3bc82830a66 0xe3c29489a08413)) (q (w 0x912172c2090ee6 0x1be41f785850cc2 0xd46265877300f6 0x189c04b80290db9) (w 0x1fd41ee83ab053e 0x132c1a88369082e 0x19ec3bc82e50eea 0x1ddc1b482830e86))) (q (q (w 0x8243b986f30ee2 0xd4641f8b8885cb 0x8243b9899105c9 0x1b042ae42098a66) (w 0x30c15842e590d2 0x18c417287110496 0xe1459e83a10d92 0x1b24061856a85cb)) (q (w 0x19c409984250496 0x22c17287470e32 0x30e26581350ade 0xb9643d826503b1) (w 0x1bd436982a50c4d 0x144c42344678dfa 0x9942a882e502d6 0xa423385330ade)))) (q (q (q (w 0x1a4038808b012e 0x132c52d80050186 0x8240c8828302b6 0x9450240c38df6) (w 0xa542e486e5037a 0x7a4125867f10b6 0x1e545ce899b054a 0x1409a808f0e96)) (q (w 0x30c2b786fb14b6 0x82433d819102b6 0x279415840c38506 0x1c14308828f04d2) (w 0x1ecc1c2897d084a 0x144c0ad808f1486 0x15443c180050e42 0x14cc2b78a5b0116))) (q (q (w 0x30e104867b0186 0x2eca0c8c52914b1 0x17842f54265956a 0xf7445e42b181f2) (w 0x23c10442b18562 0x128c16b80f485cb 0x11ce462850f08cf 0x7ac30781310b6d)) (q (w 0x24cc52f873e890b 0x132c04b8029061e 0x1f2a243c15b00fe 0x121c25bca930c96) (w 0x287a243c7990f2a 0x140c20644c780f6 0x294c280440d8e6a 0xcac3808691098e))))) (q (q (q (q (w 0x132c338825709af 0x70442e44eb82b6 0x140427c83ed07c2 0x198434884431512) (w 0x95426583690656 0x194a283c671049e 0xfb41f085ff09ca 0xda44b387f50ba2)) (q (w 0x56c05485068a1b 0xda45e184eb0832 0x93c4e5850c8a0f 0x1c94265867104aa) (w 0x13ac283808b0152 0x13ae24383691786 0x7040a481291091 0x2aa41f680b90a02))) (q (q (w 0x229c4918aa3151e 0x19943f287f10b0a 0x3e41b486610cc6 0xa7c5de41298996) (w 0x141e1b4862905e6 0x141c35f8aa90a19 0x2a2405c85010292 0x4a422183dd0996)) (q (w 0x2484286412986d2 0x1f943f88aa31552 0x132c07c81290d22 0x1cbc0ad80a9082e) (w 0x19ec172848709d6 0x72c39f41298412 0x25c26586e5061e 0x2f0c0ad807f143e)))) (q (q (q (w 0x132c52a414986d2 0x121c094814889d7 0x4a633d820905ca 0xeba0a4c0e706f1) (w 0x14a403d87eb142a 0x22a40ad865f053e 0xc4620b83110896 0x1c1418880e51415)) (q (w 0x105c1b480250292 0x2ba426286608623 0x193416381f505be 0xe142c3843107d2) (w 0xde63d9841706d2 0x56c218c07f143d 0x11fc18886e906f2 0x121c09487b30152))) (q (q (w 0x4a617282090cf6 0xaf4462850f01e9 0x128c3d987a70b0e 0x1cb415443118de6) (w 0x1bcc25b815a8553 0x82417281290622 0xb438043798cf6 0x1b9448e8a6b00d2)) (q (w 0x15a40e589cb04d2 0x117426f8ab90ace 0x2764235850308b2 0x1a4436486bd106a) (w 0x132c1f48a931172 0x1bcc25183790f46 0xb94094831101f2 0x2e4c37a402d8cf6)))))) (q (q (q (q (q (w 0x255c3fa83dd07de 0x1bcc3a383690996 0x19ec016874f05ca 0x1aac07a41298506) (w 0x144c52383118946 0x128c462821b0a1e 0x1d241c281e70e8e 0xb43a7874b0252)) (q (w 0x824141867b0a66 0x1214002402d85ca 0x2ea2016c209005a 0x2ba41f8830906be) (w 0xe14177839d1456 0x21a404787b10866 0xa940f4867d0c56 0x3e43e0878905c2))) (q (q (w 0x1c0a094c7bd0e9a 0x192c1e043799136 0x10941bc825714fa 0x1ec415e871f070a) (w 0x143c23380f50116 0x4a43cb84a3118a 0x4a63de8485000a 0xdb451683dd061d)) (q (w 0x1ec37380970396 0x1e5c3a68703098e 0x1c7c21282988783 0x192c35e89d90116) (w 0xf0412b8a7d13d6 0x1f0417287b10996 0x1e5c3de8485000a 0x82409487a50de6)))) (q (q (q (w 0xb4061867b0506 0x30e20185b4805b 0x53c17980230ff5 0x1032094c2a50c52) (w 0x562104c2a501f2 0x53c0f441598072 0xa0e152814f8bca 0x840f4892f12a1)) (q (w 0x1a40378a4f012e 0xa0c5d78913037e 0xb9629583d48507 0xf0607c814f175d) (w 0x1ada206c3e10b5d 0x117c0cb44338872 0x2c9a0cbc4a50a4e 0x60c14044399242))) (q (q (w 0x10e435b88030d36 0x139c272845d08b2 0xf841f6835109be 0x85c04c83690fea) (w 0x132c20b802d03ba 0x60c0ac87928307 0x129433487a50f56 0x137c59887a7000a)) (q (w 0x221435b88031712 0x1bfc3d182e5000a 0x129433487a501b2 0x1e4c1b488108307) (w 0x1e9c23984df0996 0x101c0c1867b0436 0x129433487a501b2 0x60e2528533111a))))) (q (q (q (q (w 0xfa42198aa70255 0x5643ca42818306 0x132c0c488b882b3 0x65c3d981e7054a) (w 0x60c14083e902b2 0x62633487b082b3 0x275a0cbc7c10255 0x163434d820708ca)) (q (w 0x95c2af86c30d6e 0x60a103c3f300e2 0x6242528669032e 0x48a0acc4a502b2) (w 0x17d416041238996 0x2ec2140c6c30d6e 0x86c58c80cd091e 0x143c28882d90a66))) (q (q (w 0xb060ac84a507aa 0x253c18683991679 0x17b411142d98996 0x18243d642e584e6) (w 0x119c2658797054a 0x1416087270c1a 0xf54278867b0a1e 0x566252818302b2)) (q (w 0x9cc172813d0439 0x11a4282808d0e3e 0x22e435e89d908de 0x132c016894f0bda) (w 0x1e5c152867b0f7a 0x85c05587bd0e9a 0x281209ec67b005a 0x1cf4010824b0e62)))) (q (q (q (w 0x1a42e4858d012e 0x3e40f483c10cfe 0xb060ee86968307 0x15bc1eac2a50305) (w 0xb44cb800503ba 0x1344127825288b3 0x156c183855f0842 0x85c04c82730fba)) (q (w 0x1a5c36886c303ba 0x1f2422ec72104e6 0xb04361446583ba 0x1c6445c827308cf) (w 0x23433d846508b2 0x11960168997000a 0x1bd4234c0c31691 0x132c27e85610822))) (q (q (w 0x267423287110e9e 0x4d4002851103ba 0x4f44cb8995011a 0x56401682170156) (w 0x139421c413d8cf6 0x1fc44918ac709f2 0x132c36486cd09de 0x1c443a9874f0fba)) (q (w 0x1f72232c2170132 0x116438c89791006 0x265c002808d005a 0x11ae34e87dc88b3) (w 0x1164390846f84e6 0x10441ad81dd08ca 0x4d45a48457000a 0x2ac2b78997011a))))))))) (q (q (q (q (q (q (q (q (w 0x116633d802d042e 0x25c31380290dcd 0x7740bb83c100d2 0x1e5c0bc82a50996) (w 0xf8c22c87bd0e9a 0x4f41ee83f307e2 0xb410b80ab0cf6 0x264141413d82b2)) (q (w 0x3e415281dd042e 0x5e222cc1770507 0x116416783dd07e6 0x5e63de874d0f82) (w 0x140ee820706f1 0x5e43cb84a3127a 0xe1401681590a66 0x1ef4265813d0f62))) (q (q (w 0x6fc23141798cf6 0x16340598a7b1226 0x195c1e0867f0bea 0x77426582170132) (w 0xa0445c420781f2 0x81c23f806f0736 0x7741ea87950f3a 0x14cc2a8852b000a)) (q (w 0x1bec01681350ade 0x2d2420883ba840f 0x192c1c2839f07ba 0x1e5410386310266) (w 0x1bec265813507aa 0x1544295800503ba 0x4ce016856f0a66 0x191c2f6858d0fb5)))) (q (q (q (w 0x1892103c3a1061a 0x97c36c8a3b05b2 0x1bec3a382a50ade 0xa0451187108503) (w 0x81c03480970042 0x1d2c1c285e70dea 0x1bec09a81330e8e 0x1544295800503ba)) (q (w 0x4f4016856f0a66 0x12099c15902f2 0x107c4854207970e 0x23443f588030c02) (w 0x189431185f50b1a 0x126c15e82f10c5a 0x941b681b31222 0x1c843eb83030396))) (q (q (w 0x92c30881b51446 0x85c04c853308fe 0xb40ee85e70e0a 0x2b2c14b4281870a) (w 0x2db42e2854d15d2 0xa5e10b80991056 0x1a2c3e4891116f2 0x9a40de838503ba)) (q (w 0x14140828f052a 0x15443cc850f0a56 0x1ecc306874f0946 0xb4299847f12a6) (w 0x5e409a856f027a 0x1e92099c13302b2 0x155a09ec669111a 0x92c147829504d2))))) (q (q (q (q (w 0x9a417641798ce2 0x954127828f1686 0x5e433884e70496 0xa8c3d582170132) (w 0x77409a87490306 0xb42a8852b000a 0x15bc29988af0f26 0x29420180d08503)) (q (w 0x5d40d888e903b2 0xa3c14a86ff078e 0x95412b824f1092 0x19c427384e50496) (w 0x1e8c046899d02f2 0x7740c182a30502 0x1e4c288852b000a 0x15443d587490f4e))) (q (q (w 0x85c04c8533115e 0x15bc251849d005a 0x2812068c159026a 0x25c010821d09b2) (w 0x1c0c2f685c300f6 0x19c412582570656 0x132c3a681dd02ee 0x60e531800482f3)) (q (w 0x3443d287bd02f2 0x14cc099813d093a 0x882068c159005a 0x85c04c821d0566) (w 0x4f61ac80048267 0x85c04c825516fd 0x1e6428a87a682f3 0x7662e386708363)))) (q (q (q (w 0x13ac0e58a390da9 0x1414682630de2 0x1c4438c836903b2 0xb410b80ab011a) (w 0x12110c0d102b2 0xf7450b88b908ce 0x1c6c4da889f050e 0x9a40468719054e)) (q (w 0x56410b80ab0a66 0x1c6a140c0d1005a 0xa9c1b48a2d116e 0x23429987190996) (w 0x2ac1408221037a 0x3440168159042e 0x1ee416080048443 0xfbc1f4889f0dfe))) (q (q (w 0x1fbc368827307ba 0x13f401680d10442 0x3440168221083a 0xa0604687208443) (w 0xa8e1ca81b18362 0x140ee808d08b9 0x1e9c44f823707ba 0x8843a787c90546)) (q (w 0x56410b80ab01a2 0x101a110c02d0cf6 0x1c6a151c3dd0f72 0x1fbc0468719054e) (w 0xace45c86b71006 0x107413980e314e1 0xa8c15981b08583 0x8840bb8005046e)))))) (q (q (q (q (q (w 0x85c05580d10a66 0x2ae33d8159005a 0xd741ee83831085 0x4a435f41b1861e) (w 0x79c493855b068a 0xda41f484cb0982 0x132c20b850c8253 0x1d243388255049e)) (q (w 0x34410b80990f56 0x79e016815902ee 0x19ec3cc84b701a1 0x1ec59d8ad28443) (w 0xcac44e86910dfa 0x7740bb80f90ce2 0x20c42fe42378e8e 0x3440168237000a))) (q (q (w 0x19ec0ac89010f32 0x2ac3ca82210f26 0x1d240ec87a68443 0x7643d9423782ee) (w 0xaf411b85870e96 0x3d40bb81b30372 0x86c28780050622 0x128c44688c5127a)) (q (w 0x56401685330442 0x3d633d80ab01a2 0x1d2c3db81290f65 0x3440ac802d0c0a) (w 0x6ce07a867b0156 0x6cc15181e70009 0x132c1b484170fea 0x3a20dcc0f501a2)))) (q (q (q (w 0x14042258a8b0392 0x200c49188330ad6 0x1ff435b86bf0d82 0x139c20b81770872) (w 0x12f427285dd0b52 0x72610b809906a2 0x6e40e4883b15ed 0xf741f783e107da)) (q (w 0x56401684170fea 0x132c06883690366 0x227426b41b981ea 0x7740bb8b9d0ce2) (w 0x1d2c3d18a63000a 0x56401684cb0372 0xda40d9867b0156 0x25a016c0f501a2))) (q (q (w 0x14a403f84170362 0x2ac01687a70f66 0x3440d980f50cf6 0x2ae0378178805b) (w 0xfa44d7824b15e1 0xddc1b9831681a3 0x2244e6882281eb 0x132c4d940899032)) (q (w 0xd7c19d82ea82b3 0x280a0d8c6910c4a 0x29f418681e90496 0x5620d9c2a50fca) (w 0x6e61f48159854a 0x17ca0e4c4d115a9 0x256c2b441d989ca 0x26436086cf0ab6))))) (q (q (q (q (w 0x21a42eb81e7842e 0x1c6210dc63d1006 0x88638d87210372 0x8de4c6880513d5) (w 0x2acc554833b01ed 0x132c53f81211672 0x1f9427082170132 0x1b3449186cb14c2)) (q (w 0x263436487f11242 0x15bc121854e81ef 0x4860168b7d0f36 0x287427088251021) (w 0xace18a88e48547 0x2122186c4791645 0xd9c0a14311870e 0x132c45c88110d6e))) (q (q (w 0x3720a1c45b09c2 0x50c1f6843d06c2 0x132c22d898d114a 0xcec0d0843881bb) (w 0x2a3c53f84cd09f6 0x1b343f88a611246 0x1406e86c90d96 0x1eac3c287a30d26)) (q (w 0xb43d481210f4a 0x2e9430341438996 0xe4257808f0343 0xacc3d94315805a) (w 0x24343bd42b3862a 0x181c0798b3f0e46 0xb401c808d011e 0x132c2ad86bd13b2)))) (q (q (q (w 0x138406e4315895e 0xc543db87b501bb 0x1adc40180a9005a 0x4aa18ac4cb0ab6) (w 0x200c18a8417156e 0x132c1f4855b0d6e 0x2aca159c30d0566 0xd6c3f28301053e)) (q (w 0x132c4c68b390d92 0x6f408989bc862b 0xe4257833102ca 0x21c403081668663) (w 0x2cfc4848675037a 0x132c01c833101e6 0xb43df87bd09c2 0x105c18a4061895e))) (q (q (w 0x286c3d380390286 0xc3403082b30f52 0x1862578121005a 0x50e1c283e90739) (w 0x15542a885270965 0x260c34742b3805a 0x1b641b684e109fe 0xb14181825f037a)) (q (w 0x23b4388802d0ea2 0xb43a882c5088a 0x1d0c29b82b2861b 0xc362b782e1061a) (w 0x15bc5c3851b0fd1 0xc3618680050a56 0xc2403681250b01 0x134c26889871516))))))) (q (q (q (q (q (q (w 0x273c3a182a30436 0x1044211841f000a 0x1d1421b84e106aa 0xb141c28753088a) (w 0xc3437a83f30ea2 0xaf44fd406d805a 0x43e0ca810e824b 0x1b20cac2630009)) (q (w 0xd5c3a4406d8ade 0xaca036c56f00da 0xb84036874b0a6a 0x206c3a7406d8ade) (w 0x1d1c01687510126 0x2632036c56f00da 0x2c5c37a421b91b2 0x1b43a68a330547))) (q (q (w 0xc3413182a2861b 0x1d0a131c06d0e9a 0x234045874b0c0a 0xa436c80e50e22) (w 0x226c03b8747012e 0xd5437a806d0e9a 0x98e2228263000a 0x20844ab841d0469)) (q (w 0xb43a884e10547 0x98c036874d07d2 0x79c41983e684c7 0x2e6420d84151092) (w 0x79e1f484e11042 0x17e06f81d500bd 0xdbc10d884b12ad 0x1b43a6802d0ea2)))) (q (q (q (w 0x37e13187490a52 0x18740eac07f15a5 0xb43a889b50e96 0x98c3a4806d0e9a) (w 0xc5a06fc3dd01be 0x10141fe8045009e 0xc3650b8004808b 0x2344ab4315910a)) (q (w 0xb43a8836f0436 0x1d2a198c06d0e9a 0x1141ad81c3048a 0xff418b83310db2) (w 0x20cc18a86f5080a 0x1fe436486cf0fe2 0x9a4143827b0512 0x1b43a6802d0ea2))) (q (q (w 0x37c1ee82630e92 0x1d3c042823e808b 0x1d1c36487f11172 0x13843a5861d1712) (w 0x10141ee802d0ea2 0x70c21a805e810b 0xc5c36c804f010a 0x1d3420283fd0662)) (q (w 0xf74131874900da 0x10c436c4045808a 0x1d3402286f501ce 0x116131874900da) (w 0x1ec1b48af5012d 0x107437a86d90436 0x11438880e301ca 0x1d34016875107ba))))) (q (q (q (q (w 0x116131874900da 0x8fc3f28b370e9d 0x2e243a386c90352 0xeac3a5829f0c3a) (w 0xb43a884e1066a 0x1d24022876a809f 0xfbc151404584c6 0x1d44270874d0dea)) (q (w 0xf74151405f805a 0xb43a884e10e9a 0x13a042c06d008a 0x11402f808500f6) (w 0x1b43a682630e92 0x13e58f80dc808b 0x17e1c7807b0ccd 0x1d5a036c25711a9))) (q (q (w 0x1512042c0450006 0xca43a340dd888a 0x1b41b486d9000a 0x20cc22284430522) (w 0xfbc02287570d5e 0x37e001874a80db 0x35c19e844f1091 0x110c18f818d04ea)) (q (w 0x156c2b588d5088e 0x20cc35387f107d2 0x1a944018a830d5e 0x110a06bc41d0a8a) (w 0x2caa0d4c33d0836 0x1b406e41c3883a 0x2d02036c0450eae 0x9c41fb423f89c2)))) (q (q (q (w 0x2d042eb8bc90846 0x1a9c3f884cf0ace 0x9162a286a51006 0x1d22131c2750469) (w 0x1143ab428781be 0x1e603c80048513 0x13fa044c5290111 0x2e2148c4e71536)) (q (w 0xa8e42483f706d2 0xc56396836505e5 0xb9c174837d0779 0x200c3f5816f0522) (w 0x1abc31586a50692 0x8c2a086ad1246 0x11443e0416f8152 0x2adc544835b0822))) (q (q (w 0x248c3528803150a 0x171402d42e78d5a 0x1940b685d30cae 0x2f241b283f509c2) (w 0x135415185790e5a 0x15742ad83dd05ce 0x1fc43f2816f0be6 0x248c35283490d4e)) (q (w 0x2a401185410d5a 0x150435287eb0aee 0x5b6047877680cb 0x1c0420080110bbd) (w 0x92c50b800504ae 0x150c35387f10abe 0x95c186401180fe 0x6960d281ac82df)))))) (q (q (q (q (q (w 0x120d6c2130009 0x97400242118422 0x97613080048427 0x12040c0810009) (w 0x1f4002420d841a 0x986295800480fb 0x12151c5310009 0x7ac00242e78a5e)) (q (w 0x82e105800483d7 0x120f6c1ed0009 0x4340024107820e 0xca643e8004821b) (w 0x12198c6490009 0x231c00243359402 0xd4651f80048677 0x121abc9310009))) (q (q (w 0x20240024359938e 0xd964e2800486c3 0x120ddc1bb0009 0x2d6c00242f785ee) (w 0xdf65b8800486f3 0x121cec8b50009 0x21fc002432d865a 0xf063c680048743)) (q (w 0x121e3c9750009 0x1a2400243d59472 0xfd65b4800487cf 0x121fbc7b90009) (w 0x5c400243fd8b36 0xa7614e800482e3 0x12202c1f11361 0x13c40024227844e)))) (q (q (q (w 0xf4e0f883d2886b 0xeda063c0c70009 0x44400241f183e2 0xede44080048223) (w 0x1221eca5b0009 0x58c002444789c6 0x113e385800482c7 0x120fec1fd0009)) (q (w 0x50400240ad815a 0x42e08580048283 0x1222cca350009 0x6cc00240d181a2) (w 0x117651980048367 0x1ea2002c0890009 0x2352044c7af005a 0x1eea231c37107e6))) (q (q (w 0x7745b3446591e2 0x11ce1ee83f688cf 0xa1223cc0af0e72 0x28a414e42858396) (w 0x1ed425380c6890b 0x19e03387b2818f 0x13841664485890a 0x1e5430d80c708b6)) (q (w 0x2ed40d988710c66 0x132c2a086a70d4a 0xdc40ca829d0f66 0x12141f983e307e2) (w 0x4d43d187870f6e 0x26243768438818f 0x1a9c3f884cb176a 0x1ab449186a51006))))) (q (q (q (q (w 0x121e353861f059b 0x1e8c3c387b70a82 0x109c21083d6891f 0x1fe4045871d07af) (w 0x4243ff87b5131a 0x1edc4908b0d005e 0x1a9c3f881350f0e 0x1ecc2a086a51006)) (q (w 0x31e3d180c7091e 0x6544bf83f306e1 0x6cc3d983790496 0x196c3ca85410d4e) (w 0x31c3ba822f00fa 0x118a063c7a3026a 0x1ecc1bc824b032a 0x1f432d87950366))) (q (q (w 0x31c3d185450d4e 0x126e1e6825286f3 0xde40ee80d903e1 0x10a21bcc775018e) (w 0xd162b4856b068a 0x248c35288030121 0x11cc1b840918d5a 0x2db2239c7a307e6)) (q (w 0x15642e2825b0732 0xb342728bb5148a 0x62c45185d304ce 0x1edc138826b08e6) (w 0x163435387750f0e 0x151435288030d62 0xfc41bc874b018e 0x23fc23c44738f46)))) (q (q (q (w 0x1fc435885f50eea 0x109c1f983710d4e 0x200c23983450ad6 0x10ec06385450d4a) (w 0x1e8c1f1878707e2 0xe7419643458f6e 0xe7603e8110865b 0x157c45c87b30496)) (q (w 0x151435387f1068a 0x2ac10f4473818e 0x8c433447983ba 0xe7c42b82ab0712) (w 0x1ac42fa8479074a 0x1a9c3f8855f1056 0x99c17844798a8a 0xe7c155881f067a))) (q (q (w 0x542155c1ff074a 0x11e415588570156 0x9ac2be861308e6 0x1dd43c387b704e2) (w 0x20ac35885c90bea 0x1abc31586a51006 0xde43a5855f031a 0xd142ad84d11172)) (q (w 0x1e8c2a286a70fe2 0x2ac24d4151818e 0x15ac0c688cf049e 0x1a40ed82108157) (w 0x17141c383cd0d36 0x1e1c3db85d304a6 0x200c2b5818d0496 0x2ac11d87b305ce)))))))) (q (q (q (q (q (w 0x13440a8827d0ff2 0xd142af855b1172 0x17d43ba87870f6e 0x1a9c3f8882b0d62) (w 0x1e8c2a286a51006 0x2ae1bc874b018e 0x143c0898a2f08ed 0x3cc26484ff05e2)) (q (w 0xdb416a8153053e 0x9451d82850d52 0x1724170853f0396 0x248c357862b0d62) (w 0x54609c85490d5a 0x8ee0a989dd05e1 0x7da00cc0770031 0x8c4588019053e))) (q (q (w 0x1ed422f823b0042 0x1edc26f84e109e6 0x7da00cc0f30f0e 0x7de01182e91162) (w 0x7bc01488b314f1 0x7dc0a981130456 0x2d0427f826906b6 0x17243c387b70032)) (q (w 0x248c357862b0d62 0x20ac3f88b0d0d5a 0x662a480910d4e 0xa4427f84e110c1) (w 0x5340aa801b03ee 0x67c21c401b837e 0x24400d80191312 0x1ac42c685c9042e)))) (q (q (q (w 0x1ab449186a51006 0x1ecc0a886e51242 0x20ac3f88b0d059a 0x1edc3c385490d4e) (w 0x26245da84388033 0x10a20a6c6a70fe2 0x1c720cfc8a304da 0x67c21381f78116)) (q (w 0x92c342822b8d32 0x159c5a08269051a 0x6f454d814d09ea 0x1a9440187870f6e) (w 0x1a9c3f88921161a 0x25b44dd423b8a92 0x14ec07987b5096a 0x6400d850b0a2e))) (q (q (w 0xdc43d9823b0122 0x10ec1aa82cd1242 0x85c3c387b70a7e 0x16342e482e10156) (w 0x248c35288030d62 0x20ac3f88b0d0d5a 0x1e8c06385490d4e 0x1f410840198272)) (q (w 0x1e8c0b884630496 0xb9c05581eb018e 0x1e8c00c81b30f66 0x6606385490d4e) (w 0xa741f9819506e1 0x1e8c0d987b3090a 0x1d2c06385490d4e 0x235200dc0ab0032))))) (q (q (q (w 0x9a4146824b0456 0x53427a85671682 0x1e1c3db81bd1536 0x1fc449086a51006) (w 0x75c01540918d4e 0x13fc1ad836d0dca 0x1b143da809109c2 0xd541b8848f0f66)) (q (w 0x2c3400c874b0036 0x1a9c35687f11246 0x1e8c21d82e10a92 0xdc200cc0ab018e) (w 0x31c3d183551136 0x1e5200dc0190f2a 0x6600c801b05ee 0x10441ee8b111319))) (q (q (w 0x6e1bb845508ae 0x2eea015c26b10cd 0x246270898d0bae 0xc3c1ee81350021) (w 0x6403f8b63012e 0x2a6c5cb40118f62 0x2ed427d8aa10472 0x248c35387f103c2)) (q (w 0x200c2b38b410d5a 0x31e2a18bc90d4a 0x1ed429382430f65 0x1eec016856f109e) (w 0x10ec008c7b10022 0x29b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165047054264762387),(1,8120885333),(2,136903963353140),(6,114361021636744),(8,117660025880662),(10,1040433780048076967),(12,1013427578130604118),(13,9445746388368880361532),(19,732882265987918190798755217414),(21,51509734935510604948797150121458548742),(22,2040039),(30,386578382959305066761281567924922548912145),(31,9076843046387410387110),(32,1207024627612819469),(34,16711483432),(35,8301958157414907936913),(38,67102393602627680110592145),(39,262474421895034897616354213954),(40,71282305708000763784584952374337380381),(44,15099961385),(45,1878054926522163219),(46,8301750991832115978376),(47,134154848739485),(48,1121512868938063944),(50,36573216155153862763028489),(51,1026938370905571414),(54,7859069633470289739805),(57,7748142938180207381555181166903340),(60,10537312308),(62,1220660),(64,14295408692),(65,761166616981053492),(66,92364815900712),(67,3456759802112509794809805772585385953121837074),(68,116556286443604),(72,7748142943016685468302988762529836),(73,136904297996389),(74,206723286892665),(76,1491011),(77,4103783616181501415114185394263097689241886737),(78,60479448416304),(79,30528771538038851413549064),(82,105015240130715),(84,67),(85,8301998720050002862166),(86,117110270623796),(88,32946807680733794647097390),(89,130868286256345334082248740),(90,544982287847432221),(92,202315508588585),(93,4464530930843183751197),(95,1603336997244936233),(97,123709890871453),(99,4464607521177464225848),(100,136904298799161),(102,16040706225),(104,15385039474368149225524),(107,36573917189982056488566815),(108,1384605),(109,8560302672830822645896),(110,206719461302312),(111,963862687354888232),(112,6287809437951800097018229366759442),(117,990909028627619988),(118,140748831056029),(119,12685000756),(120,17181311037),(122,123709689569481),(123,32040334703982101540560949),(125,229253879078941),(126,32040223829836485148082213),(127,911157118285149348113598971920),(128,140749770662045),(130,66527701991480),(131,125905424130100),(133,12617883700),(134,125905692565556),(135,1044961020786122925),(136,125906699059252),(139,113945723002602888676941831),(141,4464391319804625461286),(144,136904298537032),(145,454910297111961629),(146,936859232539041861),(147,47834058006536),(148,3911164660520808161321),(149,92915846799445),(150,1860040527677186103),(152,127005875388591),(153,93695662009131354378567721),(154,15100870713),(155,9445768886572989333532),(157,125906632122420),(158,968391030490693684),(159,125355667783708),(160,1031429328699818036),(161,1531277205459083332),(164,436900844458450961),(165,990909026547171389),(166,123709420920918),(167,169881325043748),(168,74357387060061144063746065),(172,55531511914569),(173,136903426236500),(175,11437445230550093045801),(177,1044961018974093364),(181,12819292332),(182,123159731503158),(183,117110605324317),(184,125906028044340),(185,1769972931565568044),(186,105015575683230),(187,92362802389045),(188,32038784970291785010307090),(189,1878034033922203674),(190,846844681832282504180317626375),(191,66526158168093),(192,12483674284),(193,1744948),(195,262474421895034883320622522409),(196,1121523864926158934),(197,66524144902189),(199,105015844151461),(200,136904298897591),(202,12684861492),(203,1008899231706701909),(204,1711498165293916308),(206,140750106206367),(207,9683518912409514834047637202286444466484229292076),(208,1044961569602347144),(209,66525621461062),(210,70621525095416336825116922681294708774),(212,1720568578212331599),(214,1098976176620339252),(215,210010882039847),(216,1873556823916224580),(218,17181302951),(219,1076486219453022409),(220,55531847458889),(221,140748159852596),(223,1387141124581662756),(225,544988884917198879),(226,940923892433778512262898786312),(228,14942353650344746803266),(230,8412728730136951906404),(232,140749770563729),(234,14294777872),(236,4095668126205356752942),(240,66527701729336),(243,144296839352527840610641114022338007236640),(244,195719848296484),(245,12282388532),(246,12550823988),(248,64685353471478738324987954),(249,13208364209364596613161),(251,117660025798686),(252,1860043277261791305),(254,14295310388),(256,272376128303958069023779233828),(258,31133566349611409837727764),(259,140754200477748),(260,30528513220555479965835284),(261,103915862663220),(262,103365100077108),(263,8080633274370178130068),(264,1098981675118002228),(265,12685107252),(266,23019184222),(268,16711950549),(269,463924094242095184),(272,8412670170694324854814),(274,1540287703517159497),(275,614087780099635286618829553716),(276,32040297805993102333558828),(282,118208774602782),(283,56631627595836),(287,66527366201400),(288,15975159623998677336090),(289,17180713061),(290,2454443940890571291467272075804727),(291,123708816736413),(292,274854728687051448666814791724),(294,51177732271744540592822693277680771078),(297,945818229869006560823505010732),(301,11363739317949035880468),(302,12684992564),(303,140748159950993),(304,16712114228),(305,968366283089633320),(306,484579704815121604674369020576489772711964),(307,25636233287),(315,32038858770779428822024222),(316,105016045330589),(317,12819202207),(318,25636093999),(319,14094357434427549212711),(320,125358754791454),(321,262473816841721173758714486825),(323,963886879765110824),(324,11275272232),(325,544994932298260509),(328,210031417622575),(331,567608602364122900465251564097202676998150),(332,107607015996085506029576265),(333,49183504813246471907401932282905296902),(337,16443416628),(339,9076766413716831510601),(340,1711545984922222661),(342,1459221260487196741),(343,11363739315200122454036),(344,126038375462697043203891241),(345,1153058410314924200),(352,436899745081057309),(359,454914145604223049),(360,812187196989031197201966637124),(361,981902929958609095),(362,61151141169391593562277881641292865553),(364,1878056575655551029),(367,1585320401323089993),(369,3579051200252001648669),(370,1873527684911644703),(371,16443547700),(374,423386197889843255),(375,12101455965657785245703),(379,1646644),(380,127557309112518),(385,140749300818077),(386,140754200338601),(387,3394453140282104193065),(388,15053020595190753755202),(390,14295728180),(391,14765695113),(392,2150145892881844370974055009206316),(393,1720563079983022159),(394,1711548183475724296),(395,14631420108),(396,2454434034650100140823362748735541),(397,544986136406589493),(398,122060220711091),(399,1711561378957606989),(401,1153045214564884637),(402,123160269267102),(403,222108194734179),(404,1044930232648269876),(405,1032506372048853245291913453609),(406,9445723861021942251572),(407,3984951634066867372105),(408,1121496923536261172),(409,2150158270771006118228082599100432),(410,12617588788),(413,117112082825268),(414,25636249679),(415,169880251179037),(417,92369647484968),(419,1022653928924204386568060395590),(420,227054990254153),(421,1585320401323024457),(424,118211795779636),(426,46733002711069),(427,134153036554292),(428,16376021044),(430,134154714497161),(432,125906027970612),(433,1585320400316342304),(434,1098976175546507316),(440,963886878959804444),(442,66526963736607),(446,136901815582772),(448,1008928926104912016),(453,544991084275998761),(457,1040455223679312073),(459,1035944470648766551),(462,15369470004),(464,1031424931324395572),(468,64683287120889959183458354),(469,120960574849172),(472,1035945576267456614),(473,1396149973103861813),(475,125908377026612),(476,4464548966683512340512),(480,1031424930988851252),(482,17946728111274282455893539918033813545),(483,14295572532),(485,2150173130585244568318257590927387),(487,210013231177775),(488,77379554454056318929191068),(489,74961222938221778007662642),(490,1187892),(491,32040039443471537736613919),(492,17180385329),(495,1585320401255964704),(499,4464566979983315640372),(506,15369429044),(507,14765236276),(510,1107989424464273460),(514,7379400237759766896661),(515,116558702321757),(516,123160135106716),(517,36573990994976599402160184),(518,436900847009005628),(519,188022797328471),(521,12986944727639021772873),(532,2150173131189928875084353894891550),(534,1008922872884494423),(536,1745041),(537,209463475363925),(538,136904768675892),(539,463922444504809542),(540,7707583076475975388282831354896430),(542,136904298651700),(546,11274756136),(547,1384500),(551,12617809972),(553,136904298913844),(556,1286196),(558,12617752628),(562,9150548930946357198933),(563,93090424327065744735379485),(564,1121520017173233821),(565,3468267139824309649439),(566,227056064143447),(567,423369154989801503),(568,3800358080443094016008),(571,1062977070777794724),(574,3456759802112509794809805772585384853140291590),(576,9150598491985956544632),(579,13909322468668545187893),(580,31133049917339089525686313),(582,64078824472298022133989436),(584,299615040998977464972867985452),(586,3210116305583805448223),(588,1044945627757322376),(596,25636356143),(600,14647097636781151133702),(604,1531274456545533971),(608,454916894987296841),(609,1932097572630618185),(611,14295474321),(618,8032745358954830512807285652668457),(621,15906668716),(622,15906472108),(635,3984960646211910934569),(644,66526627930141),(658,846763051944411229),(678,218259904036963),(681,1396146124611772457),(694,1720435537305067551),(697,32039965665507936892502022),(699,22951977047),(700,218257487446022),(701,56631157776457),(702,1751958533056086060),(703,222655533957126),(704,224854557212678),(705,1788117074863382601),(707,53332153114694),(708,3984960646214394224713),(709,4464548965584470474784),(710,3547445),(711,3514711),(714,3547409),(716,3252501),(718,1697915340413485085),(719,3350811),(720,3514653),(721,3547421),(722,1745097),(726,3318049),(729,136351723749406),(733,3252519),(734,8121073758),(735,8121016414),(738,224307217989731),(740,3547433),(741,614066016483078871639887855645),(742,9150598493085333971064),(743,1783483730447679532),(744,1819512527466643500),(745,1842030525603495980),(747,210014103363639),(751,123709353918621),(752,3416373),(755,3136315818489950912541),(756,117111142457365),(759,3137847),(761,4021795574920528740398),(762,3547447),(763,968366283089698856),(764,8154411193433619882016),(765,544988887400448032),(767,14942340130748496445506),(768,69294386168025042495487246363901050930),(769,108209781791927237838544937),(770,436896998315597879),(776,12685000861),(778,3252549),(781,3252551),(782,56631359103049),(784,107598198429891477224464425),(788,3481929),(789,3514697),(791,4464566959640202780692),(793,14610298737421724516418),(794,229254751731762),(795,4058770140507771895876),(796,9003042556542897651821),(799,208913316880444),(800,136905708314793),(801,419245489656327940694835022077740082954246),(806,436900846606352444),(808,968373986717589544),(810,8486321982370728190006),(814,66524144902175),(819,134154714497172),(820,16712007905),(822,51177427936563469323099978281175384070),(823,1117012568181407864),(824,454896551471783977),(825,8560329707622524969126),(827,232759024547746369773009969159),(828,544988886930522168),(832,3726683706233366847517),(835,117107921231941),(837,215426352508435134311181918215),(842,3022969),(845,227055728476210),(847,544983387359059999),(848,3726683702386619752477),(849,1396182409099534389),(857,1396182408629755935),(858,544968543952085012),(860,208912914022429),(861,14056914436754296463398),(866,8523427204029648134313),(875,12101501001654058950673),(886,210031417851951),(907,197),(917,15975344269384107860009),(921,15237433991081576816678),(923,382838957098115092),(925,4058747601066339524646),(926,93091014622876103306788905),(938,9187491958685784670262),(949,1802453),(951,544988887534264349),(965,136904567234743),(993,12101501001654193168401),(1000,1603338098971156521),(1004,12618036868861838114889),(1006,210013029589023),(1007,188022797295701),(1008,62644818754065449564296782821318008902),(1010,3416421),(1011,24025817155),(1013,3383639),(1014,3383607),(1015,210013230915615),(1016,3416445),(1017,3121505),(1018,486442092378947664),(1019,14056855885013754445856),(1020,25636429886),(1022,47832514355231),(1024,1531274456680013844),(1025,3383679),(1027,423385098378190877),(1029,1098995421161267348),(1030,1540278906820042759),(1031,3121521),(1032,60480388038736),(1033,1612349146651205702),(1034,207264250519583),(1037,140754200338633),(1038,187473041481813),(1039,51509734982558371919393497640738414636),(1043,3579091739247999860816),(1044,29319919527919614859403281),(1045,3416405),(1046,29319919527918515348176916),(1047,14020984712881163010117),(1049,3514721),(1051,240188780772708476631948460052),(1052,108211478923908318638039113),(1054,12483698857),(1056,14295474312),(1060,262470492037476332793191841836),(1061,140754200461527),(1063,140754200461495),(1066,1540287703248683081),(1067,544965795038658580),(1068,911197621838663017965268893733),(1070,274854728576330451827911147564),(1072,262474118076966323544475885574),(1074,29319845709414273399390228),(1076,3514709),(1077,3449209),(1078,262470492258846274375459053634),(1079,1044961022799683748),(1080,3383655),(1081,463926290647785513),(1083,3137895),(1085,140749770719389),(1090,208913719271453),(1091,1212425),(1094,136905708339413),(1095,25503178812),(1097,3121463),(1098,53329870970909),(1099,118211727753246),(1100,1286280),(1101,1646749),(1104,3449175),(1105,262471398990104467996261335084),(1106,210013633912911),(1107,3449161),(1111,140754200477909),(1116,25502195804),(1118,27985150012),(1119,23690182716),(1121,11363464596172743024676),(1124,13134969048988199067689),(1125,1396146674501730323),(1127,11437260579666835972134),(1129,23690199102),(1130,66526627987512),(1133,436899746758975519),(1135,89464237146016167670128678),(1136,12544222866021097578525),(1138,53332153114644),(1139,125356540272694),(1143,92367097372725),(1145,188022797295635),(1149,193520556302353),(1150,3578920582118912606239),(1155,12654718662534915981320),(1160,47834058006576),(1161,11363446580124630491177),(1163,210013633912919),(1164,140750106321055),(1165,3394583748519789887508),(1167,486442092378849309),(1168,25501802541),(1169,3481969),(1170,32644576221334235246886944),(1173,1855527031841275972),(1177,109960827248721),(1180,12751183921),(1181,14905446627756126617644),(1183,6715317457704702353462),(1184,1396146674501853222),(1185,954849988931477588),(1186,1098995421160382485),(1189,1071983720276877513),(1194,125908847075476),(1195,963862685744357416),(1196,28723347516),(1198,1040435979809603750),(1199,10957829906074121445417),(1200,11474127041817504694280),(1202,59380540882992),(1204,1013430876867526815),(1205,262470492369558262365773406226),(1208,1098996520874180756),(1209,210013029621815),(1212,15200572027032037662761),(1213,391859900852183060),(1214,47834460495901),(1215,8120926268),(1217,1860047126156468294),(1218,544988886124961809),(1220,208914457780309),(1221,136904768659639),(1222,25636429918),(1223,1531270608053313556),(1225,1585320401457291296),(1226,136905574064343),(1228,3121509),(1230,1040455223410835663),(1231,15237506057472647290921),(1233,6715317451105015078933),(1235,1477234008990973960),(1243,495452590369857609),(1244,8486204891529061244949),(1247,262474421378404452066816032809),(1248,1013430876330254481),(1253,117658348167263),(1254,14765695141),(1258,11363464597822077575188),(1260,3449189),(1263,15053020599039849799746),(1265,544979540276445192),(1267,1116992766971650089),(1268,15238051037014467002455),(1269,25502195772),(1270,846844682090599971607034609671),(1271,544992186069606473),(1272,103366625956796000781901830),(1276,6287809440369688638746682680713234),(1278,210562785665109),(1279,8120942654),(1282,89464237146016167670128648),(1283,107602810147447198309589033),(1284,93091014622876103441031209),(1287,3800421132487144644616),(1289,3800484189480675614749),(1292,66526762164255),(1293,126458065182804),(1295,1212561),(1296,614092012668439745799516389540),(1297,47834460512287),(1298,299606879163130949701845794822),(1299,66526292402207),(1302,59379802570800),(1307,56631627595817),(1309,1477220814515478536),(1310,1697917539571130438),(1317,1783483730447704105),(1318,89462835193463816898027528),(1320,1531274456948449300),(1326,12752224305),(1327,900799095143538729),(1328,3449191),(1330,1396149973103861779),(1332,2023637),(1334,136351723749462),(1336,436900847075967008),(1340,936845490053587080),(1341,11437233557518980292615),(1342,27985223740),(1344,711654512695975969),(1345,210013029621791),(1346,24696938576),(1347,14056914439506230026281),(1348,202317320953929),(1349,262470492037476332793527459884),(1352,136354475770032),(1358,7181353014),(1359,1040453574143418569),(1360,208914457813083),(1363,25502244956),(1364,208914457518133),(1365,1878056576125411405),(1366,134705074331846),(1370,1603336998922854436),(1371,25636462686),(1372,202317522313264),(1373,25635971103),(1378,114362699792580),(1381,14610298739071461736514),(1382,1932097572630560800),(1386,14942340134597927993410),(1387,14610298741271156064322),(1388,202316918161456),(1391,74357498236005667501949096),(1392,23958708286),(1396,15089819494550180372486),(1398,1711491568357990481),(1400,229254684647484),(1401,1585320401457348681),(1404,1153045213558153375),(1405,59380540866640),(1407,1646740),(1408,454894352247103517),(1410,544988887534608416),(1411,136904567349449),(1412,32644723754741232325337108),(1413,1745032),(1414,25502064717),(1415,1585320401322614801),(1418,1286289),(1421,3375225),(1424,544988886124978205),(1425,136905708314825),(1426,20871700574),(1431,940866469896341487660124225542),(1434,25636356175),(1435,195719982784580),(1436,59380540883024),(1438,126034501646455309838393397),(1440,66527835963448),(1441,262472003526792244406432153644),(1442,11363446580124630360084),(1444,136904298971356),(1449,12986944728737324982289),(1450,11437445227251558162473),(1452,1121524411662123108),(1455,123709958094929),(1456,1121514519011033236),(1457,1384596),(1461,206716306645045),(1462,1878054926186635317),(1463,11363464596172743024660),(1465,11363739315200122396692),(1466,1585320401322639391),(1467,1121531561441304745),(1472,1022438075987951764),(1476,210014103674967),(1479,1035920832222511120),(1480,1008928926910234782),(1484,463901551636160559),(1487,202317522141229),(1488,1657385142522028080),(1489,1711570175923159117),(1491,136354475786428),(1493,206716306628649),(1498,25300926543),(1499,123709353599124),(1500,123157584019486),(1503,14765695177),(1504,936859236700815509),(1506,9002970490146122342452),(1508,25300942925),(1509,229254013558861),(1510,1396182408629755942),(1511,123151745204254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec3d984ab0311 0x6444789548313 0x150c35387f100d2 0x443ba86b5045e) (w 0x29f43d941b38876 0x1dd411785430d4e 0x6ce0d9843b0022 0x60a115c1fd012d)) (q (w 0x23520d9c0190366 0x95c117823b87de 0x228c5558848850b 0xa7626587f11312) (w 0x2b12155c961043d 0x1fdc44242cd85ae 0x1fc4aa42e987de 0xdde5708b36868b))) (q (q (w 0x2d021bcc8930abd 0xe9c5e0439f84e6 0xb4c2178aad1016 0xfe41c7831701ea) (w 0xefa1d3cbbf07fe 0x200c3f5873304fe 0x2e24122427f8aca 0x9162a286a51006)) (q (w 0x1eac07b808b0ee5 0xe409240f785c2 0x27643a48813166e 0x1af4543835b10e2) (w 0x286c45c88110d6e 0x21b2092c4cb08fe 0xc8443888130682 0xd6c27c86370d1e)))) (q (q (q (w 0x4941ee83c908a2 0x116c07b84110996 0xb843c287ab0f4e 0x6b207bc47f1436) (w 0x2a2a092c50b0a36 0x1a0c0e3873b1796 0x13840f989bf023a 0x1ae2190c41f0846)) (q (w 0xdc438643cd84ae 0xffe3ea812a87f3 0x15e420685930081 0xb1c4b5892500ae) (w 0x843e180e50396 0x50c50f80970dde 0x165441588a700de 0x1984331806907ea))) (q (q (w 0x1f34221882d0cd6 0x1f541c284c106d2 0xffc3ab83e90f22 0x8c48340418832) (w 0x15342bf8a4b101a 0x7fc0fa8635064e 0x15e3f8855f049e 0xe1402b864b0fbd)) (q (w 0x1bc212857b08c2 0xc4c54184d480af 0x192c34886c90b06 0x13942b94327884a) (w 0x18a436782ef0ace 0xe6c1dd864f0b1e 0xe14037805707e2 0x12a442e4057884a))))) (q (q (q (q (w 0x27f421285671506 0xf8c19387f11242 0xe1402b880107e2 0x1d5c09a881d084a) (w 0x10942bd87d30d8a 0x1e443ea83b505c2 0x15e1fa80410f8a 0xf741f983f70e19)) (q (w 0xb3e3e68385059e 0x2b2c10482ef0961 0x6c43ab81350c4a 0x132c0958b3d065e) (w 0x15c3e682a5059e 0x1f143c887d5070a 0x10600187810082 0x15e29e83fd06ad))) (q (q (w 0x29b2095c0e316e9 0x2822020c7810082 0x16342e48a051272 0x172429f82d48363) (w 0x248c357862b0d62 0x6c43d9852d0d5a 0xcea0d8c6b104d2 0x148c1db42098576)) (q (w 0x95c0d942098412 0xdac0728acc859f 0xa42a386e50d5e 0x1c745b1809711de) (w 0x1e541a283dd0116 0x1a8c0d886e485df 0x25c3a580210052 0x2dac35885f516c6)))) (q (q (q (w 0x1e541778775045e 0x142438041b195fe 0x8240d887b10bbe 0x6c615d834507ba) (w 0x25c264800908f5 0x13843d883691022 0x22bc3da87950ade 0x6c43dd802d1646)) (q (w 0xf741d785190a3e 0x6c629683450576 0xd2c22182910161 0x200c41989230ab6) (w 0x1abc356824f0fe2 0x15044bf86a70d4a 0x49410340b186d2 0x7740e582aa824b))) (q (q (w 0x15bc3ba8125023a 0x1d2c09a86e50022 0x1c004802f0052 0xb43da87b10042) (w 0x17b42f08b44800f 0xc143a5811d043e 0x4960ee802d0f6a 0x1d2c09082a50d41)) (q (w 0x4943d9845b040a 0x1dd42b7802d0f6a 0x622092c43b0022 0x3240bb87951426) (w 0x1f438087a3024a 0x25c034807700fe 0xb43da80110eea 0x1eec21d80070876)))))) (q (q (q (q (q (w 0xfa42658588800f 0xda41f78afa8193 0x2ddc03d87950e02 0x1ed426580070f62) (w 0x13a092c7bb005a 0x1e8c064c3e90192 0x1ed43c387b7024a 0x1eec00387b1005a)) (q (w 0x4963dd86410f66 0x18da0c4c6410f75 0x1e541b48afb0d0e 0x138406487a316ee) (w 0x6243d9845b0996 0x1ed43c387b7024a 0x1eec00387b1005a 0x90c18287b2824b))) (q (q (w 0x6263dd802d0f6a 0x14dc016802f0341 0x4943dd81890a96 0xfa400287a2824b) (w 0x1eec00387b107ba 0x32408887b2800b 0xb43da87870f6e 0x1eec03e80070f62)) (q (w 0x62418687a28313 0x9841b280968313 0x2420d0c2070a36 0x2bec27d8367038e) (w 0x22c3ba85d70be6 0x263445289cb082a 0x1adc35f88031246 0x1ec43c387b70abe)))) (q (q (q (w 0x1d2c2708005000e 0x1eec01687b5024a 0x62412580ef0336 0x1ecc03f81b0800b) (w 0x1d2c01687b50fa2 0x27643dd87a3024a 0x1c3d888850d7a 0x47439d4091800a)) (q (w 0x77405783a88313 0x244092800502ee 0x7c40a2891a8337 0x1e2c3ca8ba10e6e) (w 0x32435f87b31246 0x1edc2708257110a 0x1d2c01687b50f0e 0x1c41ca80af024a))) (q (q (w 0x2441f5819b0eea 0x1eec00387b1000a 0x138408e86ba8123 0x1e8c03d81b0815f) (w 0x79a0a2c0910e02 0x23f4048805301d2 0xc1c2e885ad023a 0x61c3d9814507d2)) (q (w 0x77400387b10f0e 0x1d2c270818904d6 0x5dc01687b51732 0x14e3db87bb024a) (w 0xdbc04e81c91459 0x174402986e50396 0x9ac0a283e9060e 0x61c0c487b31732))))) (q (q (q (q (w 0x1edc0ee817709c2 0x1d2c00387b10f0e 0x1eec01687b5024a 0x86c04589ca80a7) (w 0x1ecc3c5879506d2 0x1ed43c387b70192 0x1ec41f487bb005a 0x272c51b4091800e)) (q (w 0x2440a287b30116 0x4943a580070f62 0x1e3dd802d0f6a 0x1c3ba80530009) (w 0x69c0d5811a800b 0x2dcc3804007845e 0x14e002806900f6 0x24603c81950221))) (q (q (w 0x1ec438083eb161d 0x1e8c04886af1066 0x1b9400282090032 0x246002854107aa) (w 0x22f208dc2570df1 0xe4418b412587de 0x47c08c8642828b 0x1a0c361848b0b1a)) (q (w 0x95c27088bd0abe 0x47e04787428233 0xd120b7c24b02dd 0x1d3c0b7897f07ba) (w 0x1d143a986f50b3a 0x28ea0b7c4450a86 0x1ec2ef829f110e 0x1abc31585a50e8e)))) (q (q (q (w 0x10c436c84450a86 0x742c0416f82de 0x1d3420b806c803b 0x6545d3406d82de) (w 0x15ac134806d0dea 0x1a94401853f082e 0x1b60b7874d01ba 0x1d4c1a483190685)) (q (w 0x1a941da89570e8a 0xb7c1f0874d01ba 0x1abc41985a50e8e 0x5bc3a6806d01ba) (w 0x66e2b881d0830f 0x1fbc5a987430db2 0x1c4420c85a50e8e 0x200c29f86f5030e))) (q (q (w 0x37435788330d4a 0x1b4442816f0e9a 0x1d3406e86a70fe2 0x1074541406d82de) (w 0x14b44f5874e830f 0x1ec1c783dd075a 0x5bc3a688850dea 0xf740a5806d0e96)) (q (w 0x1d3444286f500f6 0x2c43a341ab82de 0x1d343a281ab0b4a 0xdac2c540b182de) (w 0x287c04686d91502 0x2f142d2874700be 0x5bc3a684450102 0xa8c036874b071e))))))) (q (q (q (q (q (q (w 0x21ac06e405f8162 0x17e144805f0d7a 0x21ac02285430ead 0x1b6222898d0d96) (w 0x41428081851145 0x47c3ee82348163 0x15243528803050e 0x1d44016875700be)) (q (w 0x2b7a036c44500da 0x2c206ec2d7011e 0x1d4c2f981e115da 0x1fc402f87490e8a) (w 0x152435689230d4e 0x87455d81e3088a 0x109c139874d0ad2 0x1b4208841d0842))) (q (q (w 0x1a9440186b10bea 0xb43ab84450a92 0x2c611a808f0e86 0x8d208fc41116bd) (w 0x67a0b7c06d084e 0x134c0b784291576 0xf2427080c70ff2 0x1d143a983e907e2)) (q (w 0x1a9440183b500da 0x111402f87490a86 0x13fa0b7c0b10ea2 0x248c4b4835b14ba) (w 0x9a422285430d5a 0xc220c2c7110e9a 0x6140cfc421084e 0x98c2e885d315aa)))) (q (q (q (w 0x13845e487f90472 0x1a9440187450ea6 0x156c2af818d0496 0x11142a186a70fe2) (w 0x2c43a8806d02de 0xcdc169406d8512 0x1b406f40b185ea 0x1b6144805f0e92)) (q (w 0xa8412983f50ca1 0x200c4c783a5070e 0x1a9412c82511056 0x1d4c2a288d50d4e) (w 0x1d2c03683dd0e8a 0x111437a83550006 0x1d2402287570e8e 0x92c08840df80be))) (q (q (w 0x1a422286f506aa 0x235402f874901be 0x1d5c03683dd088a 0x17dc35140df808a) (w 0x17d4047874308ba 0x15143a5824b0d62 0x1143ab800311aa 0x17c3a4844501be)) (q (w 0x1d0a06fc06d07ba 0x23404787110ada 0x1514352880309c2 0x4460228757088a) (w 0x37c22f849f01b9 0x374088875081bb 0x13842b6823481bb 0x14e429e87510e86))))) (q (q (q (q (w 0x1514352880301ba 0x1d2c0228757088a 0x1d2402287570006 0x2143a440dd80be) (w 0x30c036408580be 0x2b12061c0dd0e9a 0x1a9a088c373056e 0x1d5c17b854301f6)) (q (w 0x1d2422286f5008a 0x4420b7c0df00be 0x100c1fd80c305a6 0x1d34042874b02de) (w 0x1b603680df01ba 0x102c1ee82d907ed 0x17c3a485490d4e 0x1b43a78747088a))) (q (q (w 0x1b43a784cb1136 0x16742a1405f8512 0x1d5c3a98745088a 0x1d3c02f86f5008a) (w 0x10ac337404580da 0x200c0d788ce80bf 0x542036c2710fda 0x4e429f809b0a16)) (q (w 0x13a42118346810b 0x157a061c803067a 0x7417540dd928a 0x5ec043401d85e6) (w 0x1b45b788c3016e 0x1a9c35285f50b1a 0x23542a2818b0d62 0x58a06fc25703ba)))) (q (q (q (w 0x56250813b002a 0x446138818b1275 0x5625083290029 0x1dd20a8c93f0ee5) (w 0x1b920b1c7730006 0x244033416f81ca 0xfdc3804067800a 0x19e03383dd07de)) (q (w 0x1ec400881830155 0x199a033c00500ce 0x19c1c780810546 0x2ae0b480448123) (w 0xb920b4c07d012d 0x4742af81db0fe2 0xcc43df81ad0eee 0x25fc3e2802d04c2))) (q (q (w 0x92c0ca870307e6 0xbc0048335008a 0x1f4046871f02d2 0x60e04880670f4a) (w 0x9cc0f084d30265 0xfcc38486f10df2 0x151c35885f512fe 0x1a041b087cc830b)) (q (w 0x87409981db0a0a 0x9cc1f983790faa 0x614394870d0f02 0x92c022813508a6) (w 0x4ca0c2c335032a 0x17d42e487f1038a 0x9cc2a186b10d4e 0x1c6c3d787730dfe)))))) (q (q (q (q (q (w 0x6540c287ab0dc6 0x25c0468021066a 0x4d41ea8045011e 0x1f40c1845316c6) (w 0x832010c09100ce 0x14841084091832a 0x101c46a41838a1e 0x7f419a824b032a)) (q (w 0x61601080450462 0x1be2048c0790121 0xa404886dd130a 0xc404787710012) (w 0x6160108067030a 0x207a085c25d0215 0x1ac42fa80a90352 0x6362a286a51006))) (q (q (w 0x6a604783690ee1 0x5a20d5c3750e31 0x20409e4169830a 0x4f60d587928103) (w 0x101c03c81950659 0x6161ee843b0ae2 0x6ae3c983eb0df9 0x61629f83c70309)) (q (w 0x1c820d6ca1b1741 0x6b60d683e706ea 0x60c0ab815d007d 0x17ec54080790122) (w 0x73c0eb81850a72 0x15c441e8213033a 0x6b203cc53f0876 0x67409e80790d2a)))) (q (q (q (w 0x75c109813b1266 0x15c40c281bd107a 0x1e621d83c70a7e 0x61403c80f112fd) (w 0xbdc29f843b0ae2 0x1e6010806702d2 0x1e64016804f0f35 0x1ea2027c7a10f3a)) (q (w 0xda426582a715f6 0x1074046822081e3 0xf1c07887c70436 0x3c629a802d06d2) (w 0x3c43d781590f99 0xbdc1e380a9009e 0x3c6033802100f2 0x3ba09dc5350c81))) (q (q (w 0xb04394819d036a 0x1c343c08015044e 0x4ec2b88057005e 0x3c417381070122) (w 0x8403c82f70876 0x1164203401580ce 0x5601083c7002a 0x15e1f582c10081)) (q (w 0xa5414781ed031d 0x2882048c09102e2 0x4340738865053e 0x50413d86ef00d2) (w 0x28b439484c90376 0x1e840de836900ae 0xb9c17b8295051e 0x1c3404087af07d2))))) (q (q (q (q (w 0x19c21d85710122 0x1e43e680150042 0x234160872880af 0xbdc3d0409187de) (w 0x654048870c81e3 0x19c047878100ae 0x1e0202bc0790042 0x234394808f0fde)) (q (w 0x41e04787808123 0x157c35b88030121 0x92c0ca870d07de 0x34436487ee8123) (w 0x1ca407882a50082 0x24404087af011a 0x15c03c802100ce 0xc941c082fa80af))) (q (q (w 0xf6c05840798786 0x3c0538079063a 0x148c0f684b309b6 0xe7422783350a3a) (w 0xf54016843506fa 0xd44204808d0216 0xc72007c4590e2e 0x1374185832505ba)) (q (w 0x12cc290820b08f6 0x23400782f706b2 0x10d4130810b0e2e 0x19c00a8057005a) (w 0x25a007c0210876 0x289c38f4015866a 0x11943d740218eee 0x19e004809680af)))) (q (q (q (w 0x150c3d5859d0f4d 0x15bc0d040798006 0x229c491809a8103 0x1b0c35e86bf0b92) (w 0x27c3e682e70abe 0x1e84377802506da 0x114125800307e6 0x21403c4091826a)) (q (w 0xdb42e4862b1246 0x151c35886af0d5a 0x24437187930f5e 0x2a41ea822b07f2) (w 0x11417b8015032a 0x3c1da8081026a 0x10cc2af4079888e 0x1934246408187d2))) (q (q (w 0x2461ea82f71266 0x286c04489b70f25 0x105c12580908137 0x541158195001e) (w 0x150409286a68123 0x1144cf86b6813f 0x20e1f980830abe 0xb14041822b0f49)) (q (w 0x1efc17b84e10f2e 0x1f04125800f005a 0x65404887030eee 0x10b2041c079002a) (w 0x24404187c50456 0x1ef203cc00f00f2 0x109402283f5146e 0x22c29b871f07fa)))))))) (q (q (q (q (q (q (q (w 0x4c43df80030f8a 0x5400787a501de 0xcc2041c07903d6 0x172a048c07900ce) (w 0x3c03c83850116 0x24400a81950e1a 0x540ca8083080e 0x2440ad87ae8123)) (q (w 0x27c37f409180f2 0xc00a81950496 0x20e00780830122 0x1e404180670159) (w 0x2461fa80788107 0x1f3411b84250b65 0x3bc09887d30122 0x7ac00a824b001e))) (q (q (w 0x24603c8083087a 0x1e9c38d8425046d 0x54125808b0456 0x3c048800300f2) (w 0x22c4e6871a814f 0x157c4c683dd084a 0x1a9c35287f11006 0x29c1d083c1012a)) (q (w 0x1e400780030496 0x1ea400a80910106 0xc07781310456 0x5403c81eb0122) (w 0x1222007c07d001e 0x560ee804502ee 0x1c1415281f91255 0x1bc4293835b084a)))) (q (q (q (w 0xb14045884f07a2 0xb438386fd0df2 0x1f6203cc3b5072a 0x1dec03ec425042a) (w 0xc0c43d87150ee2 0x1f2041c385005a 0x1f6016877b070a 0x11436e802508e1)) (q (w 0x1f438a80ed04be 0xb43b8877b058a 0x14dc08082b280fb 0x1e404181bd00fa) (w 0x1c1c121870480f3 0x206c041c89b00fb 0x283a03cc02d00f2 0x1ef440d8797004a))) (q (q (w 0x11437381bd0486 0x1c0c08081d110f6 0xb403c87bf0eee 0x7fc0fd829a80f3) (w 0x1934163806f0b92 0x161c47280250cd6 0x187437582df082e 0x2a408081d1008a)) (q (w 0xda41f4802d001e 0x24603c802d0caa 0x105c0e889330435 0xb4048879b0ee2) (w 0x1bf2048c07907d2 0x24401687070c3a 0xb4041407980f2 0x50a03cc0791036))))) (q (q (q (q (w 0x20ac3f88619105e 0xb2c364836715d2 0x187421b898d0436 0x239420b83e9070a) (w 0xdbc50f86ea8107 0x1a40418827005a 0xe14054841711ca 0x2ee2041c00f07d2)) (q (w 0xb43df857b084a 0x28dc02240918ade 0x2c8c03084250f7a 0x14dc04887971772) (w 0x15bc04187bf0eee 0x1e61ca802d00f2 0x1e2048c25712f5 0x1c8203cc00f12fa))) (q (q (w 0x25603c80931446 0x254076897d00f9 0x12ac2b7800f005a 0x4dc39140a78cd2) (w 0x29c5ac8a230246 0xb400786690ade 0x20c0cb8079070a 0x2b644d8796814f)) (q (w 0x2b416283210af5 0x2a43df87c10e06 0x179c0228083005a 0x7741c280a702ee) (w 0x3a041c00f00f2 0x216451d40ad802a 0x170c312869102aa 0xdb40128911052e)))) (q (q (q (w 0x145c05687cf0dd6 0x12cc15984610a4e 0xb4181825f037a 0xb8404186690ade) (w 0x7740bb83850d16 0x29c022800f00f2 0xb400a8706815b 0x29c0bb81dd0bce)) (q (w 0x2c6007838500f2 0x2c405680150e45 0x29c0bb8495005a 0x5603c800f03ba) (w 0x125438c881b0129 0x3c0ee80a702ee 0x54041856f00f2 0x1f40e68468812b))) (q (q (w 0xb440d801b15f2 0x228a00dc0930ade 0x157c3ce89bf0592 0x25400d80af1242) (w 0xa3c149824b037a 0x2e640c4826904d6 0x179c02280a909c2 0x7741c280a702ee)) (q (w 0x20c2b7800f00f2 0x226c3cd401b802a 0x179c00a801b0e0e 0xe1401680a702ee) (w 0x56007807903ba 0x1843cb83e9009d 0x4ec09083950a7e 0x3c05481770037)))))) (q (q (q (q (q (w 0x13e29f8015000a 0x5400280a90035 0x17b44a0401b8a7e 0x474439870501f6) (w 0x1c1c58087c680f3 0x23438c407980f2 0x1e5c3cd811d11fa 0x20e022802d001e)) (q (w 0x13844c6887703e5 0x29e0468004812b 0x20c583889b00f1 0xb4007801b008a) (w 0x13c29f8015000a 0x95c19f84668037 0xacc44d807d00f3 0x26542b781210a4e))) (q (q (w 0x3c016804f0036 0x14fc00a80050a6a 0x13e06487768037 0x23c3bd87790126) (w 0x2a7401680a9160e 0x14fc00a80050036 0x20c04787708107 0x6c29f8015000a)) (q (w 0x20e20e82e88037 0x1c54390813b02ed 0xda4171835501c6 0x23c0468535054e) (w 0x19d44388602815b 0x1dea057c62112be 0x1efa027ca9d009e 0x13c05787cf0252)))) (q (q (q (w 0x4e4159856f011e 0x14d4016800f0152 0xb8429f8015000a 0x6e400d404f8036) (w 0x1c8c049871e815f 0x26e458440b1805a 0x15bc04980d900fa 0xa94230802d001e)) (q (w 0x6c265804f008a 0x13c1bb87be809f 0xb405780b104e6 0x1400d808d054a) (w 0x5b203ec53f002a 0x1429a82a7009e 0x1f400d853f002a 0x72c01282aa809f))) (q (q (w 0x1b540ee8177023a 0x23c04687150e46 0x1f6016800f008a 0x1bc2049c13b0501) (w 0x1f404680ad162a 0x54002800f0126 0x1f600d804f0a7e 0x86c056c08f0ef5)) (q (w 0xda403e841d11b6 0x54002802d07d2 0x265203ec01b0a7e 0x1efc3e380af8a4e) (w 0x2bc3bc40b1805a 0x4ec09f40af8eee 0x1fc40af83cd008a 0x1fe436886c90bea))))) (q (q (q (q (w 0x3c04780af04e6 0x14027807d0162 0x1c7a058c53f002a 0xacc2b780c9811a) (w 0x13c03e80b10126 0x1429a801b05c2 0x1e4a00ac53f002a 0x19a43d2861d00c2)) (q (w 0x22409d84ab000a 0x9a00dc53f002a 0x170416588cb0056 0x105c2368095164a) (w 0x5dc39d80a90c3a 0x9e02284e1023a 0x1e9447e871b014e 0x3c0bb87ab0ade))) (q (q (w 0x22400d8045023a 0x540ad87730a7e 0x26fc1ec873a8057 0x1e4c00282c509c2) (w 0x474015881b1096 0x149c00d804502ee 0x2243d5800f0152 0x540ad87730a7e)) (q (w 0x6c12187a68037 0xae00a853f0112 0x1459c808d1285 0xb43c9809b06d2) (w 0x22400d87a70996 0xac2b787a50a7e 0xb84030402b802a 0x132c27b80450056)))) (q (q (q (w 0x56c3b9801b0f4e 0x5429f800f0112 0x6e5b1807f002b 0x54294899502d9) (w 0x109410c8bce8057 0x14fc4c6802b000a 0x46c2af402b802a 0x6445a4832307ba)) (q (w 0x2f3c00a800f0ade 0x1e5a027c411084a 0x18600a85a51072 0x1840c888390ea9) (w 0x22842708015009e 0x1f943e886cb14c2 0x1b243f8801b008a 0x2ba027c00f0056))) (q (q (w 0x1f440278005011e 0x3c01586c90fca 0xae00d80450a7e 0x5429489950191) (w 0x1fc43478ba2809f 0x21c40e385f31092 0x26fc211841f0d06 0x1e5c16280950916)) (q (w 0x138405487c10b4a 0x3745b74061823a 0x87a03ec5e10fe2 0x24e08e80898bda) (w 0x92c049851900f9 0x1842b788af051e 0x9cc135804f000a 0x5dc5cc818904d2))))))) (q (q (q (q (q (q (w 0x3c29f802b03ba 0x11427080150a52 0x12ec4b2402b8036 0x2d82027c417004e) (w 0x1bc4030c07b0576 0x13c002808d0e42 0x1f4125828d037a 0x21cc00a85290a7e)) (q (w 0x2214270818904d2 0x4740bb88fd0fe2 0x3c015801b008a 0x1425f8026809f) (w 0x13c1c1838f0c6a 0xac00d80150a7e 0x474044800f03ba 0x11400781dd02ee))) (q (q (w 0x23c38a40278036 0x18437c404f883a 0x1fc4442808f0ef2 0x13c4c68a370d92) (w 0x11400a800f011a 0x9e013802b0036 0x52027c5a50ee1 0x297c04e40618b4a)) (q (w 0x18437e84c71266 0x187436487f1110a 0x9c0028b89082e 0x138400d80450056) (w 0x6e00a853f001e 0xd7407285f90689 0x22c04b86eb0e46 0x1efc294807b098e)))) (q (q (q (w 0x9e01680150322 0x22141f784c30d81 0x12cc00280270e0e 0x262c29f800f011e) (w 0x1e6c00a81910f7e 0x247a013c01b005a 0x6443df879b06d2 0xae016801b002a)) (q (w 0x132c01580d90e0d 0x262c00d802d16b2 0x12013c027002a 0x9a015c417011e) (w 0x6443df802b0b4a 0x6c00a853f005a 0xb7c0538722804f 0x1b0440188330fde))) (q (q (w 0x3c44283ef0d6e 0x1e6c013877b0a7e 0xae00d802d00c2 0xf7428f86390fe9) (w 0x2c1ae888d0966 0x105c5348b63061e 0x14fc046800500ce 0x1843cd83690a52)) (q (w 0xac383807b012e 0x1600a802d0036 0x8740bb88fb171d 0x1b4436785f51066) (w 0x1439182730fde 0xac383807b012e 0x1dec00781dd002a 0x1600d802d004e))))) (q (q (q (q (w 0x6c00282190f7d 0x2eda002c015005a 0xfbc2b1401580f6 0x594022401b84ae) (w 0x17d40bc8bcc804f 0x28941c68bab0d62 0x1ac42fa8a7b071a 0xae11781dd1756)) (q (w 0x132c45c8aa104c9 0x21541a086350b8a 0x174c2bc88f3077a 0x1f9405981bf0b9e) (w 0x1a943f586a70fe2 0x163448985f514f6 0x8bc0ee8bab0d62 0x173c2a68634805b))) (q (q (w 0x2bea030c0f903ba 0x762033c4d107da 0x8b4141408989ce 0x25611681888127) (w 0xac204dc2c90185 0x74c02240a78656 0x2c60818044815f 0x112061c1cf0089)) (q (w 0x128402240c983ae 0x366256804481a3 0x11206ec4a70089 0xdc02240338066) (w 0xe601c8044806f 0x112017c02f0089 0x42402240ed825e 0x3c60b0804481df)))) (q (q (q (w 0x912022c1670089 0x12ec12941018006 0x42611689f88207 0xbf2085c0ed092d) (w 0x14ec085410d8072 0x46e296847a8217 0x5aa08ec0390089 0x9e013895d0162)) (q (w 0x42a02fc42f00bd 0x8bc00740b185b6 0x1ad403580de8217 0x1c942a182570b3a) (w 0x19406840df8ffa 0x14b422f847502f6 0x1c8407983cb13c6 0x27ac46184d109e6))) (q (q (w 0x1c8c0a5855d11aa 0x1fc41a484e10332 0x1a94080829f0b1a 0x100403d86b10d4e) (w 0x1c6437885430bbe 0xc3fe87250e36 0x52c0d941218876 0x64380840100f6)) (q (w 0x496200814a8247 0xa2c46a83e50be5 0x4be0178b0a8253 0x2c2ef85830df9) (w 0x109454185cf1616 0x46e5c0811a8017 0x173a098c0ed13d1 0x12a409ac9210b06)))))) (q (q (q (q (q (w 0x200c09bca83156e 0x1a9c35287f10fd6 0x2c6a09cc4250a82 0x4e43b8813b8262) (w 0x4e6119822f084a 0xc09ec12f0e35 0x4f209cc2330272 0x135209ec13b084a)) (q (w 0x2a0c55b85830aee 0xc54039413f884a 0x1a9c3f8806504ee 0x1abc31586a51006) (w 0xf743b540738a82 0xf3c38f414192fe 0x93c3788073002a 0x1c6c490814104ae))) (q (q (w 0x85c09e813f0e4a 0x1fac35387f10152 0x248c35283491006 0xc62039c5410d5a) (w 0x8420b82df07c2 0x1c9438a80df0242 0x20cc35283490152 0x4da010c5410d5e)) (q (w 0x200c0398021084a 0x1a9c35287f10fd6 0x8609c80030a82 0xa2c18f800b0f2d) (w 0x1fac05485f30bfe 0x159c27286af1066 0x200c54184a90ba2 0x1fc449084250d4a)))) (q (q (q (w 0xc3c985450d4e 0x1a943f5840f0f3a 0x8438c84250a8a 0x95c094400b8272) (w 0x9d413681348043 0x1a944ff87f10fd6 0x1f3c2a084250d4e 0x2e00587230f36)) (q (w 0x1c641628a3d0a81 0x2c27085bf084a 0x1ce26580a68017 0x29e11780110ee9) (w 0x127c0db834f05f1 0x1dda06fc2d71296 0x33a090c08f0d66 0x1cc35340cf8496))) (q (q (w 0x21ba094c2330a86 0x4d6068845f01de 0x1c7a09bc2bb12e1 0x7bc01341218242) (w 0x11405780c30302 0x2c2a013c0dd01da 0xc3d287970072 0x260a022c0050f8a)) (q (w 0x62c02282c50922 0x15043528777045e 0x11600780050f8a 0x22c38f84251319) (w 0x15043528803008a 0x1e5a022c0050f8a 0x1f1400187a50b4a 0x10942c14139800a))))) (q (q (q (q (w 0x1fac11286331772 0x26c09c82c50346 0x143e285410d4a 0x1dda09cc7c10f12) (w 0x11411981390e56 0x1f142a086b1001e 0x16940054045800a 0x3c3f587df0f4a)) (q (w 0x1504352842501aa 0x4e65dc80050f8a 0x9ac1278a65165d 0xac34d413d92e6) (w 0x4f42e980210b8a 0x1f043c4817d0692 0x1fc435885f5008a 0x62c40187eb0d4e))) (q (q (w 0x1514352806d03ba 0x1f1409c87770216 0x1efc2308135000a 0x1e942d28797008a) (w 0x4f41144021801e 0x62c036811716da 0x841c28313001e 0x1143e0878908c2)) (q (w 0x1a9c3f886b10bea 0x151435288030fd6 0x1f1409c87770216 0x42bf4021800a) (w 0x1143c486b10bea 0x1b42e785bb0ba2 0x1f0408585450d4a 0x1f1409c87770316)))) (q (q (q (w 0x2d0c4f84045800a 0x11431780f9156a 0x1f942ad855d04ae 0x1b43f586a70fe2) (w 0x1e240c587c10d4a 0x42c2a280210f7a 0x143e281390eee 0xa340618180808b)) (q (w 0x34c13480a30092 0x1a8c53d807b019e 0x95c3d280450e06 0x15741ee88a30496) (w 0x1c7c3e084cb0ab6 0x1a9c3f886b10bea 0x7740c580210f7a 0x1e242a286a500da))) (q (q (w 0x143e2810b0ffa 0xefa010c1390eee 0x1fac010842304ce 0x42c2a286a51006) (w 0x143e281390eee 0x11613586a28043 0x151435885f50042 0x1f1409c87770216)) (q (w 0x237a010c00f000a 0x1260e08ab9034e 0x2752016c02b0059 0x34433940a3849e) (w 0x843d840cf81da 0x42e139815e8043 0x7208bc25708cd 0x2db200ec06f0736))))))))) (q (q (q (q (q (q (q (q (w 0xdc05541398712 0x95407e40378192 0x8bc35a88570146 0x10641c2882881fb) (w 0x152439586b0827b 0x12c4336413f8466 0x8c16182f08283 0x93c33c402386be)) (q (w 0x173c2e2812c8287 0x96c0a08ae90732 0x153409c8578825b 0x4b6096824f0b9e) (w 0x1c0e0826f0349 0x1ac42fa86ad022a 0x1e0ee82330a92 0x12e42bc831b0b9d))) (q (q (w 0xe6c0f441398152 0x4e4096862f01f2 0x17d43528a7b000e 0x1a9c41580a90fca) (w 0x1524358858d1226 0x1a6a003c1dd0466 0x932096c1e50712 0x1ac42c681dd0166)) (q (w 0x244a059c2310a86 0x93c2af413983ba 0x36407780aa8283 0x95c11d40ab8072) (w 0x4de296813682af 0x17ec20e83e9112d 0x17ea0acc369160a 0x15c412f415b87d2)))) (q (q (q (w 0x10ec29f841d0e32 0x20cc0ad89331326 0x2820adc5410d5e 0xec06080c5047a) (w 0xcc2cf80c900c6 0x4ac370835b13be 0x101458785fb0972 0xf7c0ad86fd0356)) (q (w 0x1abc2d1882b1066 0x1e742a086b10d4e 0xee05481590f26 0x1074047808d0e29) (w 0x18c0d4844280c7 0x18e2a086af1066 0x2a2c02a82a1134d 0x9c45cf84ff01fe))) (q (q (w 0x1a8c2b2805584d6 0x17d40548441082a 0x1ab4491862b0d62 0x150435788330696) (w 0xcc0648a788143 0x284221835b1266 0x1504357883300c6 0x1ab449183e91512)) (q (w 0x1c62019c03b0a82 0x1ac42fa808d0d66 0xcc04787710a82 0x10fc50c88968067) (w 0x50403685f280c7 0x1a943c284150ab6 0xd2c11786a70fe2 0x2bcc2a086af1066))))) (q (q (q (q (w 0xec047877300c6 0x150435788330f26 0x5fc37c40338066 0x1bc2031c033011e) (w 0x10fc40a80a1811a 0xcc0318b6b0176 0x26402a40bb8076 0x248c357862b042e)) (q (w 0x106c2208b6b0d5a 0x248c5448565082a 0x3fa02acb6b0d5a 0x1543ce86fd01ce) (w 0x1a8c138826b0aca 0x248c35885f50882 0xcc0318b6b0d5a 0xda437e40558076))) (q (q (w 0x15455b80510886 0x1a9440182170132 0x2ec5b586af1066 0x225a028c03300c6) (w 0xcc02886ff01c6 0x2cd442440338076 0x92201dc41d030e 0x2bc0b5405189ce)) (q (w 0xbc04b405590f6 0x1c3204cc07700c7 0x52c33840bb80ee 0x3061d6852d0f9a) (w 0x18c4f3838f07ba 0xfa43d7808f00f6 0x3163e283ef0e1a 0x4bc3d783f30175)))) (q (q (q (w 0x1fc3d740bb80c6 0x3e40a740e787e6 0x77407fc7cd0e7a 0xeac3c0852d053e) (w 0xe3c073808f075a 0xf741f982570f5e 0x39e06280bb00b2 0xa7c296824b01fd)) (q (w 0x1ec2ef83ad01d6 0x2ec02c83dd071e 0x1c34047878103ba 0x1ca2075c0c501ce) (w 0x25413980ff811a 0x256047878109c2 0xc22095c0bb0fa6 0x14421380a3003a))) (q (q (w 0x4e43ee856906b6 0x178431486d108a2 0x17b42f885f500be 0x37c3d0821d048e) (w 0x2ec02c87d50152 0x1ebc1f883e303ba 0x234394827301d6 0x23c3c0812b07ba)) (q (w 0x7606280e70e1a 0x93c12a80510ad1 0x1f344bc86711006 0x2343948273003a) (w 0x23c3c080eb0f5e 0x1f5406280bb00b2 0x173a00ec0050152 0xf202fc24f04aa)))))) (q (q (q (q (q (w 0x43c26e40bb89ca 0x2ae06c80ab08ee 0x20a062c08f13cd 0xda4041c0ff01c6) (w 0x38e38687c50f42 0x3203fc07f026d 0xd6c1b786ef0192 0x107407f400d8072)) (q (w 0x36006808281cf 0x1adc40180e71319 0x20e38687d3110a 0x37c3e680c51601) (w 0x1c340718083001a 0x324078400d8f8a 0x88c01e81130dde 0x1ebc04b80710026))) (q (q (w 0x9f4213812f005e 0x1f540ee82730fba 0x17d404687290f22 0x1adc40186c30b46) (w 0x4e12b801d0abe 0x4c020812f0f5d 0xbe3d0808d0e52 0x41c08b807f0f5d)) (q (w 0x157c3e686c30b1a 0x95c01780590ce2 0xbe006870d003a 0x1e0408b80590025) (w 0xf34361808f0b1a 0x3401783a70f5e 0x9ec147400d8e1a 0xc0c06180af0c22)))) (q (q (q (w 0x32017c5710027 0x1f4c04a803d8132 0x23446d87288107 0x1e843e28369003a) (w 0x30204ac08f0f02 0x34200807b071e 0x17a057c09500b2 0x1b442af854d04fa)) (q (w 0x17b42fa87f116da 0x11fc4ce8383043a 0x77423540c183ba 0x2c541bf40c384e6) (w 0x30c2088451048e 0x1ebc04980c10902 0x1e043948273015e 0xf4047808d00b2))) (q (q (w 0x1e8404187d5003a 0x11ba006c00d012a 0xf44f387c501ce 0x1ca4047878103ba) (w 0x26640f44095811a 0x37c3e688b901f2 0xb3414f803d003a 0x20c04a839301ea)) (q (w 0x19a006c005001a 0x7620a8ad513be 0xfc24984ed0161 0x117c068853b01da) (w 0xf841f683c4807b 0x276414c403f882e 0x19e35b86bd0fd6 0x117c07680d10925))))) (q (q (q (q (w 0x25611687fc8107 0x4d43e6806713d5 0x1fcc57940678faa 0x1eba057c3ef110a) (w 0x187432687d300ce 0xda400687bb082e 0x22fc57940678f42 0xdc06c87cc8163)) (q (w 0x2c3c00d86ef0996 0x21a433080f30d82 0x1c44708af11236 0xfa400687bb070a) (w 0x6e01c8b0b0f5e 0x6c386843b005d 0x74437740c180ce 0x10ec2b88057027a))) (q (q (w 0x30439487bb0f5e 0x1ebc1f4801b0e1a 0x3403380391616 0x19e58587ae8037) (w 0x2e6490880f0171 0x49c48881470401 0x2e454584e5057e 0xbb4058840d07da)) (q (w 0x1e044f38369082e 0x1eec3d087d50f22 0x200c01d40c1801a 0x27447d84e70cbe) (w 0x74439481bd0dde 0xfb4060808b10f6 0x2c420680b90e1a 0x1e442b88417015e)))) (q (q (q (w 0x10ec00687bb0faa 0x6e00d87a106d2 0x343dd808100cd 0x1c3200dc01b0062) (w 0x15c420b80af0026 0xee00687bb0876 0x19ba01fc559007d 0x1e4454583390096)) (q (w 0xfb417680d30faa 0x95420b83dd07c2 0x95c386807b041e 0x1e8430287af0496) (w 0x343dd80950e52 0xf3c2f785528097 0x1ec29288da80cf 0x1c343948175014a))) (q (q (w 0x95c01d828f052a 0x6c12583690ae2 0x18143d782170876 0xee00687bb0f42) (w 0x1c342b88055051d 0x197c16f844b017a 0xda430e87d30262 0x105c21d87a10496)) (q (w 0x6c01d87810f76 0x9a4469403b801a 0x12c2b882df051e 0x105c3d0801b0496) (w 0x1eec21d803b045a 0xfc538404b801a 0x940728269024e 0x24643778729051e))))))) (q (q (q (q (q (q (w 0x9542b8870d03a2 0x1f543c88257049e 0x10ec3d0801b0496 0xec00687bb082e) (w 0x38201dc04b0f02 0x72c0aa8153022a 0x105c3dd403f804a 0x19dc258404b801a)) (q (w 0x2060ee838511ca 0x20404ec5a50f5d 0x4c03389e70b9e 0x1e442b8808b0f02) (w 0x1eec01d843b0faa 0x954127804b001a 0x19e00d82570e1a 0xa3c420805500ad))) (q (q (w 0x1ec06940558072 0x264c22487af07ba 0x15ac0c986cf1066 0x9a40b5836f01ca) (w 0x2a440e8828f0dde 0x15c402a80950f02 0x1eec01d824b0876 0x19c394804b001a)) (q (w 0x6e00d82570e1a 0x1c400680910f75 0x264386812f0f5e 0x3bc06d80aa8077) (w 0x4ca025c0d9056e 0x49c50782970bda 0x1a2c04980250396 0x23ca02ac1dd070a)))) (q (q (q (w 0x9ac27f803f0aca 0x17b42e1864b0d22 0x283c05c829700aa 0x1a2c04981cb06da) (w 0x9409381dd070a 0x1560358108807f 0x17d42c688c316de 0xd141ee855f0d86)) (q (w 0x1e4412b8b010f9a 0x1f1401d80590faa 0x5438640578036 0x6c3e2805700cf) (w 0x173413c804c80af 0x10c02e80470196 0xf4c37780770052 0x1ca402b87af007e))) (q (q (w 0x1643dd87d5012a 0x1e040ee800d0076 0xfe3d0801b0f8a 0xf7428f86391459) (w 0xaec1a2800906ba 0x72c1b687cd0a5a 0x2c2c01486ef1602 0x1f143d0803b00b2)) (q (w 0x1f1403387af0036 0x1e82004c7af0036 0x16cc01f82170082 0xeb2004c009007e) (w 0x1e404e4029828a 0x6c3e2803b00b2 0x159a01fc70d0012 0x256436485a10176))))) (q (q (q (q (w 0x1c41f980fb04ea 0x16943d78257100e 0x109400487d50f22 0x22c394800d0f76) (w 0x1c34377803f0f02 0x10644d8008807f 0x4643e9403f807e 0xbec18082bd093e)) (q (w 0x256443483a3053e 0x1ebc1c2807107e6 0x95c33887cd0b4a 0x1643ea87910e1a) (w 0xdec00687bb0076 0xfc01a801b0f8a 0x1600280410012 0xfb41f08bb50bfd))) (q (q (w 0x93c45c84cb0ba2 0x2632004c6a70fe2 0x106c2b3400d803a 0x14ec041401b89ca) (w 0x704526827c803b 0xb4426582ac806b 0xfa430a861b0872 0x113456b8415082e)) (q (w 0xda400283630772 0x28c2f481408077 0x1a9c3f886b10b1a 0x1061f08412807f) (w 0x872021c0fd0009 0x1b402182990aca 0x17d40ee822f0202 0x1a9c3f286b10b1a)))) (q (q (q (w 0x142a086a50fd6 0xe3c296807c8087 0xe1c0118a8a808f 0x4b431a847d043a) (w 0xabc051805f0a9a 0x163435280a904b6 0x77449086af0c56 0x2c3435885f50aa6)) (q (w 0x151c35382d90fe2 0x2122026c0050466 0x16f4272805114a2 0x1405185d3033e) (w 0x109c0ef860080af 0x1440189ff0206 0xf5c02885bc80b3 0x18fc1cc805904da))) (q (q (w 0x1fc449088d503c2 0xc4431a4051800a 0x7d4258854d0046 0x15c028824f00be) (w 0x200c358858d1576 0x2484357862b0d4a 0xb6441587f1161a 0x1411985470d4e)) (q (w 0x28c015806080a3 0x4e43538b73055e 0x1ac42fa85530b1a 0xae00282330a8e) (w 0x4241c685770c01 0x8cc0f088c309a2 0x15e0ee80050fd6 0x1412b81ff0059)))))) (q (q (q (q (q (w 0xe2c02b402d8152 0x2a41a4802b005a 0x16342fa86a50d4e 0x1411985470d62) (w 0x2d0c13b89fe8057 0x17240328315006a 0x18ac35288030d62 0x1a9c3f889210d5e)) (q (w 0xb600282330a8e 0xd625d84bf140d 0x12022c0450009 0x2a2c5a040578316) (w 0x68c04d822f0922 0x1a943f58225058a 0x1dca02cc0050a82 0xa2a02ec7a7019e))) (q (q (w 0x263202fc0050996 0x200c49087e707ae 0x1a945e487f110e2 0x138411f85430d4e) (w 0x1240044061800a 0x248c35885c90ce2 0x1a9c3f889210d5a 0x3cc264811a8013)) (q (w 0x5040df8aa907ba 0x1a9c3f886b10b1a 0x1404681208093 0x1402f812280cb) (w 0x1ecc00280a70042 0x1ae097877280cf 0x2ed455486ed053a 0x2a454e877911ce)))) (q (q (q (w 0x248c3528803011e 0x1a9c3f889210d5a 0x40a036c0050a86 0x134413983e50482) (w 0xa2c390855f016e 0x2a402f825716e6 0x1a9440186b10b1a 0x150c35387f11242)) (q (w 0x1bc2038c1dd000a 0x23403880778d66 0x142a186b10bea 0x1b6033806d0132) (w 0x1de42a0848700d5 0x23c036822f153a 0x19e00280670152 0x150435885f500c9))) (q (q (w 0x54167870080d7 0x1be2036c0050032 0x1dcc0bf80718132 0x1acc38d407d800a) (w 0x1ac42fa80790103 0x1e6002822f0a86 0x23403c809900ed 0x8bc2a186b10bea)) (q (w 0x4d4002808f00fa 0x1a9a03bc06d00ce 0x2d42a187a9008e 0x1c1c12b80ad045e) (w 0x19c00280770132 0x1ac010404780da 0x9a023c005008e 0x22c00580678072))))) (q (q (q (q (w 0xe444c406b800a 0x1e4c03a804280db 0x16e42cb800100da 0x139c2fa81730afa) (w 0x31c3588371049e 0x15c2a1805f03c2 0x132c0358163045e 0x2a409787a70f56)) (q (w 0x140238003076a 0x472021c1350003 0x741a9803d019a 0x11840b1805d01da) (w 0x12a00ec00501a2 0x9fc351403d8072 0x1ac435285f50202 0x1eac00e822f0a8a))) (q (q (w 0x2a400080d10086 0x140238003076a 0x409783b08003 0x60028047076a) (w 0x37416b82b50219 0x17d44f689f0803b 0x77410186a50fd6 0x2dac358858d045e)) (q (w 0x92c5d34043800a 0xa142b5804304d2 0x200c20b843b0a7e 0x10e0028b6b0d4a) (w 0x11e23f8001072a 0x1437c80130015 0x10ec29f85710276 0x11fc0008417000a)))) (q (q (q (w 0xfbc284404b808e 0x11fc00080050096 0x1be40a481d48097 0xb8401c80271082) (w 0x11fc00084170096 0x2843804047808e 0x1a9440187ef0132 0x11fc000800516d6)) (q (w 0x11fc0008157008e 0x5ba025c005045e 0x1c042b88b0503a2 0x22c38e89cb112a) (w 0x10ec29f87750f2a 0x12c002847f0002 0x22540384057808e 0x15c046808f0e2a))) (q (q (w 0x15e025847f0002 0x7401c80270ee9 0x76023804b00ae 0x4013c0030085) (w 0x1c72023c00508fe 0x15c402381f10026 0x774117853f0fde 0x10ec5b586a51006)) (q (w 0x1400e847f0002 0xb5c24c80968027 0x4c019803901ba 0x1400e847f0002) (w 0x11e045800a8027 0x4c00e80050ee6 0x12025c0050006 0x74025806702c6)))))))) (q (q (q (q (w 0x2c84380404b8026 0x19c38e87950132 0x402587750116 0x12e009800508fe) (w 0x2a040a889a3106d 0x1c5420e80371132 0xa7c00b835b011a 0xb5c3b9810d05fe)) (q (w 0xcc01c80dd011e 0x400e80130096 0x1dba009c00508fe 0x5e00280210832) (w 0x10c3bd89ef0ee1 0xc0098005082e 0x1643c9401d800a 0x58c001818b0f56))) (q (q (w 0x4bc054801d0002 0x9c002401d800a 0x4bc0028163004f 0x1c6c01e80f68067) (w 0x840b180030d3e 0x4bc00280330002 0x4c1cb4001803a 0x1c6a009c12f000a)) (q (w 0x16fc212801d8116 0xc0098001025e 0xbc38e4001800a 0x1c0400c802101ae) (w 0x2a429f822f016a 0x4bc00087b70f46 0xdd40fb4013800a 0x640028021005f)))) (q (q (q (w 0x1e8c00280130eea 0x12000c001025e 0x26437840138cba 0x18a019c001011a) (w 0x140198b7300d2 0x150c358858d0026 0x1dca009c005045e 0x26437c812f02fe)) (q (w 0x2009c0050026 0x2e42000c013011e 0xad45df82fb069a 0x1c7a009c2d7153e) (w 0x43df87770216 0x1409f80008067 0xe60308714806f 0x411980370efa))) (q (q (w 0x1fbc3bd403d800a 0x17d4019803d0e46 0x150c35288030d62 0xce00280010466) (w 0x2a43f780090e41 0x37c01a86a51006 0x8cc2a186a70fca 0x17d40328001000a)) (w 0x411985430d62 0x35800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,8120885333),(2,983093),(3,299613529804800441443919667231),(4,933438829882075703287895990313),(5,900806795013578805),(6,123325377183825219241648194),(7,52),(8,117660025880662),(9,69823731192480888081596552),(10,15101239453),(11,8265105163174449242141),(12,1013427578130604118),(13,25636380751),(14,116560514154526),(16,15034138720),(17,1477224113386102791),(19,53332152868917),(20,9003002017000097153172),(21,2150187986772521065076918277546025),(22,17614035721781644942685636323487064094),(23,7896030688806460637269),(25,1035951071812632629),(26,69823731192474288125304885),(27,6912663605),(28,55011954441031108776083509),(29,34714589264231965437271802779529919626827910201376),(31,13909804406053731237941),(32,1585320401255981129),(34,170428262178869),(35,900820538908926005),(36,933476008483545427089245536309),(38,262474119073176076866118033428),(39,117110202761270),(40,262474119073176082913431986207),(41,93095184276138634158465077),(42,6287809440369651736244738668601365),(44,262474421378417962865698185260),(45,1878054926522163219),(48,477438189108633631),(57,15385543879723491696681),(63,15369691349),(64,93699573151256281105227829),(66,61151141169385846626064633675685109777),(67,3456759802112509794809805772585385953121837074),(68,499959488062177338),(79,66526963531805),(81,1387141124581662740),(84,67),(89,2454434025279486026118708108435462),(95,1603336997244936233),(111,127008962699465),(122,123709689569481),(128,36574064804468142322942007),(130,66527701991480),(136,14905514205390574116917),(143,123709822853201),(146,1013427024684023869),(148,959333247861825577),(156,11363446581224343445545),(160,208913383776309),(161,4464548961734770491445),(166,123709420920918),(177,963886880704634934),(198,479137679348293209572137717527011362529324),(205,1117015865172402321),(217,1013427572023410748),(225,544988884917198879),(244,195719848296484),(325,544994932298260509),(340,1711545984922222661),(343,11363739315200122454036),(358,1040449725382860996),(362,61151141169391593562277881641292865553),(399,1711561378957606989),(409,2150158270771006118228082599100432),(440,963886878959804444),(442,66526963736607),(457,1040455223679312073),(463,544996031809904671),(473,1396149973103861813),(487,210013231177775),(579,13909322468668545187893),(678,218259904036963),(681,1396146124611772457),(703,222655533957126),(705,1788117074863382601),(710,3547445),(716,3252501),(722,1745097),(726,3318049),(738,224307217989731),(740,3547433),(743,1783483730447679532),(744,1819512527466643500),(745,1842030525603495980),(762,3547447),(778,3252549),(789,3514697),(793,14610298737421724516418),(849,1396182409099534389),(857,1396182408629755935),(875,12101501001654058950673),(993,12101501001654193168401),(1008,62644818754065449564296782821318008902),(1010,3416421),(1013,3383639),(1016,3416445),(1025,3383679),(1049,3514721),(1072,262474118076966323544475885574),(1090,208913719271453),(1101,1646749),(1124,13134969048988199067689),(1139,125356540272694),(1163,210013633912919),(1168,25501802541),(1169,3481969),(1248,1013430876330254481),(1341,11437233557518980292615),(1345,210013029621791),(1346,24696938576),(1349,262470492037476332793527459884),(1363,25502244956),(1371,25636462686),(1388,202316918161456),(1401,1585320401457348681),(1414,25502064717),(1450,11437445227251558162473),(1462,1878054926186635317),(1465,11363739315200122396692),(1488,1657385142522028080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1c543bb83750ee5 0xcc0188013006a 0x1acc3914013800a 0x150c35885f5006e) (w 0xc600080050466 0x1df438a80610ef5 0x400282330062 0xd635180048067)) (q (w 0xd413980bf0e41 0x17d406f82cd053e 0x150c35387e50d62 0x3d400280010466) (w 0xd600980330726 0xb343bc88e71191 0x1a9c3f2803501be 0x1400082330a86))) (q (q (w 0x4c019839301ea 0xc2009c08d011e 0x8cc01c4031811a 0x1dec3be80050002) (w 0x1c82018c08d0062 0x1a8c139807f0252 0x8cc2a186b10bea 0xce04680050002)) (q (w 0x150c35885f50101 0x1401980010466 0x2db41c38a8a8067 0x173c2bf854d0046) (w 0xecc037826b0222 0x1c38c8b0d009a 0x1fc400980a9090e 0x11fc357862b0d4e)))) (q (q (q (w 0xcc2c681390062 0x150c35885f50aa6 0x1e00280010466 0x1c25e839f0e49) (w 0x23400280010466 0x1cc03f8778800f 0x411985430d4e 0x1dca011c007000a)) (q (w 0x2a438a802300a2 0x1df4018847f0002 0x23400980070ee2 0x70c0024007811e) (w 0x34074803a8027 0x2a42e885d30b5a 0x200c00280010466 0x1abc419862b0d4a))) (q (q (w 0x21435387f1110a 0x2400d83690f66 0x154c02285a50f2a 0x200c2e485f50152) (w 0x248c357862b0d4a 0x1ac42c681390d5a 0x1400082330a86 0x9c00380130f6e)) (q (w 0x95c09287008013 0x14c00480210366 0x8cc2a186b10b1a 0x4e00380050002) (w 0x562d280150df9 0x2a45b980550165 0x141198a7b0b1a 0x1ac42fa800103ba))))) (q (q (q (q (w 0x5402c802a8047 0x4e41ca80a90046 0x1411986b10b1a 0x5600380210002) (w 0x2adc54283dd023d 0x1a9c3f88015154e 0x1ab449186a51006 0x1400082330a86)) (q (w 0x4c00380090042 0xafc2c186328013 0x2bcc1ee83ed0fc2 0x13c29683690082) (w 0x1a943f580a90ef2 0x8cc2a186af1066 0x1064002877d0002 0x5c37c807b0042))) (q (q (w 0x4a400480070eea 0xea009c0050002 0x245c00d831f0666 0x2a444283cf082e) (w 0x1fc431586a51006 0x1abc41980410d4e 0x1400082330a86 0x1de4027852d05aa)) (q (w 0x1abc31586b10b92 0x14fc2a186ad1246 0x1dd43be80010466 0x4c00380050042) (w 0x1400081290012 0x1dd400580048027 0x2704014400b800e 0xfc03483dd0572)))) (q (q (q (w 0x411980a30282 0x1fc4358858d000a 0x354016852d0d4e 0x14b416a86dd0016) (w 0x1cc3bc804f0b4a 0x243be87750026 0x172435380a9072a 0x248c357862b0d62)) (q (w 0x1c29f85430d5a 0x2600280010466 0x1714268818d16d9 0x17442e98105001a) (w 0x4e41f48143090e 0x2a43db87a30aa6 0x1ac42c685f50d4e 0x1abc41986a51006))) (q (q (w 0x58c00082330a86 0x1400380090042 0x240b18021004e 0x64005c005000e) (w 0x3600280070012 0x4e02d8b550a99 0x411980a9010e 0x562e781dd000a)) (q (w 0x54157801300e9 0x1142e785990d4e 0xc3d5858d0272 0x240b18553001a) (w 0x1c2a186b10bea 0x4e00280010466 0x4c07c82a903d1 0xc3d580228027)))))) (q (q (q (q (w 0x150c0048163001a 0x140008233000e 0x13840158012802b 0x1142e781010c2a) (w 0xc3d58139002a 0x2c21d8553001a 0x1f943f8800902c6 0x1ac435385f50b1a)) (q (w 0x411980a90a86 0x66a004c007000a 0x2e00480050a7e 0x69c00f804910c1) (w 0x54c14f84830f66 0x1b5c3e18ad91742 0x2c37281cb004a 0x1fc431589231242))) (q (q (w 0x1a9c35786ad0b92 0x1e542a483690d62 0x4119807b1136 0x1edc0048217000a) (w 0x2e00380210e02 0x84005802f0f45 0x5340038009000a 0x42005c0070012)) (q (w 0x240038005013e 0x11a005c00b04ae 0x1400580090b4a 0x2a0c0448566801b) (w 0x1a9440180a9084a 0x95c2af83e50516 0x2c2a186a70fe2 0x7400280010466)))) (q (w 0x243c9889b06e2 0x2c001800d000e 0xb840234001800a 0x14004800b0002) (w 0x1e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h44 h52 h56 h58 h59 h62 h63 h64 h66 h75 h76 h80 h92 h96 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1310 u58 58),Z2368,Z3593⟩,⟨(R u76 Z501 76),(R u96 Z1587 96),Z2610,Z3784⟩,⟨Z920,(R Z1870 u108 108),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3951⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2061 u120 120),Z3327,Z4062⟩⟩,⟨⟨Z141,(R (R Z1366 u11 11) u59 59),(R u63 Z2398 63),Z3651⟩,⟨(R Z644 u5 5),Z1723,Z2677,Z3840⟩,⟨Z954,(R u37 Z1910 37),(R u121 Z2943 121),Z3973⟩,⟨(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3456,Z4111⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z1470 u61 61),Z2444,Z3710⟩,⟨Z693,Z1771,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨Z994,(R u37 Z1969 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4017⟩,⟨(R u56 Z1189 56),(R (R Z2196 u11 11) u59 59),Z3508,Z4135⟩⟩,⟨⟨(R Z404 u80 80),(R u96 Z1537 96),Z2541,Z3759⟩,⟨Z779,Z1818,(R u63 (R u56 Z2811 56) 63),Z3906⟩,⟨(R Z1036 u92 92),(R u56 Z2019 56),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4040⟩,⟨(R u57 Z1245 57),(R u62 Z2332 62),Z3564,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1314 u58 58),(R Z2378 u126 126),Z3604⟩,⟨(R u66 Z505 66),(R u96 Z1641 96),(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u66 Z925 66),(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3955⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),Z3335,Z4085⟩⟩,⟨⟨(R u76 (R u66 Z178 66) 76),(R u75 Z1386 75),Z2404,Z3656⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1734 u2 2),Z2687,Z3860⟩,⟨Z962,(R u101 Z1932 101),(R u121 Z2975 121),Z3978⟩,⟨(R u21 Z1143 21),(R Z2164 u108 108),Z3470,Z4117⟩⟩,⟨⟨(R u66 Z290 66),(R u85 Z1490 85),(R Z2459 u64 64),Z3716⟩,⟨Z716,Z1782,Z2753,Z3882⟩,⟨Z1006,Z1983,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4023⟩,⟨(R u56 Z1198 56),(R u37 Z2278 37),Z3515,Z4142⟩⟩,⟨⟨Z459,Z1553,(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨(R (R Z798 u12 12) u32 32),Z1831,(R u63 Z2823 63),Z3910⟩,⟨(R Z1041 u92 92),(R u56 Z2028 56),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4044⟩,⟨Z1256,(R u62 Z2341 62),Z3570,Z1256⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z1337 u92 92),Z2382,Z3620⟩,⟨(R u75 Z557 75),(R u96 (R Z1656 u80 80) 96),Z2641,Z3827⟩,⟨(R u66 Z929 66),(R u101 Z1895 101),(R u121 Z2933 121),Z3963⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),Z3351,Z4097⟩⟩,⟨⟨(R u76 (R u66 Z182 66) 76),Z1403,Z2415,Z3663⟩,⟨Z672,(R u66 Z1751 66),(R Z2694 u120 120),Z3864⟩,⟨Z980,(R u101 Z1937 101),(R u121 Z2982 121),Z3993⟩,⟨(R u85 Z1157 85),Z2168,Z3491,Z4124⟩⟩,⟨⟨Z346,(R u62 Z1510 62),(R (R Z2483 u80 80) u108 108),Z3722⟩,⟨(R Z721 u80 80),Z1791,(R u62 (R u56 Z2767 56) 62),Z3886⟩,⟨(R Z1013 u52 52),(R u101 Z1995 101),(R (R Z3101 u92 92) u108 108),Z4027⟩,⟨(R u96 Z1216 96),(R u101 Z2304 101),Z3524,Z4149⟩⟩,⟨⟨Z478,(R u63 Z1571 63),Z2583,Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1843 u44 44) u52 52),(R (R Z2856 u120 120) u127 127),Z3940⟩,⟨(R u21 Z1057 21),Z2033,(R (R (R Z3311 u120 120) u126 126) u127 127),Z4053⟩,⟨Z1288,(R u62 Z2346 62),Z3577,Z1288⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1346,Z2389,Z3641⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),Z2645,Z3832⟩,⟨Z943,Z1905,(R u121 Z2937 121),Z3969⟩,⟨(R u85 Z1112 85),Z2124,Z3415,Z4106⟩⟩,⟨⟨(R u76 Z187 76),(R u21 Z1449 21),(R Z2434 u127 127),Z3680⟩,⟨Z683,Z1755,Z2700,Z3874⟩,⟨Z989,Z1958,(R u121 Z3039 121),Z4001⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3500,Z4128⟩⟩,⟨⟨Z398,(R u62 Z1520 62),Z2488,Z3742⟩,⟨(R Z747 u11 11),Z1808,(R u62 Z2771 62),Z3900⟩,⟨Z1021,Z2009,(R u62 Z3178 62),Z4034⟩,⟨(R Z1231 u120 120),(R u101 Z2320 101),Z3559,(R Z1231 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),(R u96 Z1580 96),Z2591,Z3778⟩,⟨Z898,(R Z1865 u108 108),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3945⟩,⟨(R u85 Z1064 85),Z2052,Z3321,Z4057⟩,⟨Z1299,Z2356,Z3583,Z1299⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1311 u58 58),Z2370,Z3596⟩,⟨(R u66 Z502 66),(R Z1605 u127 127),Z2613,Z3786⟩,⟨(R u66 Z921 66),(R u37 Z1875 37),(R u57 Z2926 57),Z3952⟩,⟨(R u21 Z1077 21),Z2064,Z3328,Z4079⟩⟩,⟨⟨Z151,(R (R Z1367 u11 11) u59 59),(R u63 Z2399 63),Z3652⟩,⟨Z647,Z1724,Z2681,Z3854⟩,⟨Z955,(R u37 Z1911 37),(R u121 Z2944 121),Z3974⟩,⟨(R u21 Z1140 21),(R Z2142 u58 58),Z3458,Z4114⟩⟩,⟨⟨(R u66 Z284 66),(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3712⟩,⟨Z694,Z1772,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨Z995,(R u37 Z1970 37),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4018⟩,⟨(R u56 Z1192 56),(R u75 Z2214 75),Z3509,Z4136⟩⟩,⟨⟨(R Z405 u80 80),(R u96 Z1538 96),Z2547,Z3760⟩,⟨Z781,Z1819,(R u56 Z2812 56),Z3907⟩,⟨(R Z1037 u92 92),Z2022,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4041⟩,⟨(R u57 Z1248 57),(R u62 Z2335 62),Z3566,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1319,(R Z2379 u126 126),Z3608⟩,⟨(R u76 (R u75 Z544 75) 76),(R u96 Z1647 96),(R (R Z2619 u52 52) u59 59),Z3792⟩,⟨(R u66 Z926 66),(R u101 Z1889 101),(R u121 Z2930 121),Z3956⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3337,Z4087⟩⟩,⟨⟨(R u66 Z179 66),(R Z1389 u92 92),Z2409,Z3658⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1735 u2 2),Z2688,Z3861⟩,⟨Z967,(R u101 Z1933 101),(R u121 Z2976 121),Z3981⟩,⟨(R u21 Z1144 21),(R Z2165 u108 108),Z3471,Z4118⟩⟩,⟨⟨(R u66 Z291 66),Z1500,(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨(R Z718 u80 80),Z1785,(R u62 (R u56 Z2764 56) 62),Z3883⟩,⟨Z1010,(R u101 Z1985 101),Z3083,Z4024⟩,⟨(R u56 Z1201 56),(R u37 Z2285 37),Z3517,Z4143⟩⟩,⟨⟨Z465,(R u63 Z1566 63),(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u52 52),(R u63 Z2824 63),Z3911⟩,⟨(R u21 Z1044 21),Z2029,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4045⟩,⟨(R u121 Z1265 121),Z2342,Z3572,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z1338 u92 92),Z2383,Z3632⟩,⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2642,Z3828⟩,⟨Z936,(R u101 Z1896 101),(R u121 Z2934 121),Z3964⟩,⟨(R u85 Z1105 85),(R u121 Z2102 121),Z3375,Z4103⟩⟩,⟨⟨(R u76 Z184 76),Z1409,Z2417,Z3665⟩,⟨Z674,Z1752,(R Z2696 u120 120),Z3866⟩,⟨(R (R Z983 u67 67) u81 81),(R u101 Z1939 101),(R u121 Z3027 121),Z3995⟩,⟨(R u85 Z1159 85),(R Z2169 u108 108),Z3493,Z4125⟩⟩,⟨⟨Z353,Z1517,(R (R Z2484 u80 80) u108 108),Z3724⟩,⟨(R Z723 u80 80),Z1796,(R u62 (R u56 Z2768 56) 62),Z3896⟩,⟨(R Z1014 u52 52),(R u101 Z1996 101),(R (R Z3102 u92 92) u108 108),Z4028⟩,⟨(R u96 Z1219 96),(R u101 Z2307 101),Z3525,Z4151⟩⟩,⟨⟨(R (R Z480 u2 2) u12 12),(R u63 Z1572 63),Z2588,Z3774⟩,⟨Z883,(R (R Z1844 u44 44) u52 52),(R u56 Z2862 56),Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2042,Z3317,Z4054⟩,⟨Z1293,(R u62 Z2348 62),Z3578,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1363 u59 59),(R u63 Z2390 63),Z3642⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),Z2646,Z3833⟩,⟨Z944,(R u37 Z1906 37),(R u121 Z2938 121),Z3970⟩,⟨Z1129,Z2135,Z3420,Z4107⟩⟩,⟨⟨Z247,(R u21 Z1452 21),Z2435,Z3690⟩,⟨Z684,(R u66 Z1758 66),(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨Z990,(R u37 Z1959 37),(R u121 Z3040 121),Z4003⟩,⟨Z1180,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3501,Z4130⟩⟩,⟨⟨(R Z400 u80 80),(R Z1521 u32 32),(R u57 Z2490 57),Z3752⟩,⟨(R u75 Z761 75),(R (R Z1813 u67 67) u97 97),(R (R Z2801 u120 120) u126 126),Z3901⟩,⟨Z1022,Z2011,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4036⟩,⟨Z1235,Z2325,Z3560,Z1235⟩⟩,⟨⟨(R u76 Z498 76),(R u96 Z1582 96),Z2592,Z3780⟩,⟨Z901,(R Z1866 u108 108),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3947⟩,⟨(R u85 Z1066 85),Z2055,Z3322,Z4058⟩,⟨Z1300,Z2359,Z3586,Z1300⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z1312 u58 58),Z2373,Z3598⟩,⟨(R u66 Z503 66),(R u96 Z1634 96),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R u66 Z923 66),(R u37 Z1879 37),(R u57 Z2927 57),Z3953⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),Z3331,Z4081⟩⟩,⟨⟨Z160,(R u75 Z1381 75),(R u63 Z2401 63),Z3653⟩,⟨Z648,Z1726,Z2682,Z3858⟩,⟨Z956,(R u37 Z1913 37),(R u121 Z2945 121),Z3975⟩,⟨(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),Z3467,Z4115⟩⟩,⟨⟨Z287,(R u85 Z1481 85),(R Z2457 u44 44),Z3713⟩,⟨Z697,Z1773,(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨Z1000,(R u37 Z1972 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4020⟩,⟨Z1194,(R Z2217 u108 108),Z3510,Z4138⟩⟩,⟨⟨(R u1 Z411 1),(R u96 Z1540 96),Z2551,Z3761⟩,⟨Z786,Z1822,(R u63 (R u56 Z2814 56) 63),Z3908⟩,⟨(R Z1039 u92 92),(R u56 Z2023 56),(R u63 Z3231 63),Z4042⟩,⟨(R u57 Z1251 57),(R u62 Z2339 62),Z3568,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z1335 u92 92),(R Z2380 u126 126),Z3610⟩,⟨(R u76 (R u75 Z545 75) 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2630,Z3823⟩,⟨Z927,(R u101 Z1891 101),(R u121 Z2931 121),Z3958⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3339,Z4089⟩⟩,⟨⟨(R u66 Z180 66),Z1396,Z2412,Z3660⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1737 u2 2),Z2689,Z3862⟩,⟨Z969,(R u101 Z1934 101),(R u121 Z2980 121),Z3983⟩,⟨Z1154,(R Z2166 u108 108),Z3473,Z4119⟩⟩,⟨⟨Z334,Z1506,(R (R Z2461 u44 44) u64 64),Z3719⟩,⟨(R Z719 u80 80),Z1787,(R u56 Z2765 56),Z3884⟩,⟨(R Z1011 u52 52),(R u101 Z1986 101),(R Z3099 u108 108),Z4025⟩,⟨(R Z1203 u32 32),(R u37 Z2287 37),Z3519,Z4145⟩⟩,⟨⟨Z466,(R u63 Z1569 63),(R (R Z2565 u52 52) u58 58),Z3765⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1841 u52 52),Z2851,Z3913⟩,⟨(R u21 Z1050 21),(R u56 Z2030 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4047⟩,⟨(R u121 Z1268 121),(R u62 Z2343 62),Z3574,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z1340 u92 92),(R u63 Z2385 63),Z3635⟩,⟨(R u76 (R u75 Z593 75) 76),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2643,Z3829⟩,⟨Z941,(R u101 Z1901 101),(R u121 Z2935 121),Z3965⟩,⟨(R u85 Z1106 85),Z2117,Z3399,Z4104⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z1419 u12 12) u32 32),Z2426,Z3668⟩,⟨Z677,(R u66 Z1753 66),(R Z2698 u120 120),Z3868⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1941 101),(R u121 Z3028 121),Z3997⟩,⟨(R u85 Z1166 85),Z2170,Z3495,Z4126⟩⟩,⟨⟨Z370,(R u62 Z1518 62),(R (R Z2486 u80 80) u108 108),Z3735⟩,⟨Z724,Z1797,(R u56 Z2769 56),Z3897⟩,⟨(R Z1015 u52 52),(R u101 Z1998 101),(R (R Z3103 u92 92) u108 108),Z4029⟩,⟨(R u96 Z1222 96),(R u101 Z2311 101),Z3540,Z4156⟩⟩,⟨⟨(R (R Z481 u2 2) u12 12),(R u63 Z1573 63),Z2589,Z3775⟩,⟨Z894,Z1850,(R u56 Z2863 56),Z3943⟩,⟨(R u85 Z1060 85),Z2046,Z3318,Z4055⟩,⟨Z1294,(R u62 Z2349 62),Z3579,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1364 u11 11) u59 59),(R u63 Z2392 63),Z3645⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),Z2675,Z3835⟩,⟨Z945,(R u37 Z1907 37),(R u121 Z2941 121),Z3971⟩,⟨(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),Z3447,Z4108⟩⟩,⟨⟨Z261,(R u21 Z1455 21),Z2437,Z3707⟩,⟨Z687,Z1765,(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨Z991,(R u37 Z1960 37),(R u121 Z3041 121),Z4006⟩,⟨Z1182,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3505,Z4133⟩⟩,⟨⟨(R Z401 u80 80),(R u96 Z1527 96),Z2511,Z3756⟩,⟨(R u75 Z763 75),(R (R Z1814 u67 67) u97 97),(R (R Z2803 u120 120) u126 126),Z3902⟩,⟨Z1028,Z2016,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4038⟩,⟨(R u57 Z1239 57),Z2329,Z3561,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 (R u66 Z499 66) 76),(R u96 Z1584 96),Z2593,Z3782⟩,⟨(R Z906 u2 2),(R Z1868 u108 108),(R (R u56 Z2883 56) u64 64),Z3949⟩,⟨(R u85 Z1068 85),(R Z2058 u120 120),Z3323,Z4059⟩,⟨Z1302,Z2362,Z3587,Z1302⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1313 u58 58),(R Z2376 u126 126),Z3601⟩,⟨Z504,(R u96 Z1636 96),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨Z924,(R u37 Z1885 37),(R u57 Z2928 57),Z3954⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3333,Z4083⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R u75 Z1384 75),(R u63 Z2402 63),Z3654⟩,⟨(R (R Z665 u69 69) u73 73),Z1729,Z2683,Z3859⟩,⟨Z959,(R u37 Z1915 37),(R u121 Z2974 121),Z3976⟩,⟨(R u21 Z1142 21),Z2161,Z3469,Z4116⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨Z706,Z1774,(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨Z1001,(R u37 Z1974 37),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4022⟩,⟨(R u56 Z1195 56),Z2276,Z3512,Z4141⟩⟩,⟨⟨(R u1 Z414 1),(R Z1551 u126 126),Z2560,Z3762⟩,⟨Z792,Z1825,(R u63 (R u56 Z2815 56) 63),Z3909⟩,⟨(R Z1040 u92 92),(R u56 Z2025 56),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4043⟩,⟨(R u57 Z1254 57),Z2340,Z3569,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z1336 u92 92),(R Z2381 u126 126),Z3613⟩,⟨(R u76 (R u75 Z548 75) 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2639,Z3826⟩,⟨(R u66 Z928 66),(R u101 Z1892 101),(R u121 Z2932 121),Z3961⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z3341,Z4092⟩⟩,⟨⟨(R u76 (R u66 Z181 66) 76),Z1398,Z2413,Z3661⟩,⟨Z671,Z1749,Z2693,Z3863⟩,⟨Z971,(R u101 Z1936 101),(R u121 Z2981 121),Z3985⟩,⟨(R u85 Z1156 85),(R Z2167 u108 108),Z3488,Z4121⟩⟩,⟨⟨Z335,(R u62 Z1507 62),Z2475,Z3721⟩,⟨(R Z720 u80 80),Z1788,(R u56 Z2766 56),Z3885⟩,⟨(R Z1012 u52 52),(R u101 Z1987 101),(R Z3100 u92 92),Z4026⟩,⟨(R u96 Z1213 96),(R Z2299 u61 61),Z3521,Z4148⟩⟩,⟨⟨Z469,Z1570,(R (R Z2567 u52 52) u58 58),Z3769⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1842 u44 44) u52 52),(R (R Z2853 u120 120) u127 127),Z3915⟩,⟨(R u21 Z1052 21),(R u56 Z2031 56),(R u96 Z3309 96),Z4051⟩,⟨(R u121 Z1274 121),(R u62 Z2345 62),Z3575,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1341,(R u63 Z2388 63),Z3639⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u37 (R u1 Z1666 1) 37),Z2644,Z3830⟩,⟨Z942,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2936 121),Z3967⟩,⟨(R u85 Z1109 85),Z2122,Z3412,Z4105⟩⟩,⟨⟨Z186,(R (R Z1420 u12 12) u32 32),(R Z2432 u127 127),Z3670⟩,⟨Z678,(R u66 Z1754 66),(R Z2699 u120 120),Z3873⟩,⟨(R (R Z988 u67 67) u81 81),Z1957,(R u121 Z3029 121),Z3999⟩,⟨(R u85 Z1168 85),Z2181,Z3496,Z4127⟩⟩,⟨⟨Z379,(R u62 Z1519 62),(R (R Z2487 u80 80) u108 108),Z3737⟩,⟨Z727,Z1799,(R u62 Z2770 62),Z3898⟩,⟨Z1016,(R u101 Z1999 101),(R (R Z3104 u92 92) u108 108),Z4031⟩,⟨(R u96 Z1225 96),(R u101 Z2317 101),Z3545,Z4157⟩⟩,⟨⟨(R u76 (R u66 Z496 66) 76),(R Z1574 u32 32),Z2590,Z3776⟩,⟨Z896,Z1863,(R u56 Z2869 56),Z3944⟩,⟨(R u85 Z1062 85),Z2048,Z3319,Z4056⟩,⟨Z1296,Z2351,Z3582,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1365 u11 11) u59 59),(R u63 Z2394 63),Z3649⟩,⟨(R Z639 u5 5),Z1712,Z2676,Z3839⟩,⟨Z946,(R u37 Z1908 37),(R u121 Z2942 121),Z3972⟩,⟨(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),Z3449,Z4109⟩⟩,⟨⟨Z262,(R u21 Z1458 21),Z2439,Z3708⟩,⟨Z688,Z1770,(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨Z992,(R u37 Z1961 37),Z3052,Z4011⟩,⟨Z1188,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3506,Z4134⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1529 96),(R u121 Z2516 121),Z3758⟩,⟨(R Z774 u80 80),(R (R Z1817 u67 67) u97 97),Z2806,Z3904⟩,⟨Z1034,(R u56 Z2017 56),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4039⟩,⟨(R u57 Z1242 57),Z2330,Z3563,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 (R u66 Z500 66) 76),(R u96 Z1585 96),Z2594,Z3783⟩,⟨(R Z908 u2 2),(R Z1869 u108 108),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3950⟩,⟨(R u85 Z1073 85),(R Z2060 u120 120),Z3325,Z4060⟩,⟨Z1305,Z2366,Z3591,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
