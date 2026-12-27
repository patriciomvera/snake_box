import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2608115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652339056726) (lf 57349) (lf 57349)) (lf 1466419) (lf 47834259308566) (lf 17114783959)) (node (lf 86321394720901) (lf 103915996946589) (lf 53332555702301) (lf 141304224751857)) (node (lf 1270064574820999186) (lf 1035945575865442438) (lf 9445746397716005191888) (lf 3227973)) (node (lf 468396903785332744) (lf 16040714383) (lf 69826572574823) (lf 138548666662936))) (node (node (lf 13221601413) (lf 103366241173668) (lf 136903762043093) (lf 16980598971)) (node (lf 188435) (lf 4228358177) (lf 139103322218709) (lf 3293443)) (node (lf 1318945) (lf 972891882211819716) (lf 1892455) (lf 3195229)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 140203773452495) (lf 1638472))) (node (node (lf 13355835527) (lf 16711590041) (lf 136904298930329) (lf 139104127525053)) (node (lf 5704458245) (lf 14295834821) (lf 69825498701911) (lf 3195163)) (node (lf 1351717) (lf 6241787981) (lf 1108012517094375590) (lf 3309933)) (node (lf 3288719399) (lf 8855446076609906966728) (lf 141303419363565) (lf 136350717116456))) (node (node (lf 40134926082057) (lf 4094124061) (lf 14967070931) (lf 141304358887615)) (node (lf 10268893319) (lf 12027664488512367419398) (lf 1144037465621479630) (lf 3195179)) (node (lf 56628003266567) (lf 5436465223) (lf 68727060930605) (lf 117657408552976)) (node (lf 7583703087) (lf 6241820741) (lf 2056439) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 1482931) (lf 122610110881991) (lf 2023639)) (node (lf 112711552966797) (lf 851282596235411612) (lf 68725718491165) (lf 1157564759124410608)) (node (lf 119859250946194) (lf 57729796874311) (lf 9445746397715736690848) (lf 3293511)) (node (lf 11342766245) (lf 62127843434569) (lf 69826572574767) (lf 98966515908636))) (node (node (lf 1543577607) (lf 1564839) (lf 123709622509721) (lf 1144052860663316666)) (node (lf 14161207443) (lf 4161241136) (lf 139103322218653) (lf 3178761)) (node (lf 6509830173) (lf 972891882211819656) (lf 56631493189671) (lf 3211615)) (node (lf 7315267629) (lf 132506252353743) (lf 1080995317645164718) (lf 1884262))) (node (node (lf 7305658333200028598407) (lf 4228341811) (lf 9150562459341049888920) (lf 1139548160517701820)) (node (lf 5704687645) (lf 13758931077) (lf 12913153249393756520526) (lf 3178789)) (node (lf 1315079681447600132) (lf 7315628109) (lf 62129454243913) (lf 3285391)) (node (lf 7449468967) (lf 6107603027) (lf 1153054011731837104) (lf 116560312827956))) (node (node (lf 110510650499207) (lf 4094074909) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 127007486189767) (lf 53332690051105) (lf 3326251)) (node (lf 15503532199) (lf 7449731143) (lf 16980517101) (lf 139647641436176)) (node (lf 7583703085) (lf 121510599237829) (lf 2056419) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 136355548954736) (lf 4630585349) (lf 4630585349)) (lf 1466515) (lf 9076798002144061571270) (lf 2056315)) (node (lf 44532435656713) (lf 1564735) (lf 105181121517887267174711324) (lf 1157563659344281824)) (node (lf 6241624093) (lf 468414498119122952) (lf 1892579) (lf 3244363)) (node (lf 792726454291169416) (lf 62127843418185) (lf 13503584177088541343790) (lf 123155772080156))) (node (node (lf 4764917767) (lf 1107989973884518550) (lf 123709622493385) (lf 68727664902204)) (node (lf 3556974611) (lf 1613893) (lf 139103053652125) (lf 3227925)) (node (lf 6509830161) (lf 745551) (lf 468430992672604198) (lf 3162467)) (node (lf 11879686309) (lf 132505178579145) (lf 62129856946257) (lf 2080894))) (node (node (lf 40133852209159) (lf 12685107355) (lf 6241869907) (lf 69826438225983)) (node (lf 10182981059645553131524) (lf 47834058006599) (lf 140202833862875) (lf 3326245)) (node (lf 12148121765) (lf 15906513101) (lf 57731273269289) (lf 3187075)) (node (lf 16040468655) (lf 14430150867) (lf 1153054011597390000) (lf 131953475846196))) (node (node (lf 110511187370117) (lf 8389107741) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 1677910025) (lf 127007083520135) (lf 53332622934048) (lf 3326259)) (node (lf 127005338427527) (lf 4058707078566841466894) (lf 139104396091565) (lf 98966247473176)) (node (lf 7583703057) (lf 120960574963908) (lf 1859763) (lf 136353669906516)))) (node (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (lf 3557187621) (lf 9076798002144061472918) (lf 8523833435)) (node (lf 7674638247921714299016) (lf 17114325179) (lf 139103053766869) (lf 3219847)) (node (lf 990895282853224602) (lf 119310502125765) (lf 15839543460) (lf 3178833)) (node (lf 1433773) (lf 53331750363153) (lf 132507192058031) (lf 138548935098396))) (node (node (lf 11208302727) (lf 1384601) (lf 119311307448473) (lf 141304224768237)) (node (lf 1946361861) (lf 1459212463857246212) (lf 1826911) (lf 3227927)) (node (lf 123705863938193) (lf 1794255) (lf 131407143297191) (lf 3178861)) (node (lf 11611185293) (lf 132506252353737) (lf 4169459615997977296944) (lf 117659019165736))) (node (node (lf 40134925950981) (lf 16845856923) (lf 14967087323) (lf 69826371108926)) (node (lf 1252013892092182534) (lf 47833655336967) (lf 140202699612375) (lf 3260711)) (node (lf 1368103) (lf 15906611405) (lf 66527500509225) (lf 1179664)) (node (lf 16040452239) (lf 14430134419) (lf 811091) (lf 116561655005256))) (node (node (lf 110512261243017) (lf 95509714816837451367415836) (lf 53332555767885) (lf 141304359002337)) (node (lf 14563877015) (lf 127008023044231) (lf 123710025179297) (lf 3277119)) (node (lf 22542605918217) (lf 14966972615) (lf 15906480301) (lf 123155503644696)) (node (lf 97318390276241) (lf 47834326425623) (lf 16712130791) (lf 126458199326806))))) (node (node (node (node (node (lf 141838207991812) (lf 126458870415456) (lf 141838207991812) (lf 141838207991812)) (lf 3959857203) (lf 51682885550102) (lf 2089207)) (node (lf 95118293082253) (lf 139100905971885) (lf 68725987057693) (lf 141304224751841)) (node (lf 102814874558611) (lf 1646665) (lf 8302034753247350751392) (lf 3293509)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 62129856897103) (lf 139648178307096))) (node (node (lf 13221798021) (lf 1564851) (lf 119311441764505) (lf 17114816731)) (node (lf 417811) (lf 4228259873) (lf 123709890928797) (lf 3318163)) (node (lf 2214830105) (lf 7969930299079227113608) (lf 61029942616135) (lf 3277149)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 140203773452463) (lf 1736788))) (node (node (lf 11208417415) (lf 136351522816152) (lf 136903761928345) (lf 1153060609606910172)) (node (lf 5704687641) (lf 117111478853765) (lf 69825498701903) (lf 3244315)) (node (lf 29140078370853) (lf 7315529805) (lf 1108016365720617126) (lf 3342701)) (node (lf 4228259887) (lf 8855378520966094717072) (lf 132507192107217) (lf 138549740404776))) (node (node (lf 79791760533807327459983364) (lf 8389107771) (lf 16846151899) (lf 140204578824415)) (node (lf 118207768879239) (lf 12027736546106405347334) (lf 1144037465621446862) (lf 3244331)) (node (lf 1324083581899038726) (lf 6376005711) (lf 62129722466349) (lf 123154966773776)) (node (lf 3288703017) (lf 50583239802948) (lf 2023651) (lf 136352864600136)))) (node (node (node (node (lf 9798992004) (lf 131956831289446) (lf 9798992004) (lf 9798992004)) (lf 12550840499) (lf 119311441649815) (lf 2039929)) (node (lf 918828891648401540) (lf 1135011022429913260) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (lf 1286173) (lf 44535120453641) (lf 9445746396616225063072) (lf 3342663)) (node (lf 11879653541) (lf 62128917192783) (lf 69826438291535) (lf 109961632350236))) (node (node (lf 2617319431) (lf 1564823) (lf 136903762043081) (lf 2072701)) (node (lf 14161240211) (lf 4161241120) (lf 139103053717709) (lf 3211529)) (node (lf 2214797329) (lf 972891882211803272) (lf 61029808136231) (lf 3244383)) (node (lf 4094009381) (lf 123709085573265) (lf 1144046262788145326) (lf 1966192))) (node (node (lf 1122313) (lf 4228341787) (lf 9150593986187843141784) (lf 1153060608667254972)) (node (lf 5704687621) (lf 14295801989) (lf 12913288357932669026382) (lf 3195173)) (node (lf 11611218085) (lf 3984911095072614285324) (lf 62129454243881) (lf 3309935)) (node (lf 7449600047) (lf 5704933395) (lf 1085498367919390896) (lf 117659824472116))) (node (node (lf 110511187370119) (lf 8389107765) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 963853893275631750) (lf 113812943986823) (lf 53332689952801) (lf 3211569)) (node (lf 127004935774343) (lf 5302181903) (lf 16175177933) (lf 85772107743256)) (node (lf 3288670225) (lf 990910679573217476) (lf 2056403) (lf 123159530176596)))) (node (node (node (node (lf 303109) (lf 138554572243056) (lf 303109) (lf 303109)) (lf 1482805) (lf 8191327264458147414166) (lf 8523849851)) (node (lf 114910844559501) (lf 8523341883) (lf 105181121531399715324264476) (lf 3162371)) (node (lf 103914654638235) (lf 468418346611163144) (lf 15906660517) (lf 3260747)) (node (lf 385069) (lf 62128917192781) (lf 13503584176538181550126) (lf 126454307012636))) (node (node (lf 4765048839) (lf 1482921) (lf 136904298930389) (lf 68727664771132)) (node (lf 5704458259) (lf 46734412161093) (lf 9298167940976811344076) (lf 3277077)) (node (lf 10625756950164750401552) (lf 181425459019852) (lf 495453140528185382) (lf 3228003)) (node (lf 12685025453) (lf 114912724066449) (lf 62129856946225) (lf 98967321215016))) (node (node (lf 40134925950983) (lf 16845873339) (lf 8255152219) (lf 69827176546398)) (node (lf 1237015) (lf 56630151028807) (lf 123710025162959) (lf 3162407)) (node (lf 11611185285) (lf 14832738501) (lf 66528037642313) (lf 3219847)) (node (lf 11745419407) (lf 14698586323) (lf 1007715) (lf 136351522422836))) (node (node (lf 110512261111941) (lf 68723570810925) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 2214797321) (lf 127008023109831) (lf 53332622835744) (lf 3277117)) (node (lf 15503515783) (lf 14027448519) (lf 132507057627309) (lf 109961363914776)) (node (lf 91882494582086001678942224) (lf 120960776315076) (lf 1728691) (lf 138552693194836)))) (node (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 4094074917) (lf 9076798001593970114710) (lf 8523833403)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 121510733455517) (lf 3227907)) (node (lf 8117414157133615939724) (lf 119311039013063) (lf 15168209060) (lf 3211601)) (node (lf 1532077) (lf 62127843385361) (lf 140203907735759) (lf 139648446742556))) (node (node (lf 13355786375) (lf 2039977) (lf 136903762026649) (lf 141304224768221)) (node (lf 3557007385) (lf 117111747322053) (lf 53332690034775) (lf 3277079)) (node (lf 123705863905425) (lf 14631420108) (lf 1108016365720846534) (lf 3195245)) (node (lf 15906218149) (lf 123709085524113) (lf 508967238280806448) (lf 123156577386536))) (node (node (lf 22541666230281) (lf 9224227824150620029082) (lf 14832853203) (lf 141304358985967)) (node (lf 1252047976952643590) (lf 56629748359175) (lf 140202699579599) (lf 3309863)) (node (lf 25841275035655) (lf 15906480269) (lf 13282160193960348811304) (lf 92368640737296)) (node (lf 1450033) (lf 14698569875) (lf 811059) (lf 117661166649416))) (node (node (lf 6198790635083801870468) (lf 103916399665309) (lf 68725987057749) (lf 141304358969585)) (node (lf 14563942553) (lf 963883583378350214) (lf 141302345474265) (lf 3326271)) (node (lf 26940786663433) (lf 16040714439) (lf 139104127393965) (lf 126454038577176)) (node (lf 132503030833321) (lf 52232641372183) (lf 16712130775) (lf 131955757547606))))) (node (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 3557187603) (lf 122610110882003) (lf 16577781975)) (node (lf 112710479126669) (lf 139100905971869) (lf 68725718556749) (lf 141304224686305)) (node (lf 120407060603027) (lf 44535120453701) (lf 9445746397716005191840) (lf 3342661)) (node (lf 468400752277356552) (lf 1712209) (lf 62129856897071) (lf 1277980))) (node (node (lf 882795696314450053) (lf 1466535) (lf 123709622509769) (lf 17114816699)) (node (lf 3422740499) (lf 4094042145) (lf 139103322218701) (lf 3326211)) (node (lf 2214830097) (lf 936859236700815496) (lf 61029808365639) (lf 3293533)) (node (lf 4094042157) (lf 123709085573321) (lf 131407143362735) (lf 1753174))) (node (node (lf 13355901063) (lf 4228358203) (lf 9150593986187843240136) (lf 1153060609606910140)) (node (lf 3557007365) (lf 13490495621) (lf 69825364451415) (lf 3293473)) (node (lf 29139809902597) (lf 6241755205) (lf 9076870067985174806694) (lf 3211631)) (node (lf 7449485359) (lf 1728595) (lf 132507192107185) (lf 139649252048936))) (node (node (lf 79791760605864921497911300) (lf 68723570860085) (lf 14967070875) (lf 140204578824383)) (node (lf 14429659287) (lf 12027736550504854511622) (lf 1843297) (lf 3260715)) (node (lf 1324114368627269638) (lf 7449747535) (lf 1639371844329504812) (lf 126453501706256)) (node (lf 62125695672361) (lf 121510599237843) (lf 2023635) (lf 138551887888456)))) (node (node (node (node (lf 73733) (lf 138553901154406) (lf 73733) (lf 73733)) (lf 12148170899) (lf 122609976631495) (lf 17249018073)) (node (lf 113811198713999) (lf 1135011022429913244) (lf 105181121531399715726983196) (lf 1157564759124345056)) (node (lf 4093911069) (lf 44535120437257) (lf 1859683) (lf 3162443)) (node (lf 97318121808009) (lf 53331750412305) (lf 69826438291503) (lf 116558702215196))) (node (node (lf 4764803079) (lf 1368215) (lf 119311441666201) (lf 68726792364093)) (node (lf 945853788618670227) (lf 4161142816) (lf 121510330736797) (lf 3227913)) (node (lf 53328528744465) (lf 647245) (lf 495453140528414790) (lf 3318163)) (node (lf 7315234853) (lf 132505178595473) (lf 1144045712428351662) (lf 2031736))) (node (node (lf 13745036271623) (lf 4501284810151336230938) (lf 1794139) (lf 2089087)) (node (lf 10182836931263069306884) (lf 954875284611965060) (lf 12913288357382577635406) (lf 3227941)) (node (lf 12148088997) (lf 14027432133) (lf 66527500755017) (lf 3342703)) (node (lf 11879702695) (lf 6107619411) (lf 9445818464107209818288) (lf 123157382692916))) (node (node (lf 110512261111943) (lf 4094009373) (lf 1810525) (lf 9445881521099733975230)) (node (lf 1253401) (lf 127008023060679) (lf 53332555735073) (lf 3244337)) (node (lf 11745419399) (lf 7449862223) (lf 16175177901) (lf 1245208)) (node (lf 7583703081) (lf 120960776315090) (lf 2056371) (lf 126458065109076)))) (node (node (node (node (lf 565253) (lf 139654083887216) (lf 565253) (lf 565253)) (lf 33538661834789) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 139103322218715) (lf 3187075)) (node (lf 846764701413228684) (lf 468418346611146760) (lf 15906414757) (lf 3293515)) (node (lf 483373) (lf 53331750395921) (lf 140203907735783) (lf 131951865233436))) (node (node (lf 9597689991) (lf 1482905) (lf 123709622493337) (lf 563017030879117372)) (node (lf 3557007379) (lf 46734143692805) (lf 8265136760400524181660) (lf 3326229)) (node (lf 88521223381137) (lf 1695949) (lf 495452590436827174) (lf 3342691)) (node (lf 15906250925) (lf 132506252353741) (lf 508967238281003088) (lf 109962437656616))) (node (node (lf 22541666164741) (lf 16845889723) (lf 6376087579) (lf 69827176546366)) (node (lf 47830433718291) (lf 43435608825863) (lf 140202833862871) (lf 3211559)) (node (lf 12148056197) (lf 15906480325) (lf 66528037642281) (lf 83572547584016)) (node (lf 16040452263) (lf 14295916691) (lf 1007699) (lf 138550545711156))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 68725718605909) (lf 141304359002361)) (node (lf 17593863946248) (lf 118211393151111) (lf 53332488618016) (lf 3326269)) (node (lf 1035923583082487942) (lf 14966989007) (lf 16980484301) (lf 116558433779736)) (node (lf 132503030849705) (lf 1761367) (lf 1126035161941164210) (lf 139652204838996)))) (node (node (node (lf 13221568645) (lf 32988906012708) (lf 123709622509781) (lf 17114833147)) (node (lf 7674638256168252850312) (lf 139650796044462) (lf 139103053766813) (lf 3252619)) (node (lf 990895282651873420) (lf 114912455614601) (lf 129757540286628) (lf 3293521)) (node (lf 1532079) (lf 62128917192721) (lf 140203907735727) (lf 1376296))) (node (node (lf 10134610055) (lf 2039961) (lf 136904298930377) (lf 139105067180221)) (node (lf 5704491033) (lf 13758963909) (lf 69825498701915) (lf 3293463)) (node (lf 88521156264080) (lf 1679437) (lf 1108016365720846502) (lf 3244397)) (node (lf 15906349229) (lf 132505178546321) (lf 508967238012370992) (lf 126455112319016))) (node (node (lf 40133852274697) (lf 1548349) (lf 16846135515) (lf 141304358953199)) (node (lf 10268893331) (lf 56630687948871) (lf 1008928926708973774) (lf 3326247)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 1941613) (lf 98965710602256)) (node (lf 3288719401) (lf 981902380739747986) (lf 679987) (lf 123158724870216))) (node (node (lf 7379454313395251101828) (lf 139100906021045) (lf 53332555767837) (lf 141304358969569)) (node (lf 972865490711134344) (lf 1035941177416278150) (lf 141302345474257) (lf 3350935)) (node (lf 26940786647049) (lf 13893165199) (lf 1135039063399170220) (lf 131951596797976)) (node (lf 132503030833297) (lf 51682885648454) (lf 2040055) (lf 136353804124246))))) (node (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (lf 1378133375302656018) (lf 119311441748167) (lf 2023655)) (node (lf 112710479093893) (lf 139100905906333) (lf 68725718556701) (lf 141303956250849)) (node (lf 102265051635858) (lf 40136939708425) (lf 9445746397716005126304) (lf 3162439)) (node (lf 97318121824421) (lf 53331750412361) (lf 69826572574799) (lf 92369446043676))) (node (node (lf 1105927) (lf 1466519) (lf 136904298930391) (lf 16846119099)) (node (lf 10403111059) (lf 34088887386144) (lf 123709890863261) (lf 3350935)) (node (lf 53328528777233) (lf 972888033719779464) (lf 61029808365607) (lf 3342685)) (node (lf 3288702989) (lf 132505178595529) (lf 140203773255855) (lf 1835104))) (node (node (lf 13356032135) (lf 4094124083) (lf 8265118743802991411352) (lf 1153060609606779068)) (node (lf 5704491013) (lf 14295867589) (lf 69825364418639) (lf 3326241)) (node (lf 1315075283132653572) (lf 7315497029) (lf 66528037642343) (lf 3244399)) (node (lf 4228243495) (lf 5839167571) (lf 1153054011731837136) (lf 109963242962996))) (node (node (lf 84122371432583) (lf 4094074925) (lf 14698569883) (lf 140203773386943)) (node (lf 14429642899) (lf 118211393167559) (lf 53332690051153) (lf 3309867)) (node (lf 127005338443943) (lf 6375989319) (lf 1639378441399271468) (lf 131951059927056)) (node (lf 3288702993) (lf 119311307530437) (lf 2023603) (lf 139651399532616)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 1532083) (lf 118211661586583) (lf 140754200477912)) (node (lf 113261375774854) (lf 1135011022027194524) (lf 105181121531399715726917660) (lf 1157564758855909600)) (node (lf 6241394717) (lf 468418346611163204) (lf 23757373539) (lf 3195211)) (node (lf 11342749833) (lf 53331750395977) (lf 13503521126143398363182) (lf 117658213859356))) (node (node (lf 2617434119) (lf 2023591) (lf 136903762043033) (lf 68727664902236)) (node (lf 1946361875) (lf 4026925088) (lf 139103053717661) (lf 3178773)) (node (lf 6509830169) (lf 745549) (lf 495453140528414758) (lf 3342687)) (node (lf 7315365933) (lf 123709085556937) (lf 1974385) (lf 2064508))) (node (node (lf 22541666164743) (lf 12819341499) (lf 6376104027) (lf 69827243532351)) (node (lf 10182981046451145162756) (lf 1630279) (lf 123710025195735) (lf 3309861)) (node (lf 11342749829) (lf 14832771277) (lf 66527500754985) (lf 3252619)) (node (lf 12819243183) (lf 5839151123) (lf 1153054011731607728) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 8389107757) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 2214797335) (lf 118210990497927) (lf 53332622934096) (lf 3309875)) (node (lf 15503581351) (lf 7449731087) (lf 139104396091597) (lf 92369177608216)) (node (lf 62125695639569) (lf 118761551708356) (lf 1859795) (lf 131955623329876)))) (node (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 4094074931) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 1432213954964701230) (lf 123709890977949) (lf 3195139)) (node (lf 990879889489084556) (lf 114912455614661) (lf 15839543492) (lf 3342667)) (node (lf 163831125229612) (lf 62128917192777) (lf 132507192058063) (lf 136349911810076))) (node (node (lf 10134560903) (lf 2039989) (lf 136903762026697) (lf 68726725247036)) (node (lf 5704687635) (lf 1459208065542299652) (lf 9298167940976811278492) (lf 3211543)) (node (lf 123705863938201) (lf 1794253) (lf 127008828350631) (lf 3211625)) (node (lf 12684992677) (lf 123709085556881) (lf 508967238281003056) (lf 116559507521576))) (node (node (lf 40133852209157) (lf 12550824091) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 47830433718279) (lf 56630687899719) (lf 140202833862863) (lf 3227943)) (node (lf 810742502202318980) (lf 13758931085) (lf 62129453998121) (lf 85771570872336)) (node (lf 16040583343) (lf 14698602707) (lf 1007667) (lf 139650057355316))) (node (node (lf 110512261177481) (lf 68723570745373) (lf 68725718605853) (lf 141304359002353)) (node (lf 10805780631) (lf 127007486173319) (lf 123710025212121) (lf 3211583)) (node (lf 1384489) (lf 16040730831) (lf 16980484269) (lf 117657945423896)) (node (lf 132503030849681) (lf 52232641470535) (lf 17114800375) (lf 123159664394326)))) (node (node (node (lf 11074117765) (lf 12685058213) (lf 119311441764553) (lf 16980599003)) (node (lf 1204243) (lf 4228358193) (lf 123709890928845) (lf 3260675)) (node (lf 990895282853224588) (lf 119311039013061) (lf 15839297700) (lf 3178845)) (node (lf 12483674284) (lf 101553310987325458780586000) (lf 132507191861423) (lf 1474612))) (node (node (lf 11208351879) (lf 16711590057) (lf 123709622395033) (lf 141304224653533)) (node (lf 3556974597) (lf 112713432342661) (lf 53332690001999) (lf 3326231)) (node (lf 123156108083344) (lf 5436448837) (lf 1071983720075411622) (lf 3260781)) (node (lf 15906218125) (lf 132506252353681) (lf 508966138500743216) (lf 131952670539816))) (node (node (lf 40134926016521) (lf 4094124085) (lf 14832853147) (lf 141304358887647)) (node (lf 118207768879251) (lf 56630687883271) (lf 1144037465621479638) (lf 3162411)) (node (lf 56627600613383) (lf 1695823) (lf 68727060930637) (lf 109960827043856)) (node (lf 62125695688745) (lf 1744981) (lf 67076786634802) (lf 126457259802696))) (node (node (lf 7379454317793297612932) (lf 139100906021021) (lf 68725987057741) (lf 141304358904033)) (node (lf 1270046982634954770) (lf 1035945575462789254) (lf 141302345441489) (lf 3178821)) (node (lf 468400752277372964) (lf 16040845519) (lf 1957999) (lf 136349643374616)) (node (lf 1080961229026328744) (lf 51682885648406) (lf 17114783975) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff240ec2d707f9 0x195a40fc2dd097e 0xf1c1ff48218c26 0x6dc0dc81149047) (w 0x18bc2ea83e2904b 0x20a62ea8656904f 0x20ae03580710015 0x1042416c3570115)) (q (w 0x100a417c60109b6 0xd4c08e483185ae 0x17c429e435786ae 0x160432a45e78bce) (w 0x17942f586689067 0x20de2b48642906b 0x94408448398c3e 0xffa41dc117023e))) (q (q (w 0x17ac1f6483d8bba 0x1874321483f8c86 0x210e30084149083 0x104c20a860505f9) (w 0x104c2f28418908b 0x106626982e70827 0x1b62423c2c307dd 0x19d442046d98e92)) (q (w 0x1f1c21b87c89093 0x110c3ec484b8fa6 0x10e43f8443b8876 0x1dd221dc43b0fc6) (w 0x10ec3bf8773086e 0x1f0c2b488408877 0x1c3a3bfc7bf0f8a 0x1d2439f484d8ea6)))) (q (q (q (w 0x213e30e86468e7f 0x21463ee84390fd5 0x214421f84350fb1 0x214e33a860e90a3) (w 0x105a42ac5470b79 0x1754329485785da 0xfaa42dc3fd10b3 0x1874322485d8576)) (q (w 0x218633c884e90bf 0x1ca4360c7530d81 0x219635b80d890c7 0x1922433c3b90a15) (w 0xa5a434c46d0aba 0x21ae2eb82030ca6 0x1af2436c5690c95 0x1cb438a46a38d46))) (q (q (w 0x1af60cb83330dce 0x216a437c59d033d 0x2a1b5c36b06de 0x1a9c374436f85de) (w 0xf441f646e9832e 0x21ce142864690e3 0xfb235cc74f0d71 0x12b419d4875895e)) (q (w 0x8e43d948778936 0x8e43c34879846a 0xc9c1a6832890f7 0x1afe35386be90fb) (w 0x15bc325487f81b2 0x12b41f948818962 0x84400548838576 0x221e14c819e910b))))) (q (q (q (q (w 0x3f2444c1370f4d 0x186432b488b826e 0x223e2b485c6911b 0xcea448c61f08d5) (w 0x1b9c0cb4893893a 0x22561bd85ac8dcf 0x225e1ed810508d5 0x226607180df0015)) (q (w 0x37607080dd0015 0x226e17982e90fb5 0xcea44ec2cb0015 0xd6419d489f858e) (w 0x145c1f783f307a6 0xb041f748a18582 0x229603a80fc9147 0xaba453c55d0a31))) (q (q (w 0x184c31948a98242 0x22b61a885169157 0x22be11e82370ee1 0xcec458c2c707d5) (w 0x22aa45ac63b1167 0xb0428d48b784d6 0x22ee1e9833a9173 0xfb245ec6270be9)) (q (w 0x18a245fc3d108ba 0x21343a248c1833a 0x23162c788c38666 0x1d52463c61d0cd1) (w 0x1d3c34d48c980be 0x233600186e31197 0xae2467c2b10a2d 0xccc38686950dfe)))) (q (q (q (w 0x146c0dd857c91a3 0xa0c0cf48d38a2e 0x232c38848d584fa 0x18c2465c3330006) (w 0x1a6443248d78aba 0x234a34cc0030d2e 0x13041fe48658596 0x236e2ae851691b3)) (q (w 0x25a46ec5750a2d 0xa1c0cf48df810a 0x12c4449427f84fe 0x1a9635386a49127) (w 0x18ba353c20d0159 0x9ac45748a7914e 0x238610785f4915f 0xada467c8cf07c5))) (q (q (w 0x1c34471c6950dfe 0x83c0cf48e58666 0x23a61e383fc91cf 0x17d2475c6130c5d) (w 0x236c31748ed8c3e 0x23be2ba833a91b7 0x183a478c12f09e1 0xe5c27a48f38812)) (q (w 0xdcc2b9833a91eb 0x236a2b9c5cf0b92 0x1024223831908f6 0x19c433586110c1e) (w 0x10261ef84e50452 0x23de2e781b50b8d 0x14dc29c85f90811 0xde411486708813)))))) (q (q (q (q (q (w 0x1fa4307843705f6 0x23cc33848f9808e 0x23ee210860e91e7 0x9ac15548fd8f46) (w 0x23e647e88f891ff 0x19ac1bc862309b9 0x23e41fa82290ce2 0x23e629c84e50bf2)) (q (w 0x10dc18d85cf0fdd 0x102620488f89203 0xaba47cc625033d 0x1f2c481c12f04d6) (w 0x24162e781db046e 0x241e2ab81ed0305 0x5a43dc890980c2 0x24160ac89050ff6))) (q (q (w 0x242e2ab83970625 0xdcc482490d80c2 0x1fa421b82fb0fb6 0x17e43078539008e) (w 0x1edc21b87b4920b 0x212c13582af03da 0x1584318490f8c16 0x244e1cb84f29223)) (q (w 0x243e260812f121e 0x173c48ac1db055d 0x14e41b982e90fc2 0xbec48a8900922f) (w 0x182c425826b122e 0x1eaa48ac539008e 0x240c0ed89178b9e 0xc0c17d83730f3e)))) (q (q (q (w 0x8dc487812f122a 0x17e43078905008e 0x155c0c149058a72 0x5a448287b0921f) (w 0x10243b685f911fa 0x241606980f491fb 0x1e2248ac39d09e5 0x6244534919817a)) (q (w 0x11ec29b87d70c26 0xa11fc23f0186 0x147a453c69d0d36 0x24762ae891b8282) (w 0x23f448fc0c30ed9 0x248e23480ac9243 0x55c19b819b0c51 0x89411b82cd0bea))) (q (q (w 0x157428c85170046 0x249631586130c5e 0x1e7a493c2370fad 0x13043d24929846e) (w 0x111c18c88da9257 0x184c23d83df09ca 0xbb4203892491b7 0x2484307892711b6)) (q (w 0x23f41ef847b047e 0x1db429b85f90812 0x10261a682cc847f 0x55a46dc3d71179) (w 0x1ba43a648fd8046 0x1d143a986969243 0x18ba492c58f0006 0x1ce42b24927868e))))) (q (q (q (q (w 0xccc3868695125b 0x59e0b3819e925f 0x65a498c0c30f3d 0x24c43b648cd919a) (w 0x24d61aa82cc9267 0x13d249bc2371265 0xe6427a4939825a 0x24f637181969277)) (q (w 0xcca49fc0610621 0x9ec0cf47118e22 0x175431949418502 0x23824a2c3e31287) (w 0x23dc0e6819f0c42 0x8c16649478b9e 0x252e0db81569293 0x51a4a6c9090f39))) (q (q (w 0xc34986950d92 0x24660618918929f 0x25461cb839d0ebd 0x14624a9c081023d) (w 0x9a415749558aee 0x15cc0d9864a92af 0x25662bd8947069e 0xa4adc47907c5)) (q (w 0x1a4a34ac6950d26 0x13c2349c00311c6 0x1304474447d88fa 0x23a6069840291c7) (w 0x1ec24aec2b107c5 0x83c12d495f8cea 0x258e1e3840092c3 0x1e6a4b2c61d0cd5)))) (q (q (q (w 0x10dc17d49678192 0x24243f349698fd2 0x163c149892092d7 0x25b632986570396) (w 0x240417d8373122d 0x11c1fa860f126e 0x1e82480c5f90a72 0x15ec28b491785d2)) (q (w 0x187c17d833b0632 0xa2bdc621033e 0x1b8c34e869b017e 0x2424425869b832e) (w 0x1b8e48987b48d3b 0x6842bd82e90d3a 0xa4c14a8621033e 0xf3c41480d70bea))) (q (q (w 0x13041fe8403078a 0x14dc0ac82cf0c16 0x8dc1fa860f126e 0x4bc2fc8047044a) (w 0x10dc4b5457b8eda 0x24042bd87f50f8a 0x183c49b876d02b2 0x14e40b7822912ca)) (q (w 0x6c44aa457b8bf2 0x14dc2d7869d83fe 0x1a72425c57b02de 0xfd417d8373111e) (w 0xf1446c469d808e 0xc6c3fa87ef128e 0x14dc167869d086e 0x8a44b2860f126e))))))) (q (q (q (q (q (q (w 0x15ec2fc853902de 0x1fa218dc1691096 0x67a2bdc2ed086e 0x187c310833b12b2) (w 0x101c48485f50fde 0x1edc22387d905e6 0x14dc29c815909ca 0x223c3fd4407844a)) (q (w 0x25a43ed83731212 0x5a420384210f72 0x5640b7831b0af6 0x24dc3b68539008e) (w 0x1e8a18dc5f90c1e 0x126419d4407926e 0xfbc1f683530af7 0x212e255857a8d3b))) (q (q (w 0xbcc21083d10d39 0x22843ed469d9256 0x1fec3dc89091136 0x2112447c53702b2) (w 0x223c17682f307a2 0x21160b48047045a 0x1fec3dc89090fb5 0x5644a689169137)) (q (w 0x1eac02382fb02d2 0x101c3408421086e 0x245a480c76d0636 0xbec09786e31212) (w 0x22d2371c7ab07ea 0xde420685f50c3e 0x56437188451136 0x1a743408537008e)))) (q (q (q (w 0x5a43b6831b080e 0x10362fc8901044a 0x187c31d885d0675 0x223c46c83c50bea) (w 0x89420682ed05d2 0x17e416781691202 0xc6c20386810a6e 0xc6e18d895f0eda)) (q (w 0x2a206c4c109e5 0xb2c28d463b82aa 0x2a371c00b0d3b 0xe5c3d048458046) (w 0x226e0fe809a911f 0x1eba45ac2cb07e5 0xb0419549018636 0x13c423688b0922f))) (q (q (w 0x17d425c88bf0676 0xf441168225082a 0x14dc2fc82f30842 0x22c63b6812f080e) (w 0xfaa45fc46d0c65 0x9ac45f492b8582 0x18442f5860d07da 0x1e1245fc4071202)) (q (w 0x8a43394937823a 0x172a4a3c4e50d1a 0x9ac15781db11ae 0x1a343d88613025e) (w 0x1db41b984e50636 0x251a46bc9010a72 0x17e446b867b117e 0x22fe1bc831b0a72))))) (q (q (q (q (w 0x235e3dc84c10f89 0x24061ea82110be9 0x1e7a4a3c4c109e1 0x1eba45fc237117e) (w 0x8fe18d88bf047e 0x11c11f88b105f5 0x8fc29b88a08637 0x8f4203831b086e)) (q (w 0xc6e47e8516847f 0x163a203c42f0f49 0xf4420a442f9242 0x96412b85f49143) (w 0x1584139863084af 0xccc426872884b3 0xa2a266c4cd109b 0x4c43ac428b84a2))) (q (q (w 0x22fe06487849163 0x1d624a6c1eb055d 0x9043cf495983e2 0x257e26087b08483) (w 0xa3a4b4c55d0c6d 0xbea146c28d0336 0x484283428f86f2 0x10f4307496b88da)) (q (w 0x25be2bc8516887b 0x183c19d82fb0632 0x19c431188f906f2 0x5bc11488f30cd6) (w 0x14e429b80470bf2 0x23ce2fc860e8a6f 0x183c21980c30fe9 0x1e0c40482370fae)))) (q (q (q (w 0x8fc2fc823d0a6e 0x234c47e85188a6f 0x128c3cd49718afa 0x19f411f87a692e7) (w 0x1e9a29bc5370f62 0xf441f749758cfa 0x25e609182ae92ef 0x60a487c061121d)) (q (w 0x1764296497b80c2 0x1604329497d8802 0xa740cd81fe92ff 0x14442a0429d839e) (w 0x1407549818bf2 0x133c20840eb800e 0xf6420b498387ae 0x2a4c2c60901ce))) (q (q (w 0x16c3af498781ce 0xac428e498980c2 0x26361bd85aa9317 0x1af24c7c1b9023d) (w 0x14c24c8c58b0b1a 0x144429e49938bb2 0x265e2e9852c932b 0x15124ccc6130ca5)) (q (w 0x26762bf899b859e 0x15024cfc46d07e5 0x107445049a1859e 0x26962bf853a9347) (w 0x1f7a03dc07b0651 0x19124d3c5590a9e 0xec2a049a98ad2 0x26b62c089989357)))))) (q (q (q (q (q (w 0x1502352c6a50005 0xc524d7c5110c0a 0xb5c20049b180be 0x26d61dd809c9367) (w 0xff2443c29b110d 0x16042db49b7859e 0x7b40f587669373 0x26f612985f49377)) (q (w 0x2524dfc1b103fd 0xfb204ac039007e 0xaf428b49c18942 0xb3c4d249c38ad6) (w 0x2716288853a934b 0x23e24e3c6130ca9 0x2726338866d0b3a 0x272e40682710f25))) (q (q (w 0x27362ac85550fc1 0x19c24e7c5e90a39 0x20b2337c66f0bc2 0x109420c46718042) (w 0x20b62fd88fa8833 0xdaa47dc42312ed 0x1a84001436b898e 0x1a5e34b80028d43)) (q (w 0x65a001c69f0005 0x1b840cb469f8dbe 0x65e37281968dbf 0x81a370c6ef040d) (w 0x1c3419942078de2 0x1bbe38783328dcb 0xcca378c7130665 0x1c5c199470d8e2a)))) (q (q (q (w 0x1c3e399850e8667 0x143a389c7350a1d 0x1d44369450f8e62 0x1c1e3a887068da7) (w 0x1b9234fc7510d3d 0x1d4428746e58ea2 0x1b2e3a986ca8a1f 0x1cea38ac7530e41)) (q (w 0x1d4c34b47178ea6 0x1b7e3a986de8d2f 0x1ab2377c7530ddd 0x1d3c35846ad8e9e) (w 0x1b363a786cc8d63 0x1c0236bc74f0dad 0x1d3c38747018e9e 0xe3a480028e1f))) (q (q (w 0x1bc20cbc749032d 0x1cb436246f18e92 0x1c0e39687028d8b 0x1c72384c72d0e11) (w 0x1cb4392471d8e5a 0x1a8639686a08e43 0x1bea386c72d0e19 0x1bf436846fb8dfa)) (q (w 0x1b7637e86dc8da3 0x1bd235ac6fd0d69 0x1bf436346f58dfa 0x81e37e82068d8f) (w 0xfcc1ea82c30015 0x1e6237ec4a107da 0x245a392c26904d6 0xb14195472d8772))))) (q (q (q (q (w 0x181c2a047318772 0xa2239ac1690e67 0x190c2e8862103f6 0x171a39dc5690c96) (w 0xcea3a4c56b076a 0x1d46268874f89ae 0xca23a9c1bd0c8d 0xb6445349178772)) (q (w 0xffc20183cf13a3 0x27560f882ac93a7 0x1e2613582710f11 0x275e26b83a90a01) (w 0xfc24ecc4af0c95 0x4bc47a49db8562 0xf2c1e488ca93bb 0x27861cb831493bf))) (q (q (w 0x22324f1c61d0cd9 0xe4c199488d897a 0x17ac20b49e58716 0x13d443485be93cf) (w 0x27a632884f290d3 0x1aea4f5c1ed055d 0x159a4f6c0db0006 0xf8a4f7c70d0e82)) (q (w 0x12f427849f188de 0x5fa4fac46f13e7 0x18044f149f782ca 0x27ee26c833a93f3) (w 0x6124fec1090229 0x188432349ff8096 0x9e40cb86f29403 0x1ace00186b28de7)))) (q (q (q (w 0x191a4f9c47313e5 0xb9c4174a0386b2 0x2176255885c940b 0x16d2503c0af0d41) (w 0xe4c27a4a098aba 0x283603080f49417 0x18ca507c41f07d9 0x18043394a118c2e)) (q (w 0x261e07489869427 0x28560e181c50ca9 0x285e0e181c50cb1 0x1c6250cc2090441) (w 0x286e1d087198dca 0x28761e8841f0829 0x27e250fc677118d 0x69431b4a218cee))) (q (q (w 0x28961318a109447 0x14c2359c6b301a1 0xdb42964a278062 0x289a515c3671453) (w 0x229c3764a27805e 0x28b62ca85ce8ddb 0x1242517c8d50441 0x229c39180b3015e)) (q (w 0x283a518c7110de2 0x17b43234a0f87a2 0x186c32b4a338442 0xbb429d4a358526) (w 0x28e61e883f0946f 0xc4a51dc55d0c85 0xd943294a3d80c2 0xaaa51fc4c309e6)))))))) (q (q (q (q (q (q (q (w 0xe1c1894a418526 0x291605086b29487 0x288a1ccc3990629 0xa4432b4a238352) (w 0x29263a3858e948f 0x1e12525c61b0ca9 0x15c442f4a4d895e 0x19dc4274a4f8506)) (q (w 0x34c0ac823094a3 0xcfc1a1882694a7 0x295630a8632904f 0x1b9a520c2631481) (w 0xab252bc1dd03c6 0x5bc29e4a59852a 0x19dc5274a5b8b32 0x297e37c829694bb))) (q (q (w 0x19b2530c5e90ce5 0x187433b8a4f110e 0x298e1e8841a949f 0xf8a532ca350d79) (w 0x18843244a678792 0x29ae30f833a94d3 0x194a536c3c507c5 0xec419d4a6f8afe)) (q (w 0x18843224a71874e 0x29d6158831094e7 0x29de26184bd0e19 0x29e626184bd0e21) (w 0xfb24f8c3c913e1 0x217a53dc3d10842 0x120c2784a7d8cea 0x34c167841a94ff)))) (q (q (q (w 0x2a0e173833a9503 0xaba542c3d1108d 0xbb42094a8784de 0xca400e83209513) (w 0x2a360eb85a89517 0x29f24fcc9f9118e 0x11743144a039406 0xbbc074841288bb)) (q (w 0x2a461ec800a951f 0x2102549c085023d 0x1e3a54ac56f0956 0x19ec3074a97817a) (w 0xddc2d54a998bee 0xe6602e83989537 0x28a254ec05101e9 0x28ac2794a2985a6))) (q (q (w 0xadc38187409457 0x6bc00a8a9f8aca 0xd941b0852c9543 0x26a515ca2b1547) (w 0xaba552c09d0032 0x136420841e783ce 0x14ec29b853c954f 0x18c2554c5f70c9a)) (q (w 0xdec17e4aab84d6 0x24b634f892c955b 0xc0223ec12908f9 0xbb44c24aaf86f2) (w 0x2ace30189649563 0xfca55ac6850c85 0xec17e4ab78942 0x26ae01c89aa9573))))) (q (q (q (q (w 0x105255dc56b0ba1 0x14e40ba4abd81ca 0x14b255fc04703aa 0x1ef2560c58305a6) (w 0xfc2561c7b50a9a 0x264c40e4ac587a6 0x15b40a885189327 0x2b262a987be958f)) (q (w 0x14f2565c51507e1 0x1462566c53b047e 0x144428b4acf8a22 0x2b4e16083f295a3) (w 0x5cc4c04ad5886e 0x17e42888acc95af 0x2b6e2c3865295b3 0x2b7606a80d70d49))) (q (q (w 0x2b7e388833313a6 0xb441b5c36b06e1 0xac41f543718b0e 0x24ae218892a95c3) (w 0x21c2571c43115a5 0x7340ba4ae5883a 0x2ba61dc85d095cf 0x2bae23884bb09e1)) (q (w 0xaba576c47f11e9 0x1422577c26f1446 0x2bce2128af18772 0x2b6257ac5110be9) (w 0x130423e4af78afe 0x2be621a83ec88fb 0x2bee1dc84250a01 0x141a57ec2c307e5)))) (q (q (q (w 0x2c063428aff877e 0x1684581c2e90a75 0x16543344b058bfe 0x21c41d4b078bfe) (w 0x134c1d285029613 0x28de3028a369617 0x2c362cd84d70cdd 0x215a587c1bb02ad)) (q (w 0xbb419348578c0a 0x2c4e25786489623 0x3f258ac5111171 0x105a00cc11f0032) (w 0x105258bc41506f2 0x270258cc5fb0842 0xd4c1f74b1b8866 0x7ac1564b1d87da))) (q (q (w 0x2c862bf852c963f 0x2c8e2fb867d0c1d 0x2c9620880450829 0x183a17ac2f50825) (w 0x2c9e2fd84270d0e 0x1462594c5690a31 0x17943074b2b843e 0x2a343364b1b9636)) (q (w 0xb0428b4b2d8cd2 0x2cc61d3832a965f 0x191a43ec2ef10f9 0x17ac5924b338bd6) (w 0x128c5714b358bc2 0x2ce61d78502966f 0xfb259dc581138d 0x15a45394b3d87aa)))))) (q (q (q (q (q (w 0x2cfe0e785cc94e7 0xbd626980e305e9 0x228a5a0c1bf0af9 0x144428d4b4387aa) (w 0x22462678890968b 0x11ae268862308d5 0xd441f585eb0c85 0x9bc4884b47869a)) (q (w 0x7c41cd85bc9223 0x2d2e1eb8b249693 0x16f25a6c5f915e9 0xf6442b4b4f83da) (w 0x2d46142886c90af 0x2d4e30e82851351 0x17225aac2c115a1 0x4a41554b578b3e))) (q (q (w 0x2d6e17e841096b3 0x21c2569c43915a5 0xa4411848718846 0x2d7e1eb841496bb) (w 0x145a5b0c5ef0a2d 0x2d8e2f7851b161e 0x16fa5b2c3b90655 0x2da63248b678aba)) (q (w 0x21b25b5c2910551 0x18241184b6d8d0a 0x15a433b864296df 0x12841f54b718c3a) (w 0x128433c884096e7 0x228630488a096eb 0x5925bbc4b90a05 0x6e40ab4b798dae)))) (q (q (q (w 0x105417c8a9096f7 0x45a548c6050826 0x17225bec4a7010a 0x192c13f859903ea) (w 0xdec01d830096ff 0x14ea5c0c3210656 0x113c1994b838bfe 0x181c4704b858692)) (q (w 0x16542ff854291c3 0x2e26219860e970f 0x23f628b81b711f9 0x21b432185e90a32) (w 0x58a5c5c6810ad2 0x2e3629685310392 0xc3a5c7c5110e69 0x157c1c8862f068a))) (q (q (w 0x2b062a48ac09723 0x29a25c9c12f0ed9 0x1a92534c19f04fe 0x25125cac0b70196) (w 0xf5c4484b9788f6 0xebc19d4891892a 0x154c40543a5874a 0x221c55943af8a9a)) (q (w 0x6f4127819e9733 0x2a9a5cdc6470c86 0x18ca553c60107ae 0x10a42094b9d84e6) (w 0x6b431b4b9f81ca 0xb8a5d0c273043a 0x107c5424ba386c2 0x2e9626a8b9e950b))))) (q (q (q (q (w 0xffa4cac16f1329 0x5444aa485990b2 0xf4420f88a2974f 0x16542ff89649753) (w 0x157412e86489757 0x13d42df82af08da 0x2eb60f8839d0262 0x19ba5d7c347061d)) (q (w 0x194a5d8c57f0972 0x18c25d9c6130982 0x10e44514bb58aca 0x14f41bd82fa976f) (w 0x2eee16083f09773 0x2aa25dccbb90e69 0x11b44ae4bbd8b2a 0x219e21f886692bb))) (q (q (w 0x26a25dfc685106d 0xfa45684bc18cee 0x128459989c09787 0xdd42854b33886a) (w 0x2f1e1a08490978b 0x23625e4c4c111e1 0x2f2e51f83610baa 0x215a4cac6071329)) (q (w 0xefc284485781be 0x10744e04bcd8276 0x128c1f64bcf87a2 0x2d061ad8b4097a3) (w 0x2eaa58cc3d11631 0x10e45a14bab8cee 0x215e216885697a7 0x275a396c4310e59)))) (q (q (q (w 0x17e456649d78cfe 0x2d1e1a78b46959b 0x2d4a585c4251615 0x4e45be4b538cee) (w 0x2f5624c883896fb 0x280a37ec4310df9 0x180c5274a038c3a 0x27e630089f8949f)) (q (w 0xdc25ebc1e9150d 0xce42714371898e 0x178c2a144df89be 0x19d450144e38a7e) (w 0x150e24288268a7f 0xcca1b8c38906e1 0x281a413c46f08f2 0x12a45a84a038172))) (q (q (w 0x28cc2f58aca940f 0xa1425786470c96 0x2b0e4d38ac29467 0x23264c488c90ee5) (w 0x26260af804f0301 0x2bfa565c679118d 0x12744394aff8cfe 0xd5432548738c3e)) (q (w 0x2f661a9894896a3 0x3542004bdb8a32 0x2f7e16b8bdd879e 0x276a5f0c2d70a59) (w 0x276e1fe830f078a 0x18745f1c6030be9 0x15c4141864a97cb 0x2fa6015816297cf))))))) (q (q (q (q (q (q (w 0x232a5f5c0d507fd 0x1ca42654bed85ba 0xc641f64bef8dde 0x106a5f9c3f117e3) (w 0xf8a5fac60107ae 0x3325fbc485124e 0x522066c6950d5e 0x257c3d24bf98346)) (q (w 0x197432d85f497f7 0x1d6409387848cbb 0x2f165e2850497fb 0x2ffe30084d50835) (w 0x30061da84a70a0d 0x300e0e081c90b79 0x27ba56dc5d515b5 0x30162da85bd0352))) (q (q (w 0x104a0f3c12b03cd 0x104a021c043008e 0x260a603c0370076 0x194a4c1c60505da) (w 0xb8a604c619098a 0x131c35e4c0b8e16 0xeac19d4c0d898a 0x15dc3214c0f876e)) (q (w 0x304e2f783f09823 0x3056279834109e1 0x305e2fd86810c1d 0x1c8a60cc5690b95) (w 0x30765e38c1b8de2 0x14c260fc45909c1 0xb644924c2185b6 0x249640e88d906d2)))) (q (q (q (w 0x308e28881690a79 0x1c00f81090239 0x6ec0d885ca984b 0x19434a86a8984f) (w 0x24f436b81628d53 0x30ae1cb85bc9853 0x30b62b783b10b8d 0x30be1c382d1061d)) (q (w 0x105253fc12914fd 0x30c61ec860901ce 0x2d42619c5690ba1 0x1cc0054b5186a6) (w 0x6fc0de811e986b 0x38c60380fc837f 0x228607288a0980f 0x30de372871f0915))) (q (q (w 0x253e10e8013129d 0x30e626382d107f9 0x30ee0cc819d0511 0x150252fc19714bd) (w 0x10b44524c3d85f2 0x33605080cc914b 0x30fe25f84bb0e21 0x19ca620c1c50b1d)) (q (w 0xacc4654c43910e 0xb0c21c83f2988b 0x266e0ac899a988f 0xbea624c6071845) (w 0x1c3c3884c4b8076 0x262e0a0898a989b 0x19aa627c5610d79 0x16c0c14c518bfe))))) (q (q (q (q (w 0x302e3528c0a98a7 0x23a611882cf11d1 0x146262ac6070a8a 0xf3c2ef431b8636) (w 0x316638785de98af 0xf8a62dc13501f9 0x25743244c5d88da 0x97c13386e898bf)) (q (w 0x318e09782ac98c3 0x264a632c6a50e15 0x6ac157499385ae 0x185423a862e98cf) (w 0x31ae030818498d3 0x2ae620b8ab901f9 0x1af2636c0b70d31 0x86c1574c6f8b0a))) (q (q (w 0x31ce309863098e3 0x147263ac4711321 0x2c44654c778282 0x31ee101821c98f3) (w 0x31f6261858b0ca5 0x31fe35287050571 0x295a640c4c51195 0x1c641d14c838d42)) (q (w 0xc541a284f48e33 0x1443764c85871e 0x292a376c1f300ae 0x2b6c1fe4c878526) (w 0x71c6294adb86c2 0x3226030831498a7 0xaa2645c3bb0a05 0xf3c4534c8d83da)))) (q (q (q (w 0x1854227862e991f 0x13cc23889e49923 0x9943184c9389e2 0xd0c2b34c958c2e) (w 0x32662c4893c992f 0xaa264dc00d114d 0x6a42da4c9d83d2 0x24f2650c5bd193f)) (q (w 0x4bc47f46ad8d5a 0x328e23c84f491ff 0xaaa652c3410b7d 0xd042da4ca78522) (w 0x1b9a654c55f0c5e 0x2fda655c2950526 0x50c6554bf7878e 0x7ac02f82a9030a))) (q (q (w 0x32be0f58956995b 0x14ba658c5d30a5d 0x3082659c1c70396 0x4c458f4c2182be) (w 0x32d606588a6963f 0xb465bc0330305 0xd8c2de4cb985c6 0xc40664cbb86da)) (q (w 0x3361e3882307fa 0x436156810d0551 0x208c65ec3670801 0x330633c89e2997f) (w 0x71c12281ab0dcd 0xabc0c181850d42 0x3bc07880d7055a 0x3cc63381489987)))))) (q (q (q (q (q (w 0xf8a633c18302fe 0x16dc1a18b850d26 0x1b3c633852b10aa 0x32ec16f86a10d4a) (w 0xf1c66188230802 0x33160f680b30182 0x2b7435282df0801 0xadc2278a66998f)) (q (w 0xaa2664c7050666 0x332e3708249048e 0x1c4415580ef197d 0x98c2ef84750492) (w 0x229c3738617144a 0x2cc06083c70d42 0x33361b48998997f 0x123a667c4c707fa))) (q (q (w 0x5fa668c6f10e46 0x13c65b4cd3838e 0x32de56e86a50802 0x1d1c49e8c411495) (w 0x335e23a8a5499ab 0x13c41b0846f0e21 0xf1c27983fd182a 0x92612486e099b3)) (q (w 0x6040c281c102c9 0x125c253833a8dc3 0x3376019818099b7 0x337e06b804f0802) (w 0x338632486110ca5 0x2054503c685140d 0x21843d34ce39012 0x2ed2671c78519c6)))) (q (q (q (w 0x339639c8bb58c2e 0x339e23a86e50d7a 0x592674c6170c61 0x2fe40a481830326) (w 0x295c6614ceb8dc2 0x35406b86a1146a 0x6ac14b82a699db 0x2fe40a481950326)) (q (w 0x338c25487a6854f 0x18ca671c785050a 0x32fc1318617090a 0x78c52b8ce30f5e) (w 0x6040c2815d0a52 0x33646628ced054e 0x1bdc3678ceb05ae 0x1a5c35088a70daa))) (q (q (w 0x2f406080ef01e2 0x208c06b80d50426 0xcca65fc3c707fa 0x2b743498a3d06c6) (w 0x177a66cc3fb01aa 0x149e1238a4b0a4e 0x295c0f182631769 0x30fc2478cc51986)) (q (w 0x1c7c3a088a7017a 0x1a843678ceb0d2a 0x30405986970daa 0xc44227821301ae) (w 0x123e1fd80f107c2 0xa4c30d85270555 0x330c5fc8a570302 0xcb423c85278996))))) (q (q (q (q (w 0x3bc65f844f091e 0x1b3c67583c70e52 0x2cc34b86d50d42 0x84c06b80c101e2) (w 0x7ac0f683a2891f 0x131451e82a7030a 0x336461f86930662 0x1c6c37b88a707f6)) (q (w 0x35c34b86a10d9e 0x3bc29342a78426 0x1a843678ceb0e52 0x35c07886970daa) (w 0xcbc19f84f50426 0x123c1f182a7065a 0x2cc0608cbf078e 0x337a153c0f101de))) (q (q (w 0x1b4465b86a517f2 0x186c2958654891f 0x2fe452b82a30302 0x193c15445278d9e) (w 0x14a40a485df0356 0x149c0c181851996 0xd9c3508c0b0d9e 0x7b43668cd48a4f)) (q (w 0x68c0ee8bf90546 0x149c16f8cdf1972 0x1c2c200836701ea 0x91c2ef4527891e) (w 0x186c52582ab0a4a 0x1c2e0f18a571956 0x332c32785290bbd 0x1b3c38582ad18ce)))) (q (q (q (w 0x13c07986a11816 0x1cbc26585278a4e 0x123c19983411912 0xd9c10980c10166) (w 0x113c1e382a70802 0xd9c41383e1197e 0xa9c2478cbf0802 0xf1c10980c10166)) (q (w 0xa1430e879a8a53 0x33aa327c86d106e 0x1a5c35086d50d9e 0x332403082d705b2) (w 0x149a385c4cb065e 0xd9c26283330566 0x304059848f0802 0x10041b3870b078e))) (q (q (w 0x304059848f0e5e 0x84c1538cbf078e 0x149e1e3852907c6 0x13d4030833f056d) (w 0x1c14293812f01ea 0x30405982a7091e 0xf1c29483e30426 0x6045fc8182854f)) (q (w 0x149e0d58184891f 0xa9e49882a70f39 0xcea294c3b90641 0x1a8c06c470b89a2) (w 0x71c0a4817e8d47 0x2ed61318ce88e5f 0x2fe615a82d11195 0x15025bccb791279))))))))) (q (q (q (q (q (q (q (q (w 0x31c34c4c6782e6 0x340098184818f 0x32dc3518a56996f 0x28d434c80310142) (w 0xff401880a1054e 0x1732351c823078e 0x8c43338887037e 0xefc09c8aff0cfe)) (q (w 0x1d543be82090c06 0x8d43bc87830ed6 0x76c0f581ed02b2 0x340098cb70302) (w 0x208c069846d019a 0xff401880a1018e 0x1d6265cc823078e 0x1a8c65c4cbf8276))) (q (q (w 0x1a62351c213054e 0x2841fe8cb98062 0xf1c35183e3002a 0x1db2351c2a71046) (w 0x32c6364cc3854e 0x1a8e351879e998b 0x195c1b486190665 0x6a40c24cc98cb2)) (q (w 0xff40188c6c9997 0x31b60658823078e 0xc41538cc50d45 0x1a8e41183c707fa) (w 0x1b82294c43f0a51 0x191a66ac30705ae 0x2840634cd98c22 0x1b6440f86e0818f)))) (q (q (q (w 0x36435b86bb0dde 0x4c1f189f108f2 0x31c066800d002a 0x2841e383fd0062) (w 0x31b435182a71046 0x7242dc40c7854e 0x2e0a066c1df0306 0x219a2dcc5950a22)) (q (w 0x180c11846a3826e 0x7940ef893c8d6f 0x219e1a485668db3 0x31b624284750e21) (w 0x337e3ee84a90f15 0x31ea671c5690a3d 0x28434c4c7b84ca 0xccc36e816499d7))) (q (q (w 0xc520b2c2d105ae 0x190428e46dd82f2 0x1ebc25487848c83 0x33be1a3863699db) (w 0x15dc301888713c5 0x1eaa678c61d0c86 0x11b46788cf38cee 0xb645fc4cf58972)) (q (w 0x93c4374bf98566 0x6dc2f189c9118e 0x26a42b48ce30a2e 0x12e467bc6770c3a) (w 0x33d41f187ab0562 0x10fc5784cf5878e 0x31c67a87ae95e3 0x33e61d48a6a99eb))))) (q (q (q (q (w 0x4dc6008507156a 0x202255ac4a90d0a 0x1e6c2b48ab517f6 0x33d43c1881b102a) (w 0x12e415383f50192 0x12a4351481b818e 0x2ad60168cdc8d47 0x100401780290301)) (q (w 0x32b41d14ab5956a 0x14c55a83130436 0x23945ca871b17f2 0xf1c199870d0dde) (w 0x4ca1d1c0b70196 0x32ac15482ab03d6 0x141a5fcc1430436 0x337c600c83719f2))) (q (q (w 0x1e12578c68515e2 0x1db43d38af1026e 0xe8c19e82b315e3 0x32fc60043a38192) (w 0x26c45784c018d0a 0x31c25c82a71802 0x1e9c1e383e308da 0x334419e83410eda)) (q (w 0x32425c83a307c6 0x31c26084c5098e 0x1eac1e382a71036 0xd1c2df43a38f5e) (w 0x33441a48ca49037 0x19b412e8b6a95e3 0x1ec430e88610c06 0x30063d38ced03da)))) (q (q (q (w 0x1ec200fc01f16f5 0x12e460087a70cf2 0x113c5784b7b8192 0x2dec3d74af19976) (w 0x279440d833296f7 0x16fc1a389ee9037 0x50c10d82af09d6 0x32ec40d8b95156a)) (q (w 0x206e25d83c703da 0x2e54157821b1569 0x206c1f1882709d2 0x206e1e381ed1976) (w 0xd1c4f782670551 0x32ec5a785bf0ca2 0x2fe455a4c0183da 0xccc38686c7172a))) (q (q (w 0xf8c2628c01067e 0x32440d8af116f6 0xa9c1e381ed1976 0x31421d1c3a3018e) (w 0x32ec2b246c78b2a 0x574299481b8666 0x1a6466a840095e3 0xf8431a83470d26)) (q (w 0x1a5c36a82170bae 0x32c1e38219156a 0x1a6465e4217816e 0xf1c55a88a718da) (w 0xf8c31ac0b70196 0x85e1e38219042e 0x2e8431b83471035 0x9ac5128a5719ae)))))) (q (q (q (q (q (w 0x165429e46938e86 0x1a4a40dc5ff0a22 0x2dc0658b950d42 0x18da349c3e1042e) (w 0x177c30b86d90aca 0x1c0c380850f0e82 0x60c29982b70dfe 0x1004014802f0626)) (q (w 0x2fbc1b3836306da 0x86c0a183e10196 0x335c67783c7156a 0x1a4c55a821b1156) (w 0xe8c1e3821707c2 0x159215bc2a7018e 0xb6402987411216 0x18dc1a388e50e1a))) (q (q (w 0x86c15b84bf0976 0xf843498ab50286 0xa9c06383a30196 0x36420042b7878e) (w 0xc19986bb06ce 0x2dc06583c7172a 0xb6402983108007 0x7740f68ce68d27)) (q (w 0x32ac2654ab5890a 0x1bbc3948ab50552 0x1214227847b0e1a 0x4cc14b82aa8997) (w 0x1b9c0cb86c50df2 0x1594387873c8267 0x4cc30b8ce90bbe 0x60c29981eb03ba)))) (q (q (q (w 0x10045a78029005e 0xd9c1b1836d098e 0x121423d83c70996 0x18d40a1821b0006) (w 0xadc1f1844f090a 0x32406382a7042e 0x145a001c3c70746 0x8d43b640c78bd2)) (q (w 0xc15381338f3e 0x65e2bb81568007 0x31da10bc1ed0b7d 0x125419d42a78aba) (w 0x7142c942b7894a 0xa1d1c5b50b7e 0x6ac4fb400382ee 0x164c0ef85be894b))) (q (q (w 0x1e45b244cb8b6a 0x52c2b6851e8c6b 0x180c44389c88d8b 0x1ca65138b8c8df3) (w 0x18da4fbc0810049 0x175c10e4ab584d6 0x8d41198cc296cb 0x175c48d821c96f7)) (q (w 0x1b9a48dc55d0c66 0x1f325fcc25f04ce 0x18ca600c7790186 0x1e448b4c5196ca) (w 0x10fc31a4917887e 0x1df406187d08c6b 0x1dac064877098db 0x22243c249199232))))) (q (q (q (q (w 0x31de11c879c9113 0x2d12652c27f109d 0x19e46524cad829a 0x7d40fd819e994b) (w 0x25941bf84dc997b 0x74446a496593c6 0xec461686450ba2 0x4c448a49e38ade)) (q (w 0x30b65b887aa922b 0x6dc3254cbf88da 0x135c26888ee9987 0x33462c285bc91df) (w 0x305456e83610665 0x3bc06084f313ea 0x96c0cf4cd58982 0x311615a8c4499bb))) (q (q (w 0x337e05980c10d49 0xc42673c5890ca9 0x33a616c84010052 0x308a5bdcb7b0f3d) (w 0x308e3038b8f131a 0x8725bdc91f16f5 0x16cc1544ced835a 0x18c412c8cab0caa)) (q (w 0x271a677c61304d6 0x31041544cf59956 0x8e45bd4c418caa 0x33e61d4850696f7) (w 0xe0018b7b0f39 0x16da5bdca150551 0x32c4664cfb8b12 0x15a406348cd816e)))) (q (q (q (w 0x1b5c38840c7906e 0x33f61a0830e8daf 0x1db267fc2330f3d 0x2f43c14d01817a) (w 0x33541fe4d038f36 0x1e12411c3c71046 0x19d44274cd59a02 0x34060a58954909f)) (q (w 0x24ea2ccc5990a79 0xefc285493b8262 0x19e442f4d058d0a 0x265e2c089969a0f) (w 0xb32684c577033d 0x24d428c4d0b86a6 0x34364538c3e926b 0x313a687c4c11041))) (q (q (w 0xb344694c4f8abe 0x15ac15e851e9a23 0x34562888b289a27 0x345e1ac84590969) (w 0x33ea5bdc29516f5 0xdcc1804cfb83c2 0x138a68cc3270656 0x168417d4d1b8afe)) (q (w 0x1cae453872a9a3b 0x347e188802b0a61 0x348624284750d79 0x348e2cd856d0b99) (w 0x2fb2692c3b50a15 0xb3c68d4bed85be 0x349e1ce85bc9a37 0xcea652c4a91949))))))) (q (q (q (q (q (q (w 0x187c694c3a9076a 0x191a39dcbbf0e76 0x65c28d4d2b84fe 0x55428d41978a2e) (w 0x33643294d2d858a 0x34be4e687b499b3 0x34c63d585550f39 0x2052699c0c90f25)) (q (w 0x14f269ac7c50aaa 0x15543be4d378b46 0x53468a4d398ede 0x345e68b885e9a77) (w 0x34f63de85551015 0x34fe162814f1689 0x26a423685e9119d 0x217a467c56910da))) (q (q (w 0x174c4bf4d418aea 0x35161dc8c329a87 0x17fc0cf81671a6d 0x237615e88dc9a6f) (w 0x17226a3c571033d 0x296a6a4c5710366 0x181c3248a690bd2 0x2c0e2cb8b029a97)) (q (w 0x2e626a6c1cd0b91 0x353e13f82870b3a 0x17426a6c1d51a99 0xc6c28c831f0362) (w 0x2f6c2888ad1063f 0x2f6e2888ad111e6 0x146218fc31f0a2d 0x19226a8c31b0362)))) (q (q (q (w 0x218224ec61f093a 0x296c0cf4d538952 0x25226aac5e90c42 0x17a428b851916a2) (w 0x25262b486811352 0x13ca5a8c5a31731 0x18846844d57871a 0x356611e876c9a13)) (q (w 0x1c2c2824d5b8186 0xc446c4d5d978a 0x190c2f4831a9abf 0x358e2a589b89ac3) (w 0x30c1e38cc507fd 0x357c1ff4cc58982 0x331626083c7198a 0x27ba435c86b0439))) (q (q (w 0x356c3cf4d5f8686 0x359e02780f49acb 0x2d3a6b4c4c11045 0xe5c2ab8ad90afe) (w 0x35b60298c449ad7 0x192a6b7c1390139 0x342613f86471a12 0x25526b8c2cd032d)) (q (w 0x242a661c5771986 0x155c6154d7380a6 0x35de0f08bf89aeb 0x31ba6bcc5a31329) (w 0x2141ae4c6f8b06 0x15d415e84b10766 0xece0a1821c86bb 0xf726bdc4650211))))) (q (q (q (q (w 0x96c233c0ab08ce 0x60a12dc20f11c2 0x19c0054d7d80a6 0x260e21289829aff) (w 0x22825fac4d917e9 0x1a1435148a18846 0x35163428d448d47 0x26e252dc60714b5)) (q (w 0x180c62149b98a8e 0x353e33b8d4e9887 0x2b6a0b2c2d902c9 0x4a41574adb86c6) (w 0x15a459589a89b03 0x361615e833a9b07 0xe44465c0591195 0x36266af85bc9b0f))) (q (q (w 0x202a6c5c1ed0f55 0x351a6c6c5570aa2 0x9fc323864b0c42 0x363e17583249a8f) (w 0x171a15bc2b716e1 0x17b41184b819702 0x17a45d34d918bc2 0x235453989a9033e)) (q (w 0x302a539c5c703a2 0xc426c9c5870b02 0x361e2ab830f1b0e 0x3512490c9210b25) (w 0x4bc3b54a7394e6 0x8dc6b24d458252 0x12c1924d658f5a 0x35e40cf4d9581ea)))) (q (q (q (w 0x365e443851104b6 0x12d40e784590cdd 0x20dc2b489e30b92 0x26a446a859d16a6) (w 0x3f20e7c6770c3a 0x168455444b580de 0x259c3eb45c98a22 0x278e69987ce92cf)) (q (w 0x14d2699c68111e5 0x14d634c802f05be 0x340a34cc5f710a5 0x237410f833b093a) (w 0x15a42888acf1606 0x1f9c2a7880f0c0e 0x182c12180030f8a 0x25746a548539aca))) (q (q (w 0x15a428881510a2e 0x25761428a19078e 0x340e3dd854f1005 0x208c3b7854f0ef5) (w 0xc4ae8d030982 0x355462f48239aca 0x2b3c5d38517043e 0x25762b486070a22)) (q (w 0x11f43c3854f0f25 0xf1c411895d1a06 0x3594001860b0486 0x2eac0e78ac288fb) (w 0x214a0e7ca5d110e 0x90c00181cf08fa 0x73e1ef8d650c16 0x11f62a3854f0f7d)))))) (q (q (q (q (q (w 0x18746bc88d51b2d 0x34f42888ba71a6a 0x1554402482388fa 0x34e44118d690f76) (w 0xc1ef83f5039e 0x73e6b2860b0486 0x1564561895d0f7d 0xf1c0e783030aa6)) (q (w 0x359430582430006 0x2e9c6aa8d82839f 0x203a411c6070a22 0x29ca429c7c50a9e) (w 0x15a44118ac30772 0x182c12180030d0a 0x34ba0e7c1cf1aca 0x34c2411c9cd1592))) (q (q (w 0x73e6b28003039e 0x221c2b88d490c89 0x187433b8bab0b2a 0xcec24e896692bb) (w 0x15643f38b0311ba 0xc18d81b70f8a 0x15a456785111aca 0x33841b4896c92cf)) (q (w 0x18441e384c111b2 0x222408f4a738c92 0x29cc3e680c90f22 0xf8c467846d0d0a) (w 0x6840db81b912ce 0x8d4303895d0636 0x14842d781cf078e 0x144428b82b1159e)))) (q (q (q (w 0x2c0c19d47cd8ad2 0x102618b8408919f 0x21e443dc0c910f5 0x26a46a789e30a9e) (w 0xc3e6861d0cee 0x259e0e782351aca 0x331468186a313c5 0x35940018ac30f9e)) (q (w 0x1eec351887a9353 0x26a42a78879198a 0x73c11a896710a6 0x359400187cd1586) (w 0x1f366988002839f 0x16620e7cd65039e 0x23f456748798bc2 0x15cc69b487b8a22))) (q (q (w 0xa4432c4573997a 0x138c2f8857f0462 0xffc16780d30a82 0x23f6260860711b2) (w 0x130446c8cb907fd 0x15a42548b7e92cf 0x148c1fe49a98d0a 0x2354500819e93c7)) (q (w 0x1f442a387ce9403 0x24cc11c81ce94e7 0x65412f894e9593 0x2eae2a387aa96ff) (w 0x73e0e782331591 0x2b263f085470fbd 0xab2307c4370c1d 0x11441fe4c5f9956))))) (q (q (q (q (w 0x1146384870d1746 0xc7a5d1c0d707fd 0x144469986810ad2 0x145c31f8ad49973) (w 0x1e8a56ac2c10c1e 0x2f0c2234cc5839e 0x2f0e69985691716 0x2e2c5e18b8917b5)) (q (w 0x2f0e2fc86810ad2 0x2f6e1608431156d 0x340e2b4887b16d9 0x2102697c3d510e9) (w 0x23623a9c61d0ea6 0x2f2c2794d39879a 0x352e10082309a93 0x13042018d9310b1))) (q (q (w 0x15742d88ce09acb 0xaac6bb82ac8b63 0x14726bbccab1ad3 0x2b7a6c1c575058e) (w 0x181c5dc4d93870e 0x30ec6114bb982d2 0x1e445e4879a9847 0x32aa61dc46d095e)) (q (w 0x179c4744d9783d2 0x194c148857f09c6 0x130447e85d51052 0x12a43c645e78c0e) (w 0x1d4c5a848e98942 0x23f62508679194a 0x3296130826d0dcd 0x365e1558d97055d)))) (q (q (q (w 0x35dc6cb819317f1 0x1cea6ccc6a11aef 0xe2c228473b9352 0x8c24d4c4c11aee) (w 0x179a6cdc887041e 0xa945b44d9d82d2 0xeec1954b6984ba 0x23ca6cfc4310582)) (q (w 0x229a6d0c6830866 0x12bc6954da380b2 0x15041b9833a9a57 0x187c1f88167058e) (w 0x14442f085eb0c42 0x369e2a985b49b4b 0x1eac6d3857f1891 0x3694321855d0f5a))) (q (q (w 0x14446618507070a 0xdec19d4da58942 0x59c16385410a7a 0x17ac310861f07e2) (w 0x1eaa0b3c5110bc2 0x308c09c82af12b2 0x4840b3864704ba 0x19342888cc31b4a)) (q (w 0x128425c873b0942 0x128457187a082cf 0x59e3d38167058f 0x17b43088a6f18a9) (w 0x7c4157473b8bd2 0x1844523873a92b3 0xb3c2bf885a8e77 0x59c42dcb8f1892)))))))) (q (q (q (q (q (q (q (w 0x291e4dd879c82cf 0x612537c1391601 0x59c1214b0183d6 0x59e6ce81cf0f46) (w 0xaaa611c16f1a11 0x59c1214c55825e 0xb3c609873482cf 0x330e18a83130562)) (q (w 0x2ee418882b11825 0xccc352802705b2 0x330e1fa8cc30722 0x2fc06b80ef1b31) (w 0x2ec3c24da58162 0x274c1b48a489b53 0x36624e9c40310b2 0x154c66180f300a2))) (q (q (w 0x292605880bf0f42 0x21d417885ef0e69 0x1eac52484310dfa 0x2ec47484c5098e) (w 0x1a3c42d8da9039e 0x90c3d681670c9a 0x1a143d346fd998a 0x24920b3c1670dfa)) (q (w 0xf34604888d052a 0x1bf6260838715be 0x59e0b38d9d0485 0x359a39ac33f0621) (w 0x35c54e485b81ae 0x59e0b3879e924b 0x59a524c61f177d 0x31c40c24a9d8476)))) (q (q (q (w 0x17bc4d0840098e3 0x36843d349a1878a 0x2f0a6b3c1671987 0x21625e1cd33086e) (w 0x1eaa42cc4c115ee 0x359c0b388591b4a 0x2a740b383f51786 0x9b462f4167998a)) (q (w 0x1e7a42ccd9703da 0xa4c52b416782ce 0x1ec254ec2af0556 0x59c3c287a711fa) (w 0x23f60e787a30176 0x12bc3a98b511a55 0x59c3d84af78c3a 0x2f0e6a7888096a3))) (q (q (w 0x23d43a28b850745 0x3cc34b86a507fe 0x27846178ce901e2 0x21d41f983c50562) (w 0xc0c2a983970896 0x139405880bf07ea 0x36a429087ab095e 0xe8e3d6816711fa)) (q (w 0x1a8410d8cd317f1 0x7b40278c63055e 0x317e2578bba970b 0x26862ff87a11342) (w 0x17bc35b86610a79 0x34c3d08c5f0be6 0x268457b81690bfe 0x34c45c249a182d2))))) (q (q (q (q (w 0x2fc09780f50f3a 0x7b46384b858162 0x3c4077879d1a62 0xe8c4d087ab170a) (w 0x1eb45a888fd1b52 0x1e121d1c1cf0f46 0x59c3d8867715ee 0x73c3d183a30176)) (q (w 0xcd419b84dc82cf 0x2b642d18d2a8747 0x1e143d3861d0cea 0x59c05d8da116a2) (w 0x145a0b3c1cf0f46 0x17bc46e44dd9826 0x59e0b3879e91fb 0x2686010801d012d))) (q (q (w 0x2bde10e81431279 0x13145a8c3cd07fd 0x1a5435780ce970b 0x16f42b18c988d5f) (w 0x1c4436c83910b7e 0x59e0b3876c8db3 0x87262fcceb1ac9 0xbc4834c998bba)) (q (w 0x241e16c80530806 0x1abc67583cf07fd 0x33162ab8cb68d5f 0x241c35782691b01) (w 0x241e0f68cc50982 0x142c2ae8385042d 0x7b43ce4cc58c86 0x227c1bf850299a7)))) (q (q (q (w 0xec18a8545070a 0x3840b980fd0096 0x10d41f982b10c0e 0x34ae010883a99d3) (w 0x35964118ce90015 0x34ac11c85ef0606 0xf541e98785026e 0x128421a83f307da)) (q (w 0x1f042ab8ce89acf 0x8e42f78d670016 0xf4c3c281371a56 0x10d41f983ed07aa) (w 0x35944084d678942 0x4dc11c8d2b1ace 0x17bc1f983030f0a 0x12841f683d307aa))) (q (q (w 0x7c43ad4d65886a 0x291c4ab475b83da 0x22724abc1210276 0xfcc411895719d2) (w 0x17bc1ea823907a6 0x8c244ec303086a 0x374005817316d6 0x20443e081ed0c0e)) (q (w 0x9a411c889d0596 0xfcc2f983d51aca 0x1e9c250843507da 0xe0419d489d82ce) (w 0xaec0b985450092 0x1e2c005806b05e2 0x181c4d540498c0e 0x12409b80fd0016)))))) (q (q (q (q (q (w 0xf4c1ea85ef156e 0x222c3c540499382 0x12840248c47003a 0x311c3d04049956e) (w 0x124070c0e10016 0x21444e083d50942 0x1260b381cf113a 0x8c41488cd30219)) (q (w 0x17cc303800b02e6 0x255c07e410d87aa 0x4343d549ab803a 0x59c07082391356) (w 0x27041ea8ab70942 0x73c44e88510092 0x1263cf87a702ce 0x59c25082391a05))) (q (q (w 0x12666187a70092 0x12bc3238c230e75 0x317a070c4c10f0a 0x8144838cb70056) (w 0x155410e818502fe 0x2d84451402b83da 0xfaa086c5690582 0x259239dc49907a6)) (q (w 0x21ea428c60317aa 0x17641fe489d8ad2 0x1da41d685cc92cb 0x15c40d985cc9357) (w 0x227a523c3750367 0x31e41b80c70c3e 0x165c1f48839113d 0x34cc2b48ad915a2)))) (q (q (q (w 0x2e6452388c69073 0x2c1a523c59b0c06 0x2d5c0cf4ad989a2 0x17a43108d01197a) (w 0x128441b80c70ad2 0x217621c885c818f 0x15125abc0bb0fad 0x5c62d2817105ee)) (q (w 0x2caa1d7c3af1591 0x20dc4368b8b0bd2 0x10cc58d4ac98ad2 0x1f842a587de9637) (w 0x2f9c5004b2b9b1a 0x2d8624084f49403 0x7741564b6b871e 0x186440e896c9717))) (q (q (w 0x17c5804bd5879a 0xabc6598ca49603 0x1c3450d81eb163e 0x32dc3574be78252) (w 0x1af413681e69847 0x27cc5e581e79436 0x130451a84f3182a 0x2e2e14a8b8a98bf)) (q (w 0xa4406981591b21 0x1ed432b88311326 0xfd43bf88d70f7a 0x326265ecac30c22) (w 0x2fec4c9881d02f2 0x203c3f382d70622 0x76c2e6417987ea 0x264e27982af070a))))) (q (q (q (q (w 0x1d6264cc3ad0eb1 0x17341448d0903ee 0x264c0988c990366 0x5e426086530afe) (w 0xb0444f8ac3197a 0x84c44e83f10562 0x15a45b885af0c56 0x187c31086110bd6)) (q (w 0x5e6436825d106e 0xabc0ed81eb1355 0x4a41f8889f0b3e 0x1dfc3eb8a010c9e) (w 0x2dc42b485af0c56 0x97441b861f0bd6 0x5e43cf41b390da 0x1886094878483ef))) (q (q (w 0x1304329857f1326 0x5e40d981f71466 0x20dc436861104ba 0x166c3d841798ad2) (w 0x76c1c285cd0676 0x4a412e82af09ea 0x12ac24c8569149a 0x1ec20d9c17908da)) (q (w 0x6ce2b481b310be 0x6cc260862109e1 0x1e9c0bc84af08da 0x1dac093875482f3) (w 0x6ce4db8322824f 0x1af40fbc1cb0b6d 0x27cc386449993de 0x12922e6cc1510b2)))) (q (q (q (w 0x26a422886f30db6 0x5e43d544518062 0x18863088a3a894b 0x193e4bf85d51039) (w 0x1c743868bd50741 0x13cc60a8cab1796 0xabc0f181eb0556 0x2f2c38646db8982)) (q (w 0x32ac2798c1513e6 0x130415782ab03c6 0x9744f5879c8de7 0x15fc5594755894a) (w 0x1dfe420855d0b6e 0xa4452681ed0f62 0x4a40f685550552 0x28cc3c2484184ba))) (q (q (w 0x26e464b85bc90b3 0x2c543d0486d8b02 0x1d0c43689070f52 0xac0a081430dd2) (w 0x130451a81cf0c56 0x15541548841052a 0x1d54097879d03da 0x21643cf825d094a)) (q (w 0x13c2015c7550252 0x157423685b71762 0x1d5630e885f0c8e 0x1ec2420c1cb14bd) (w 0x7b415682910eaa 0x191c30e87b08eab 0x1e743aa8129149a 0x212a3aac4a50056))))))) (q (q (q (q (q (q (w 0x34f43238511160a 0x34d423e88230c3a 0x5e601581790eaa 0xf341ff845107f9) (w 0x16c42e68c1d1372 0x3054279846d0716 0x27ac5c5891309e2 0x28d40f681cf0c56)) (q (w 0x1ea2228c4c10aaa 0x130466c858101c2 0x4a452684510252 0x12940bc879d08a2) (w 0x26e2015c7a70056 0x3582070c97f0c42 0x2b7a0bcc9b90aba 0x285c63144518172))) (q (q (w 0x2f2c2288c5f052a 0x235c4f98c1509e6 0xfd42d786770f8a 0xe4c5b044a58252) (w 0x2fe405f86a08b63 0xffc06a888d052a 0x306c24845cd879a 0x2e2c4f98a648c43)) (q (w 0x13043798d4904da 0x9a436d46f38252 0xa540f347558252 0x286c0f582ad0526) (w 0x4bc26089f309e6 0x21662608d4883cf 0x207465b81e312d9 0x4bc27988590dfa)))) (q (q (q (w 0x1bf626083ff01aa 0x35c09785cd0db5 0x241e26083cd07fe 0x264e13681e3055d) (w 0x26a626081291829 0x3544670857f0b95 0x22762b48511113a 0x163e32981cb0b1d)) (q (w 0x6ca4d5c5d51052 0xfac00583c500d6 0xc3c02c82b88367 0x27ba485c3971216) (w 0xb5c26585930326 0x1bbc37f87451216 0x132e1cb8c050dca 0x2bc0278cc71815))) (q (q (w 0x2e456e840101ea 0xc924dbc3331217 0xb0458a814113fe 0x145c31f8ad293e7) (w 0x208c69e82c10a22 0x614158891c93ff 0x7bc02f89b10b7e 0xb5c1fc89d283df)) (q (w 0x72c18a89db00b2 0xac441485d50ca6 0xc421fcc3c507e2 0x207416b83c515c2) (w 0x10e425783f29053 0x24763f3879b0582 0x2b3a4d8c15d0b21 0x244c61649d38282))))) (q (q (q (q (w 0x1764394840293b7 0x1ec2500c81d05ae 0x2dac4ed879d0de6 0x1e7426587aa93b7) (w 0x2dac0e7862b16e2 0x276c25d84bf0982 0x132e1fa89db17f6 0x13c41cb8cf317f5)) (q (w 0xfd4265846d09ea 0x13c2265c4e50056 0x7da4edc4bb08e6 0x98437481f793de) (w 0x27941c582ad04da 0x305427981ed13d6 0x1bcc33b87e684c3 0x18ac60a82610fc2))) (q (q (w 0x132c3d04a3b93b6 0xe1462381b28997 0xb0427884f308da 0xaa0d9cbd30872) (w 0x1a3a559c4e519e6 0x3292570c439021a 0x1c34156826d03ee 0x7de3ce81ed13d6)) (q (w 0x12fc5708ab30b62 0x18ac4ed84cb0366 0x9b6272802b0c16 0x1f143de82351139) (w 0x78c29382ae8997 0xc2c26587b112da 0xf3422983fd103a 0x73c3158387183a)))) (q (q (q (w 0xac305868f04da 0x13c42368c1509ca 0x177a265c4f3070a 0x14ac292817f042a) (w 0x227436d87df053e 0x302411a83fd0f8e 0x30741e68453111a 0x132c3da891d10b2)) (q (w 0x13cc60a846d070a 0x9b40e7862b09e2 0xac3058ab30d1e 0xfd45598bfb09ca) (w 0x132e48987a0842b 0x85c3ce4525842a 0xe5c27a86210692 0x12ec3d081cf0c56))) (q (q (w 0x9b410a8525097e 0x8545268ad2842b 0xe1c228421584da 0x1dba136c7e10efa) (w 0x364c51d4451894a 0x114437987830172 0x13cc4ed826d0cee 0x28ac5f3426d982a)) (q (w 0x1bcc2868511101e 0x19dc2b484510a2e 0x9b418182c10f56 0x139401584f3182a) (w 0x3d2136c9db042a 0x18405c833315ba 0x1f9c3c1852596d6 0x13044ed867708a2)))))) (q (q (q (q (q (w 0x14943be4527897e 0x276c29387e10f7e 0x323c61f4525897e 0x149e05c84bf136e) (w 0x14b4298874d1361 0x1b6e1e783f70d4a 0x1bce16783fb1b29 0x1bcc29689b10a61)) (q (w 0xe1436d890b0e9a 0x2624293848109ea 0x2e42868511101e 0x11443c185170282) (w 0x276c33b856919c6 0x149418184bf0982 0x9b429282c10f56 0x9b610a84e50056))) (q (q (w 0x3d4201802d1461 0x1dbc4f280b915ba 0x13c42d889db0c56 0x18ac13084f30716) (w 0x12fc0fb426193b6 0x276c13685b104c2 0x138a0fbc2150c56 0x154370426182e6)) (q (w 0x35c56e81411456 0x100c1608ce30bb2 0x1b4c3c187e707fa 0x1c9c6a4838706c2) (w 0x18ac5e386210e3e 0x15660a84f3039e 0x1dec2bf82610015 0x20746048d2f116a)))) (q (q (q (w 0xf343b987830ed6 0x305437e87b084c3 0x21d42f58b1284db 0x241c3e38451850a) (w 0x984136878b0fce 0x139430583f50896 0xb3c229856908da 0x13c402a83cd07fa)) (q (w 0x98616084dc80ab 0x11b433b856900aa 0xac3ce87ab09e2 0x1560fb821509ca) (w 0x3c0d586ad00c5 0x1dec295818302fe 0x18e167877313e6 0xa5c37b8cb70d2d))) (q (q (w 0x16dc0e5806301aa 0xffc1fe855d0062 0x97412283cd0c92 0x7b44f582ad183a) (w 0x1a3c326861d0f3a 0x16bc489839d0716 0x3054236838500aa 0x73c31584f109e6)) (q (w 0x854272802b0c16 0x29d41f9405583ee 0x1f9c03080f507f6 0x139430583f50896) (w 0x12bc13084c10f06 0x130433b85690f36 0x1bec14b40638f56 0x91424c89e50326))))) (q (q (q (q (w 0x97430e88690726 0x7b44f5868f055a 0x12ec3ce80630b5e 0x7dc02a84c1097e) (w 0xac305862b042a 0x14c34a405589ca 0xff41898011079e 0x12441688c2f0e3e)) (q (w 0xfe43d840638c42 0x5cc2f341f78cee 0x259c28b809f108a 0x1ec43d48511159e) (w 0xc5416b805903ee 0x13bc0318345061e 0x4bc09481cf0c56 0x19dc2b4879d00aa))) (q (q (w 0x61204fc4e50056 0xb5c185879313a6 0x26ac51380d883ef 0xff420185d9079e) (w 0x1e6c51a8a5703ee 0x2b3c3d441f78e96 0x28d452b81850282 0x15a416b830b0f62)) (q (w 0x1a4c6d18310842b 0xf141e783f10562 0x1c34388821507fa 0x1e7404f8387071e) (w 0x27e272802b0cee 0x73c32b82a31845 0xffc0188129025e 0x85630c83cd07fa)))) (q (q (q (w 0x1e7402a809f0f62 0x27e272802b0cee 0x1c3437886bb03ed 0x1e6c1af838f042a) (w 0x11b4257884b09de 0x1540978129013e 0xac33b85690f3a 0x43204fc7a109ca)) (q (w 0x27e3d5809f0872 0x1bec4338195052d 0x164c3a2874d0e2e 0xcc41e681cb103a) (w 0xd245b480630552 0x30ac277821708da 0x4a40e7862b072e 0x2b4c3d0406383da))) (q (q (w 0x1a3c326861d00c6 0x1394015860b0b5e 0x293402a879d013e 0x1545c980550252) (w 0xfd433b8bfa80c7 0xa1c142831a813f 0xa443398b130bc6 0x2da4154857f0aba)) (q (w 0x1eac0f68b4f042e 0x12e43c284af0f3a 0x13ac04f868f0c3a 0x182c02a812900c6) (w 0x1f1a02ac4e50056 0x15643f38755046a 0x19dc2d781b30f16 0x1e742ac84e50056)))))))))) (q (q (q (q (w 0x2d543c5406380aa 0x156403181290f26 0x15a402a879d0a9e 0x27e2ac87a080c7) (w 0x12bc56981b38f3a 0x27fa031c05500c6 0x1394015806308fa 0x12943c3406380aa)) (q (w 0x139401580630ede 0x26a442c81e683ef 0x1dcc3c587e703cf 0x1dec0f38792842b) (w 0xb0428b851110a6 0x35142ac854f042a 0x16bc031805503ee 0x15a4272802b0cee))) (q (q (w 0x112c228816683cf 0x98430583f51586 0x13942b481e7095e 0x2eea031c06300aa) (w 0x145c582863f1176 0x34f4160851111ba 0x18c23e88230d1e 0x154272802b0c16)) (q (w 0x144459787e680c7 0x15a446b88530ab2 0x18c2608d310cee 0x139401583f500aa) (w 0x1b5438a8bc68057 0x15640e8a01079a 0x351a031c8510f61 0x18c3c2829b095e)))) (q (q (w 0x8e401540638cee 0x7de21c832a83cf 0xb0421c80790655 0xc3c00882b8842b) (w 0x1c0461f40118626 0xc3c1a282618022 0x4c0a3426d89ea 0x16d41a486208027)) (w 0x52f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(8,97926828689898649003040838),(9,160531650773029),(12,544758906216522944908151144581),(15,98967322140813),(21,9335011860384760733783),(33,999917878961823879),(36,9335092949921024442455),(42,168797336046051631798424677792046188396572),(49,631425893485974133000427782172),(61,4381515518200931632743579271610500),(74,6494006103054195196039),(79,109959283810345),(99,9445872508951267549353),(102,34156139369251540314693640),(110,10268893316),(112,5192923322690312127746606352810032),(117,117657945956485),(134,1139543211373142217),(147,5756068777312087449624),(153,426008),(178,27204041017111690512547879),(179,1139537711398584407),(184,9076838540037728886919),(188,348491185024983507758495332537272617459760),(203,9335070422577039343748),(217,109962438058089),(223,1067474069577007261),(231,16979255381),(243,9335011852138423525463),(247,4169432579004969590801),(251,7859249834636835233928),(259,1842004136921817106),(266,959381083329470617),(267,508966138500743209),(287,1121523314164293729),(288,16711360564),(292,1819488887564034066),(299,1108009767241474203),(300,563017031214342189),(301,619039843447665090482360778939),(304,2109610787862593415526467190202438),(310,2109610787862593415526466988851232),(319,139100905914525),(325,1135011022027194523),(326,138551150149788),(327,1004420378071195782),(331,20605326119329652814360324171388010524),(334,1144046259566682280),(339,124257968168997),(347,1148557009375469774),(355,139103322153032),(378,8302007728900203028615),(397,1062973768954380456),(399,633898146602627617773323714728),(409,224306412503116),(427,923346238124040346),(430,1139523419156750481),(437,38387453479846891496267846),(439,968384434159108228),(440,572019280922140745),(460,3837359656632179695633),(465,123160269340877),(466,123709689569481),(471,1080990367828877417),(473,270245118056177705),(515,136903761535062),(516,954878033323925636),(518,572010484829126688),(521,999917878962077846),(524,1013428127551529110),(535,33854018585804027250196524),(541,977347095474798616),(542,1153058410315129033),(558,1144052860663341242),(563,117661972979867),(565,9408852908469007302810),(583,88255421988844984502124548),(590,1139540462795194525),(602,7969714099905612619909),(613,900782054391398432),(614,4649007398023202455628),(623,139653010940118),(625,130857387475110),(647,26106183779),(660,8892344063958369992857),(666,272377942098592401989392547844),(667,1121523314164293758),(671,1148557009912176828),(673,68725181653069),(697,42540468476325277654113990845044048041),(701,1139532216055480524),(711,906210496653181138927253831743),(716,9076883578784056729766),(728,508960089374457885),(732,140203907670214),(740,140204444541135),(742,2576106208444497967826538330267654),(775,1153058410315030729),(784,37480131907821365579317276),(794,8892344063958235553945),(797,99516876472454),(800,9335070436322008604836),(807,4685981958111276752969),(814,9482775003198496850098),(823,1153061708313116862),(824,108313439240333),(841,3837314620635906121735),(842,213856219611140),(843,216055242866692),(844,140204713124056),(845,17531379946473710038433798),(846,124259109470341),(847,213858904293420),(848,222652312633348),(849,9335137992515777699993),(850,224851335888900),(851,945855437886111891),(852,21762140573662811898560516),(855,28412966872730374540148740),(856,3252501),(857,3099287206958198734852),(858,3350805),(859,1148522370530853014),(860,3252503),(862,3320765255823988736044),(863,3350807),(864,3219739),(866,132504305901737),(867,9445881521099398504638),(869,3219749),(870,3252517),(872,3350821),(875,162184005533772),(876,8032148673972031706720393975250985),(878,31435023117832311015792677),(879,216057927548972),(881,1017930624781140102),(882,213861052039244),(883,222105241501740),(884,224854020571180),(886,18610672678221916912980718385530798089),(887,216060075294796),(889,515043812096705396166329892889),(890,3350845),(892,1153061708514443436),(893,3350847),(896,3252549),(897,3318085),(899,3187015),(900,3318087),(901,1148541615004565708),(902,222657145061452),(903,26643054691),(904,217709342736460),(905,27381252195),(908,33853465129440271045066768),(910,3318097),(912,3318109),(914,138548934582325),(916,88859885128367218314510359),(917,192965498683396),(918,1085491219550249096),(919,5922721114836959459402475278508036),(920,8892344072204908036229),(921,127008761233574),(922,3837287601237500936200),(925,1139531116745236676),(927,3285357),(932,1153054011731747021),(935,1148541615004664012),(936,140202833862860),(937,1153061709319733421),(941,92368641335345),(959,633902378470158531034482540592),(964,98966516506685),(998,1080956277666537557),(1037,140203907670182),(1038,463922444504809545),(1039,463924093772251215),(1040,69827377741886),(1041,1080973873006977129),(1042,779213455983091866),(1043,1837521980522930254),(1044,4462664967279476058715931349164040),(1045,110511187443849),(1046,140754200223957),(1047,9408812373322977894598),(1048,463922444504735766),(1049,572024230469492798),(1050,1153061708313116883),(1051,1153060609606951132),(1052,77380587629366378084606049),(1053,8117549265122436989068),(1054,51682885394454),(1055,9445872506202152960213),(1056,567514580172357676),(1057,9408839395470833500310),(1058,108312969494662),(1059,972894631594893445),(1060,1148557009912430812),(1061,139103053717710),(1062,192970331111500),(1063,1148557009912299708),(1065,9371981909726180876393),(1066,4464621033075656753200),(1067,1040449724912705683),(1068,572010484829118496),(1069,391835709717291015),(1070,9335011883480142913689),(1071,1153061709319864508),(1072,1148557008301686972),(1073,2875675),(1074,9298240001319292731525),(1075,1639378441399410732),(1077,787363113913812902760973451300),(1078,7383111569980351549989905383161900),(1079,1148550412171165868),(1080,120960709206169),(1081,1153060607526084765),(1083,121510330744989),(1084,9261351019521152245926),(1085,1062976518337495208),(1086,7969961826475842797703),(1087,1841985443277717510),(1088,9445872508949925167261),(1089,972894631259349149),(1090,12013584516),(1091,17114325164),(1092,88520954478620),(1093,8302007697010741919880),(1094,69825498669118),(1095,109958746873937),(1096,1139534415481462938),(1097,139103053660317),(1098,1144045712428294318),(1099,9224371956933029240979),(1100,118207768879236),(1101,72845455256526777146785932),(1103,119861063303365),(1104,122060220833945),(1105,118761551708361),(1106,7933005263191407771793),(1107,218254266122244),(1108,10805018672),(1109,69827377725500),(1110,124258841370820),(1111,136897586765848),(1112,9664471073),(1113,8117549295912521187534),(1114,120960776315013),(1115,69827377725493),(1116,124259109773476),(1117,117112150016204),(1118,9076816018191502762162),(1119,10469679157),(1120,1144052860663316655),(1121,201766424133708),(1122,33854018585810625662386222),(1123,9445881522749001547998),(1124,900803498021822473),(1125,222852783929084819268595425286),(1126,3136207730449156767750),(1127,74357830277398995616235721),(1128,3320792278522472734724),(1129,1135039062660972740),(1130,139100905971886),(1132,572010484829143110),(1133,9076816018191838306482),(1134,139103389196489),(1135,62871706505693199774892168),(1136,1126026915603955899),(1137,572010484829167686),(1138,3320765255824928448516),(1139,12013912236),(1140,1139534415614607388),(1141,69827377856604),(1142,9335160511064878760114),(1143,1148557009107034335),(1144,53332622934041),(1145,140754200355032),(1146,508960090381426720),(1147,1153054011731607725),(1148,140204578291884),(1149,118211795779737),(1150,139102382563529),(1151,563003283896442905),(1152,1126035161941188755),(1153,563003283292422169),(1154,83015275585544),(1156,508946892819054617),(1158,4169401049959085973529),(1159,4169292949822187552793),(1160,68727664943149),(1161,508960090515644448),(1162,62128917299217),(1163,8892344063958369771673),(1164,98966516727893),(1165,7231686686777123766325),(1167,10201243701),(1168,38085258954455229361668140),(1169,9261251928781256573075),(1170,391853301903335431),(1171,563017029805252677),(1172,2039860),(1173,1013430876733325513),(1174,4132561606655657492524),(1175,4132561614353581309996),(1176,12080291865),(1177,12080840789),(1178,8338883194402104443012),(1179,990895282450432028),(1180,436899746758729745),(1181,53332488560657),(1182,217707194990636),(1183,3837251568591855493145),(1184,103915996954781),(1185,68725651431484),(1186,563000536661000252),(1187,572010485164728352),(1188,9335174030109628235964),(1189,851279296895164548),(1190,32988100558865),(1191,18135842874295424141901830),(1192,900799097895395409),(1193,8117414157133615865989),(1194,139103388934308),(1195,72543850968404178132967453),(1196,62126433763345),(1197,436895898602676292),(1198,140204713058535),(1199,139644487065687),(1200,1126004373065261210),(1201,47834460635158),(1202,54432134520902),(1204,130300517253180),(1205,9445746397715198877729),(1206,38387896282777701094899756),(1207,124258572861613),(1208,76171182090802696644034728),(1209,9371959420870940672028),(1210,141304358969440),(1211,118761685950660),(1212,32988570296345),(1213,3837251556495415623705),(1214,4058752127208035762198),(1215,572024230469492830),(1216,136904701427878),(1217,1040455223679312073),(1218,118761685827731),(1219,14429642884),(1220,3837386660635610390535),(1221,129757539246117),(1222,1144046262788087982),(1223,8117414164280978440349),(1224,38387490413869084560539692),(1225,24741763350557),(1226,15973802159),(1227,4686026999605779816518),(1228,69827377872990),(1229,9076870067985173766183),(1230,9076838540034976899143),(1231,118761551593565),(1232,7674732831760427630725),(1233,9076811516241478590614),(1234,1108012517093662791),(1235,1035937873579024425),(1238,572025879736934494),(1239,127008023036070),(1241,463918595878494230),(1242,68009493737162027396350088),(1244,4686017992406793510960),(1245,131951059410985),(1246,9076816013242291151026),(1247,1080961229026295973),(1248,1139534415280120018),(1249,132506319429833),(1250,135255904018630),(1251,69827377872958),(1252,77380661402831873436532908),(1253,1135033560404377661),(1254,1080973869852729385),(1255,138004548583588),(1256,14647106647829904506884),(1258,62126567981073),(1259,9408924968811891458255),(1260,9445872506201682968733),(1261,436899197472735261),(1262,508960090381426713),(1263,3136320334185749331972),(1264,4169432588350818648072),(1265,4095650118955552137298),(1266,1837530776884428881),(1267,9261373529272213880982),(1268,4685972947612547407904),(1269,62126433837088),(1270,387322213545590788),(1271,4575283472122610548780),(1272,53332421550148),(1274,572010485097603104),(1275,7231862353554427674757),(1276,633902378470248625024578281678),(1277,1148540514956067020),(1278,65893393982526506971316364),(1281,222653050986502),(1282,9408812373322977894601),(1283,1139543211976859805),(1284,1067415241476603984),(1285,508960090381459488),(1286,328785314934104086),(1287,120960709206217),(1288,68725651243067),(1289,9408965508355497582782),(1290,69827176046639),(1291,69825296998447),(1292,12617949348),(1293,33853243727977340482420752),(1294,9076798001594171465878),(1295,9408979023553701462238),(1296,9408979020803647135934),(1297,68725651152941),(1298,8389361723),(1299,468430992672219143),(1300,3837386691975651647561),(1301,3837386691975785865248),(1302,9445881516150924902576),(1303,1139510223473852580),(1304,307037240588845604125068541956),(1305,1153060607123431581),(1306,8523595835),(1307,1071983720075550921),(1308,120960709206212),(1310,3837283095438648746009),(1311,572024229395554336),(1312,69827377455136),(1313,3837359659931050491912),(1314,3099287206958534279172),(1315,9445881522748665749693),(1316,1139543211977179355),(1317,69826370846779),(1319,1148557009375445173),(1320,1148557009375428796),(1321,1107989973883478039),(1322,68725651497020),(1323,222105241526313),(1324,69822209974304),(1325,132506655146159),(1326,1148557009375109293),(1327,567488191557648428),(1328,9408947493957323702462),(1329,9076798001594171441302),(1330,38386863166017186210103340),(1331,50583642480708),(1332,9335115471767049961629),(1333,139105066926284),(1334,116004651442244),(1335,76473450434700800018325649),(1336,132505782591689),(1337,8855473082259047522356),(1339,1824027674583752780),(1340,1783495277937418316),(1341,136903963369685),(1342,1148557009912430780),(1343,68725987065885),(1344,9076798001593969074199),(1345,981902929958609095),(1346,118211795820677),(1347,68722698330144),(1348,8523395679932774949014),(1349,972891882211819653),(1350,1080995317645164735),(1351,999917878962102407),(1352,8523395679932774531204),(1353,8117490733720645378193),(1354,9445881522748665798861),(1355,963856087936311321),(1356,140204444623064),(1357,1144046262788169902),(1358,1819524072472911904),(1359,33853944681730844303654916),(1360,4132561606656597205053),(1361,468430992672694351),(1362,7674638256168252850309),(1363,1148538315999994054),(1364,1148554810150936802),(1365,68727664902197),(1366,1076486768202145926),(1367,1035950524204638342),(1368,1040450275608436883),(1370,68726725247029),(1371,1139534415280120004),(1372,40878426359450087458638502489129951382),(1373,1153054009718317232),(1374,9076798002144061571225),(1375,131404995559591),(1376,508963389319012425),(1377,1035937876733272169),(1378,120960977641668),(1379,132506319233197),(1380,9445872513350387859624),(1381,9408979023553500029150),(1382,1121527164602957921),(1383,15839584420),(1384,15839584452),(1386,9335174032859346936009),(1387,136904701427847),(1388,77380661420846272550281435),(1389,572019280922157135),(1390,1842020078028251140),(1391,232759931426677612220204130308),(1393,123709823819977),(1394,123709823836373),(1395,1035925232349929606),(1396,9445818463006959935664),(1397,563003285842878496),(1398,4612194978516762697760),(1399,68725651120160),(1400,4058752127206894723113),(1401,77380144799411771564171424),(1402,1126035162276708530),(1403,119685870012375052243550249),(1404,1013430876733325465),(1405,77380144799411771899830473),(1406,990910679573143685),(1407,77077913344508114605703313),(1408,468414496172703761),(1409,9076883578784056991945),(1410,1148544913740783817),(1411,9445881521099398504670),(1412,66498963782546637051805829),(1413,8302025743298712903840),(1414,9445881516150522241214),(1415,1067452079008948356),(1416,8523368657784315347080),(1419,9076770979996205965462),(1420,1121518367436087446),(1421,1153060609539711189),(1422,118761551708365),(1423,53330475032593),(1424,1076417492459208774),(1425,140204444491992),(1426,9076798002144061571207),(1427,136905372737751),(1428,139104396001444),(1429,1080990367828746281),(1430,633902378359595187678180262094),(1432,8892303534860459868296),(1433,9445872500154369015961),(1434,1130525566757953671),(1435,123709353959581),(1436,68010268698602297154412704),(1437,572025879736934462),(1438,120960776315027),(1439,77380144857966262831538351),(1440,138554573168781),(1441,118761551634579),(1442,15503753380),(1443,9445872495206566863053),(1444,508967238012313617),(1445,9076798003793396162695),(1446,1126036811544150194),(1447,508967238012370985),(1448,51683154124822),(1449,1148557009375109277),(1451,1144013269854560281),(1452,53330475188253),(1453,4990042282019735149658621567631494),(1454,1107983376009314367),(1455,9076798003793396162710),(1456,436893149487693853),(1457,950367285595668612),(1458,67623992074276),(1459,1067415241073754160),(1461,436891499951816733),(1462,1139543211977179324),(1463,968378385436033174),(1464,140204713058524),(1465,9335065929974743187652),(1466,1148557009039925461),(1467,8302025743848535490655),(1468,3763397025106856566790),(1469,69827176136751),(1470,1013422626637562001),(1471,2176954518968452923398),(1472,5192893616968873014255206624993476),(1473,1148548762367180998),(1474,69825095983126),(1475,1148550411634393254),(1476,1153058410315129045),(1477,69822142816288),(1478,88859885128367218314510342),(1479,15503769769),(1480,37783433377475084505653318),(1481,10201341985),(1482,224855832567814),(1483,563003285440069692),(1484,1153061709319880876),(1485,9445872513898734149806),(1486,563017029805056045),(1487,1013431976379072665),(1488,563000534513369133),(1489,423386199231766535),(1490,1148541614467629209),(1491,139103388999853),(1492,14430150857),(1493,131949516365927),(1494,9335178463333262827537),(1495,4021858626415561875526),(1497,572025879535558743),(1498,8389492795),(1499,117112082866329),(1500,8523413693230765908102),(1501,120960574963913),(1502,1148554810352263394),(1503,1139548160853287132),(1504,1148557009979580604),(1505,9445881522748665733277),(1506,9445746396616225054880),(1508,572010485164728345),(1510,77380144799411771630887057),(1511,139103322169557),(1512,1013428677710069917),(1513,117111478493331),(1515,68727060406304),(1516,995412079304810661),(1517,139103322153161),(1518,47833453633555),(1519,463918595274121235),(1520,4058752127208774099017),(1521,1148555359101272242),(1522,1148557008368713906),(1524,1324083581899038729),(1525,423386199231766547),(1526,31133160660864922755940356),(1527,4649011904371877331020),(1528,8117526774615044055237),(1529,990909030104375495),(1530,1148538315932745878),(1531,563017029469773901),(1532,222105442885678),(1533,139652338819167),(1534,85771571437601),(1535,9408852905719624155286),(1536,1008905282778824789),(1537,508963937866604583),(1538,307043285955930541509908742220),(1539,8191327264454791602311),(1540,69826371084375),(1542,38386900045993434027507756),(1543,123709689569425),(1544,1153060609606779053),(1545,124809335447748),(1546,53332622811168),(1547,1139547611097399511),(1548,1139543212849496240),(1550,307037240588872628475169177628),(1551,1144037465621504206),(1552,3837386691974174941191),(1554,66498963705999737574629509),(1555,1085498366040055973),(1556,2140029502325107515398),(1560,122060287959187),(1561,1153060609002700976),(1562,905316443633033350),(1563,29017651170518961356374044),(1564,572004986935435337),(1565,628950012780200562587410333721),(1566,9076838540038265684103),(1567,1783478785128718412),(1568,906210496653181138926179958844),(1569,1148555359906676908),(1570,27203967239142594794635270),(1572,15973802153),(1573,963883583378350217),(1574,459421593857802316),(1575,37783101318059662709833774),(1576,563000534983155748),(1577,31434395815932269334568977),(1578,53330475188249),(1579,549493036447842323),(1580,1787996129121157170),(1581,7969700589106730508424),(1582,121501739794500),(1584,224854221955118),(1585,53330475089945),(1586,179771359150084),(1587,1108012517094375559),(1588,68726725238869),(1589,3837251556495415607321),(1590,1080962876816883797),(1591,34156250045217882449068076),(1592,3837161484502868164616),(1593,69827377856572),(1594,2576175538225075449395465706487852),(1595,1253416),(1596,27203708975707365537005572),(1597,68723436593188),(1598,572024229798355023),(1599,3099395315889243996164),(1600,314465485176787228646323568644),(1601,2140043011473245519876),(1602,3837359658831538552840),(1603,8523726907),(1604,3837283095438514528281),(1605,68010268698602296885641361),(1606,62126568210473),(1608,68726725271643),(1609,15053106176229332729888),(1610,68726724976693),(1613,218254266146822),(1614,62126568210477),(1615,4169459613797343174701),(1616,508967238012370989),(1617,436895898468458528),(1619,12818284576),(1620,4612235519711716900941),(1621,222109872152620),(1622,127006747828393),(1623,238713322386726929),(1624,554003234286264358),(1625,468430992672546863),(1626,1787975784867184646),(1627,57177826205701),(1628,76473745654668519936524456),(1629,508963938873499696),(1631,140204712001629),(1632,9408979023552627589310),(1634,42540427933785061643122802844414836777),(1635,123616465476733266517180420),(1636,15053115172981817532478),(1637,4021858607171692167176),(1638,572025878461669447),(1639,572025877991931983),(1640,4169432591649823129647),(1641,11275214897),(1642,10470228053),(1643,68725584339004),(1645,123709890871453),(1646,75564874335436931207626906),(1647,224855832338438),(1650,117270416693082401068769324),(1651,572024230469156911),(1653,13195683086340),(1654,490925348289396781),(1655,1819524076835577909),(1656,1153061709319749852),(1658,1819524076835553324),(1659,1148557009375445188),(1660,77380144799411771899764896),(1661,572019282331631663),(1662,3837341644433029382212),(1663,1384500),(1664,139103388934313),(1666,76473450434699700238286993),(1667,1148557009039925436),(1668,1153060607593136285),(1669,995412079304810628),(1670,29319956398883712532529156),(1671,572025878663061566),(1672,76171182090807096301387908),(1673,132504910110884),(1674,139104396042404),(1675,5192928284427686408865239228973212),(1676,69521204585161854402232454),(1677,127004733988935),(1678,77077839584549018143350918),(1679,31435871780652443064893447),(1680,37782363340203724858834988),(1681,77380661380295732351074477),(1682,77380144799410672119685280),(1683,4169459613798484017169),(1684,132506252427473),(1685,66498963746517840032841861),(1686,124258304303237),(1691,9408879933363091505321),(1692,572010485097619526),(1693,1139543212379513001),(1695,127007083274373),(1696,1153061709319610556),(1697,572019281996046430),(1699,9445872508950931685533),(1701,1107989973079081011),(1702,1153054011597119655),(1703,1148557009375174813),(1704,1062973768954421416),(1705,1148557008301424797),(1706,9335183040059608457388),(1707,436900846203306001),(1708,2039832),(1709,16710803509),(1710,77380661308244735987122336),(1711,4575283472122811891756),(1713,4685981960860659482665),(1716,1819516376025833504),(1717,9187518942350196416553),(1718,222854899623056136559195734025),(1719,68009751991577410062631048),(1720,626465972009548977187404972164),(1721,4169401049959085973511),(1722,4169459609948582707241),(1723,1819524076029780000),(1724,17114652847),(1725,122608030015634),(1726,3837251556495415623687),(1727,689131017068421252),(1728,53330340872221),(1729,1139534964834541732),(1730,119860593500357),(1731,2292135137996457148764911801876486),(1732,2515298598551167526545801852878892),(1733,16106528809),(1735,7674777890300112208007),(1736,138001461330070),(1741,9408947465916085747862),(1743,1013427027636789384),(1747,4464621033075992297545),(1748,10469416985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608115,get4 s2608115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4e05f80b10d49 0x30fc279830b0805 0x11cc518439d96d6 0x13c460a840306c2) (w 0xe545b043f989e6 0xe7403283f9187e 0x2bc45386970d56 0xb5c1364065801a)) (q (w 0xe560f3876c84db 0x13d2136c39704d9 0xb041924297852e 0x17641fb852c873b) (w 0xf3c05f86a887ef 0x100c16f83ff01ea 0xf3405f8a3087f3 0x114660a84f107fe))) (q (q (w 0x114202ac0bb00a9 0x3d4201838d005a 0x30d21c6c4f307f2 0x28ac60e43f980da) (w 0x11462ec83cd0176 0x3072239ccbf09e1 0x11f61fe83cd0176 0x1e843ac80770739)) (q (w 0x2eb401582cf070a 0xe2c60a847d0c3a 0xe5427984f100aa 0x18ac0e7802b02ee) (w 0xf3c359447388e6 0x100c006802d00ca 0x1ca2032c0f507fe 0xff42ec83cd0dae)))) (q (q (q (w 0x1dc032839d059e 0x244c1c5875d0f8e 0x11cc5b887d1175a 0x5dc0e7862b0c3a) (w 0x13cc1c28c150056 0x1961ca84f108da 0x15fc15781db1831 0xe143f38c090b9a)) (q (w 0xe3405d8c1d01ae 0xb742798c1502ee 0xe36278862b039e 0xb041ce818f0a3d) (w 0xb3c1c2838d0ad2 0x13cc015817700aa 0x18ac0e7839509e2 0x25fc3d840558f56))) (q (q (w 0x15405d8c1d08a6 0x18ac228881f07fa 0x13c42798c15039e 0x1ea4032879f072a) (w 0x188202ac1e702ce 0x16c425d84bf0176 0x12ec25f84f5052e 0x2fc0588cc680cb)) (q (w 0x12ec4f28064831f 0x1eaa032c3f7031e 0x13941fa80bb00c6 0x2fec1ca80550982) (w 0x147a031c05507ea 0x310c160814b0aee 0x9b425c861d0f42 0x15403180650afe))))) (q (q (q (q (w 0x18ac0e7802b072a 0x1ea43cf805512be 0xac11981e702ce 0x1e8202ac395025e) (w 0x2eac02a40638aa6 0x15343d040658f52 0xcec47e885c831f 0x85439d832706e6)) (q (w 0x856160843900f2 0x3022031c0630f55 0x59a136c3cd13c6 0xe3669d82978472) (w 0x2dc442f8a471095 0x1f9a1cac5690cee 0x30721fbc80f0a9a 0x13cc60a83091a72))) (q (q (w 0xc26260885909e2 0x11463e7854d0f8d 0x172c0d1857f10d5 0x76c50b8cab0df6) (w 0xaac199870d070a 0x21642798c15055e 0x1304094826913b6 0x307413687de88a7)) (q (w 0x13c42798c150612 0x1dca136c4c110b2 0x4bc184c77b0a9a 0xe541fb845304da) (w 0x73c315845103ce 0x1e0a02ac56900aa 0x62411841e796ae 0x1e7a0c4c5f10bc6)))) (q (q (q (w 0x1daa0f3c1e708a6 0x139460984af1876 0x85428b839503ce 0xac2b480550582) (w 0xac1c6802b0466 0x8cc14b405580ca 0x24fa015c02b00aa 0xac3d3405585ae)) (q (w 0x10d42b4883e80cb 0x1e820f3c6850942 0xfc43d482b100aa 0x2efc2f5879d0eda) (w 0x2b0c03284a103ce 0x15a41608b8083cf 0x1a140f384310772 0x22a20f3c3f500ca))) (q (q (w 0x18744308cc504ba 0x2d1c535421583da 0x12845e2850b198a 0x4dc4ab879a84db) (w 0xa5e21a87d704da 0x30241c6c1a11abd 0xdc40bc89b9169e 0x7b410a82970b02)) (q (w 0x128431584350f56 0xe3214bc79d0eda 0x26e45a78c09098e 0x1f9c2c080e102f2) (w 0x1dcc0f68435042a 0x18ac14b87b50fc2 0x31fa070c4a11046 0x6143cf815f028a)))))) (q (q (q (q (q (w 0xcfc3d581ed121e 0x1e740308055147a 0x3840e782d717be 0x1e840f3882300ca) (w 0x5e611a877c81c3 0x2ccc12e88a904d9 0x5e43b681ed086a 0x2b7438241798f3a)) (q (w 0x2e407a82b9042b 0x28f419f87850246 0x5e43ce806100aa 0x1e8451981cf05ae) (w 0x1940f3882301c2 0x16f41a186ee81c3 0x58c0f486d51372 0x20cc14982951852))) (q (q (w 0x14cc60485d3005e 0xdc42c08be112fa 0x5e616b87bf0f8a 0xe1409d8b771039) (w 0x2f845a787690bb2 0x17bc5b9426d9692 0xc3c2ae82b10a2e 0x289c4654297842e)) (q (w 0x20a42ec83cd079e 0x140c25c881d1062 0xe441cd87690276 0x9b42c18297070a) (w 0x9b616b84a1086a 0xe440af801718fd 0x15451e890f030a 0x5e16b8bdf00c2)))) (q (q (q (w 0x7b400b826d0f05 0x362136c1cf102a 0x57c19986bf0142 0x14cc6048b4f0686) (w 0x16044dc801712fa 0x9b43d581ed06e2 0x208c0e782d702f2 0x2440c240178cf2)) (q (w 0x6bc0d6839f055e 0x2b6c37789ef0e36 0x30244dc8b4f0686 0x1f843f3858103da) (w 0x38433c80170f6a 0x79c411802b0c56 0xc8200bc7a900ca 0x192048c32b0076))) (q (q (w 0x5e00b80d997b6 0xc42070c0390461 0xf3c5f54179802a 0x9b609c8c8a83cf) (w 0xa5e06b82df12f9 0x31a1c6c5d317c1 0x8e400b40c78d0a 0x1bbc2b189b8872b)) (q (w 0x58c61486d503d2 0xe561ca876c873f 0x2dd433c88ef19e1 0x253a1f8c4a1102a) (w 0x2f8414b81e90bb6 0x2e64443857f0efe 0x19e4430875304ba 0x2dfa1fbcbdf0942))))) (q (q (q (q (w 0xfdc3d844518406 0x5dc03280c707e2 0x5c1ca8065058e 0x1ce414f886c858f) (w 0xfc6228869f129e 0x7a41338ced1371 0x176c2e9883307e2 0x1604228839f0a5e)) (q (w 0x7846c48cfa83d3 0x2c40f4c1e90326 0xa5c0bb897d05ba 0x7a21f8c5811812) (w 0x7a62c08c0905ba 0x20cc2638295073d 0x14cc29685d31a86 0xfc406a845103d2))) (q (q (w 0x1eac2c082971812 0x31c0bb862b058e 0x7a61ca801700ca 0x33fa14bc14d0f3d) (w 0xcaa0f4c01703d2 0x1cec1ea83f9074a 0xebc21882c11256 0x19425080c703d2)) (q (w 0xaa200bc7a9002e 0x7b463540c7852a 0x48c6c582ae83d3 0x882163c25d0f0a) (w 0x1221cac6490a2a 0x2352015c0170056 0x227c1ca800b02e2 0x17cc1ea83d30596)))) (q (q (q (w 0x2be455b85e50bd6 0x1262508511086a 0x2efc2b48d4d10f1 0x1243b641718a22) (w 0xb1c00b80650056 0x5c25081710f3a 0x19401588d5050a 0x1e74163876c82e3)) (q (w 0x12414281710d0a 0x5c600b80650056 0x1db40308d8b0309 0x286441181410f3a) (w 0x124250817116da 0x5e00b80650056 0x1e82024c1230f09 0x8cc0154017802e))) (q (q (w 0x16a200bc0d9002e 0x106c0ea853906f6 0x19b433785eb1b22 0x4e4283402b8c06) (w 0xf4420e841080cb 0x5c62cb89c481b3 0x309a163c6811071 0x66419a83b10b5a)) (q (w 0xe7e1a38564872b 0xfc6551836312c9 0x41a1fbc67913f1 0xfe605382510226) (w 0x17f421e44518c8e 0x22444ac87fa88a7 0x187c323825d0226 0x4f41dc81cf0242))))))) (q (q (q (q (q (q (w 0x125428285010776 0x146c10f828888e7 0xc5c3238c1104a2 0x114420a84130bc6) (w 0x140430f83d71122 0xa2624a8505026e 0xc5e0e784730f4a 0x1412239c1cf0f49)) (q (w 0x4f628083bb027a 0x192a23ec1130c8d 0x141409e81131412 0x1da42c08547070a) (w 0xee41dd87670eca 0x260c4fc82890a02 0xeec18b87611122 0x125428083390772))) (q (q (w 0x2417e4113839e 0x9441fc81070826 0x11f444841078c8e 0x4f624a861f0a0a) (w 0x2922128c22d0a79 0x11445af4289892a 0x2244083c1070c0a 0xa241e1813908e6)) (q (w 0x187c19b83390226 0x44e24a85050a02 0x141430f8339020d 0x1e9409e8891092a) (w 0x114c3d64107839e 0x2702083c113020e 0x41e08387a307a6 0x44e07a8a810625)))) (q (q (q (w 0x32ba09ec0170f45 0x4ac3ac4125824a 0xc5e02382308513 0xcea09ec1cf0279) (w 0x19521ddc37306a2 0xc6a1e1c5811962 0x2b2a0dcc5190372 0x5040c243f98c02)) (q (w 0x41e267810688a3 0x1382229c5e113cd 0x105e209841708c2 0x2e0a17fc40b05fd) (w 0x19ba205c5a105e6 0xa3e33f85b9051e 0x11f64cc8d1b07f9 0x2a1a240c00d01e9))) (q (q (w 0x98c606449583c6 0x289449e449984de 0x135466044a595de 0x187434744dd8c02) (w 0x206a282c64b0c92 0xeca023c5b9008e 0x17cc58e43b384e6 0x149623883328a2b)) (q (w 0xf6410880e70159 0x149e34388f2815b 0x159a0f7c39b03dd 0x193a1cdc6e90e86) (w 0x9ac154452b8982 0xf34262881c8ac7 0x16b6135821c8b27 0x16c61e6844f07f9))))) (q (q (q (q (w 0x30da2e6c34519f9 0x213426445e18692 0xfe626a83f88bcf 0x2ce22f8c61d1781) (w 0x2dc65a461f894e 0x1aae53b8caa8d53 0x268a356c4a307e5 0x2c8c4c646b389aa)) (q (w 0x1aee2fc89810a7a 0x1afe0f8812b055d 0x2e8a369c4a315c9 0x122c35083cd098a) (w 0x2fc06180bb0162 0x19d441646d78e42 0x1b6e1048be48ceb 0x1b8605980c10d41))) (q (q (w 0x150429d81d50b55 0x1bde21083ee8de3 0x2f8a37dc47b09dd 0x10dc1f546fd8412) (w 0x1c5e0db898e8e2b 0x1c6e1e68c9107f9 0x2e0a356c4350d59 0x17a431186250ae6)) (q (w 0x15ce33f8b070b2a 0x20422eac5d50801 0xf1c1f147298aae 0x1d4e45688d28e77) (w 0x161c4cc47558642 0x9dc318475d9976 0x1a5a13bc6e9189e 0x4c44a646978162)))) (q (q (q (w 0x1d8623f84f48263 0xbcc0b84767871e 0x1dfe1608b628ed3 0x228a3dac56b0a2d) (w 0x7b42b1477f8efe 0x1ef625f84028ac7 0x1bde1e880230ded 0x181429d837f0821)) (q (w 0xdec1bf84128f7f 0x14401780f48f8f 0x20560308112805f 0xaba40fc49f1a49) (w 0x1cca414c1af0352 0x29c08a48338a22 0x20fe22f81089073 0x31aa426c3d507dd))) (q (q (w 0xd8c1d048518ab2 0x140a1d0c4f509e2 0xa2c08f48598862 0xcfc15c428b822e) (w 0x217e2678b5e90bb 0x2162430c49b07d9 0x20940ab48598946 0x21a633f8a2c904b)) (q (w 0x21ae23d854309e9 0x21b619a8339096d 0x21d619b84a71611 0x183a047c1d9011d) (w 0x7942df41d98d02 0x26941fe41e58aae 0xec455d48799332 0x1da63028768913b)))))) (q (q (q (q (q (w 0xbf2454c56b15a1 0x23a17ecaa71696 0x144453408f8702 0xc3e448ad80ae) (w 0x232e21484350f96 0xbea46bc6091579 0x20ba477c5b9008e 0xdce1bb8373106a)) (q (w 0x191a417c7010021 0x2392323c6490b82 0x212a47ec3e3002a 0x241e1e88a0f140a) (w 0x287a1fbc4d507ed 0x242e2cd84db0c02 0x195a48ec2b312b5 0xda4187458f8b1e))) (q (q (w 0xda626183870ca6 0xc3c18a802d05c9 0x130c1c384ee85cb 0x1b4175839c9257) (w 0x24fe25188b4873b 0xab224fc49f0675 0x217418841a5834a 0x188c596485d8626)) (q (w 0x255e33b8a94929b 0x19b45cd81d7118d 0x256633b88c78c3a 0x16aa437c86f1885) (w 0x1c43a495b83ae 0x34024afc13710eb 0x2fc34b49658a22 0xd861b083f08d2f)))) (q (q (q (w 0xf3e1e683cf1b0d 0xfc648885d70765 0x259e3bb80bb0f1d 0x1236249832f0919) (w 0x124e30382f118cd 0x14f245ec3db1179 0x96c114888712b6 0x8b4353495b8c0e)) (q (w 0x26540eb82308d4f 0x256a0ebc60702de 0x93c19d82fb1386 0x181c399823106f6) (w 0x66c00482090a22 0x2a41ec83d50bd6 0x233c2be424f87b6 0x146c28c8355059a))) (q (q (w 0x181c12d827d043e 0x17ac0cd80070a22 0x87e1ed83d907aa 0x87c114824f0a79) (w 0xbea10fc5110c0e 0x2634073833b1386 0x1ccc29e823106f6 0x23e412a86270012)) (q (w 0x1444104821f0bea 0x1a9c0cd819d0c0e 0x1444303821f04ae 0x14640de8220843f) (w 0x5bc0cf824f82a2 0x95e10f82090a22 0x266212dc8dd14d5 0x238c3fe462797f6))))) (q (q (q (q (w 0x1a9e3f888071032 0x2fec4cc84031001 0x258c3ff47fd8f4e 0x14043fec7fd0fe6) (w 0x2fcc46984090632 0x18a422e833708c6 0xbec2fa825b0d12 0x8dc06980e70152)) (q (w 0x67c6bc859903ae 0xb3c1bd857f049e 0x87c12b87330a7a 0x144430380070012) (w 0x2a5c3f4421f8412 0xf744de42578eee 0x15b419c8221033e 0x554696851905f6))) (q (q (w 0x342c28b425b800a 0x23542b48d550c8e 0x11417b81d70b56 0x124c0b987330a7a) (w 0x14445d382090c0e 0x28ba17bc21f0016 0xbdc0aa80eb03ae 0x1f9a17bc2350412)) (q (w 0x271c00187c50ab2 0x10244e387f48813 0xa443d287af0d4e 0x181c24981730462) (w 0x102606982330412 0x1e8c0d9c1b30005 0x8844a082570d4e 0x102400581551a5a)))) (q (q (q (w 0x8cc11a80d303ae 0x87c10485110ffa 0x6cc3d6425785ee 0x2c69687a50f46) (w 0xb3c2a08b8f02e6 0x87c288860704ae 0x15f413e819e8367 0x1464164824f0442)) (q (w 0x2c0aa825b0a36 0x14f429d899502e6 0x87c10485110c0e 0x119c46a8cdc84af) (w 0x2f9430e85a3110e 0x8242888ba705ee 0x124c166425b84ae 0x234c28c8155108a))) (q (q (w 0x17d41ee83370afa 0x824288860711f2 0x95c2ca825b043e 0x824288824e85ef) (w 0x17042e185008813 0x116c19b82cd0a2e 0x9542fa83dd08c2 0x8d411884490366)) (q (w 0x1ccc022898d046e 0x1444303849302e6 0x95c2bf821f0412 0xbdc0cf821f0016) (w 0x116c280445d8812 0x170c2fa833b08c2 0x15f412985970b82 0xb2411081b30892)))))))) (q (q (q (q (q (q (q (w 0x34b428d8519046e 0xbdc22e823502aa 0x8242888607033e 0x102412d82570afe) (w 0x2c69682fa8367 0x16940eb8733008a 0x82428881b302de 0xcea0d9c257043e)) (q (w 0x17d41e9889f0f6a 0xbec022823104aa 0x2b1c0cf82090a72 0x181c0d9851114b6) (w 0x18ec37142378b2e 0x150412ac17304a7 0x6cc288821f046e 0x95429e42378c0e))) (q (q (w 0x181c0d9821f0a22 0x2634127888684ab 0x1ccc02281d70462 0x824288825302e6) (w 0x95430381b3043e 0x124c696800a8367 0x144412a81b3046e 0x156418841b3843e)) (q (w 0xbe4633423780c2 0x165c2be424f8c0e 0x88428c833b04fa 0x144400588450592) (w 0x94c31d851a84a7 0x5bc204819f11b6 0x82430385410a76 0x14440d9824f043e)))) (q (q (q (w 0x166431e857c84a7 0xf5c0cf85f502de 0xb24110833b11b6 0x2c0aa851b0a32) (w 0x87c10486070812 0x94c1798511049e 0xf5c47641b38366 0x94e1db8d6e843f)) (q (w 0x88212ac0030f49 0x16aa12bc1510506 0x192212dc6290672 0x73c3dc427d8956) (w 0x11cc3d142838f6e 0x191427d864885ef 0xd4c4a586408813 0x199c33088c70c8a))) (q (q (w 0x9f222dc5750c3a 0xbe41ee8d831296 0x221c4b2845b0a8a 0x14443038be50462) (w 0x15d430e81730366 0x102413e844488b7 0x10262ba8ace84fb 0x9f630e853f04f9)) (q (w 0x9f44a581b71a6d 0x144417c82f10812 0x83c2a085750366 0x5cc288860708b6) (w 0x1142a0427d8676 0x5cc288860704fa 0x10260b9883284fb 0x116e3bc80bb0f21))))) (q (q (q (q (w 0x11763e985ad102d 0x27aa230c7250439 0x1f543e887b30f12 0x1994118446788c2) (w 0x2ff43d344738bea 0x1026204800a8957 0x1fec3dc85630ffd 0x14fe3a1839e8a73)) (q (w 0x67a2a2c89f0a2d 0x35e40a585999b36 0x90c2d1c607168a 0x1140d98449113e) (w 0x11260b982f905e2 0x1e522d2c9190f45 0x16922e1c7ef0192 0x13e427b81b91076))) (q (q (w 0x88c0cf866d0af2 0x35e423985ed041e 0x19f411d8aa907ba 0x144430384490866) (w 0xbe419d81730366 0x88e0058409008a 0x11265a28b0f15a1 0x112c223823b113e)) (q (w 0xbc417c81b30446 0x55a111c00b0812 0xcec0d9851112de 0x144444f851b113e) (w 0x1f0439487e28897 0x3243cb44f79046 0x232a27cc7f10fa6 0x252c08f84f908c2)))) (q (q (q (w 0x14640dc83530282 0x83c0cf85790a2e 0x11860d985110402 0x14e427cc0030f45) (w 0x20ea31dc8cb0a73 0x3243cb8cdb0112 0x221c31d87f10fa6 0x3ec23082310522)) (q (w 0x5cc0d986071af2 0x1114022827d0676 0x8f427b82f90896 0x2c20482f10446) (w 0x20442b188168113 0x22213ec5390f82 0x2092044c2230472 0x1fc40648797026e))) (q (q (w 0x1f2a111c4f70a72 0x10263e487d30006 0x3f4090813708cd 0x88c14882310402) (w 0xbe40b986070812 0xbc427b80450076 0x4240d981410016 0x8e44a5823d1a0e)) (q (w 0x14e422e42238366 0x8042f6866d0522 0x9f2222c4f70812 0xe8c22282310522) (w 0x13dc204800b008a 0xbc430381730d22 0x6cc0a082f9047a 0x14442a282230472)))))) (q (q (q (q (q (w 0xcec044819b0af2 0xd4c32442238016 0x252c111861d032e 0x15e411c81b30a22) (w 0xcec2bc85190676 0x181c6bc85990a22 0x65e005804502e6 0x1692111c1b30891)) (q (w 0x23844a5810906ae 0x23cc554865b0a32 0x6cc1ee85110486 0x22419d822306aa) (w 0x65e0cb800b05f2 0x2b42111c0c30f45 0x145411888870af2 0x5cc3038197113e))) (q (q (w 0x2c02280890676 0x65e44f85a28113 0x83c28c814b1a6d 0x181c2d1847306aa) (w 0x65c1ee8c490a22 0x5cc17c80450112 0xfba044c00b0676 0x23044c6419787a6)) (q (w 0x1dec0b4847c84fb 0xf1c1fe89990a46 0x6a415442f18006 0x271c1b6865686a7) (w 0xd4c2b287390dca 0x121423a826b0c26 0x184c319826b18e6 0x113c462435384d6)))) (q (q (q (w 0x19540e285b306da 0x2aac1a482a90cae 0xd5e13588ab0c26 0x1af21d1c3b10655) (w 0xaac31b81c30686 0x10265778a25055e 0x15a45688bd91a29 0x31041a488c2888b)) (q (w 0x113c30988ab0c62 0x20841b686130c66 0xefc0324449938e 0x112e09c8afe80cb) (w 0x19ca22ec6010d65 0x118630885d31642 0x9bc15481a90c61 0x1c341b8856488cf))) (q (q (w 0x23ac1a18bae88fb 0xf3423e44f78b9a 0x1ba4606874307fa 0x72c4cc447d8dce) (w 0x11417f45159042 0x148e2548a6e85ff 0xdca29cc6831635 0x10d4445437389b6)) (q (w 0x168e17987be8b33 0x1aea02ac55100a9 0xb443de45518a22 0x11e023828e8b67) (w 0x1b62147cb171571 0x1534406463b8aae 0xee4434463d8fca 0xf8448d8ab48c83))))) (q (q (q (q (w 0xa2a322c26b0562 0xa2a0dfcb41037e 0x2c14385428b8ce2 0x195e11c87cc8c8f) (w 0x247a330c1cf0f5d 0x8cc53946578cae 0xc3e686570366 0x1bba32bc6570f3e)) (q (w 0x2fdc2268665898e 0xba4309833b05e2 0x73c11c8b8f0f02 0x16bc0bb855b0e6e) (w 0x344c00183030a42 0x191c2b942e98cae 0x344c17482390f06 0x1992174c6570a22))) (q (q (w 0x1e0c30982f117ee 0xbc22b9c1cf0f02 0x1e043c18573098a 0x206a178c1cf0472) (w 0xba41788869030e 0x5dc2ad87370772 0xc0c00186570b5e 0x6cc49841878a42)) (q (w 0x177a0c3c18705d3 0x258c14880d31a96 0xbc61e38613138e 0x184c1788bf71899) (w 0xf1c1fe84c71812 0x156e2b68ae885e3 0xbc60e782f10f5d 0x15ce27288891265)))) (q (q (q (w 0x15cc281843f0485 0x131c47e846d090e 0x2fdc43c84b9098a 0x6cc30386610c26) (w 0xee418183c70c16 0x61e0c385110cae 0x31022b9c2bd1151 0x140a123c249048e)) (q (w 0x926272843f1112 0x335c6348aa114cd 0x1ec2197c32f08ea 0x61c288833b160a) (w 0x2b62323c6570ae6 0x1ec4332c67f0c46 0x61e0c386570c8e 0xf8c44484870f5d))) (q (q (w 0xc04158804501fa 0x10fc03c89170c6a 0xf1c0e783f509ca 0x153c3d440798cae) (w 0xc03c879d0c8f 0x1e60c3876d0672 0xab40908c5d0a0d 0x76c0d8851f0562)) (q (w 0xa44443856d15d2 0x180c31184d10cda 0x121c12446678cfe 0x91c103424988da) (w 0x1d142ef80c30146 0x1c44377870d0e1e 0x2fdc66780a38666 0x16bc1e3880f0c26))))))) (q (q (q (q (q (q (w 0x1e422681870cae 0x264424c8ce4840f 0x1c3467a858d0dca 0x121e67f879c848f) (w 0x81c001854f0186 0x278c4cc407980f2 0x73c03c87ae840f 0x195c1dc83c70cce)) (q (w 0x12660c387a880f3 0x166c0d88d130675 0xee42b688f715d2 0x8cc3eb41b18df2) (w 0x199e3e287830186 0x19c600184990a9e 0x1d3c689818b1139 0x195c338879d0362))) (q (q (w 0xc24c854f00f2 0x6c433f86668363 0x195c00184990a9e 0x199e11989308363) (w 0x16b44b185db0a69 0x32c05b81ad05be 0xd4c5558651172a 0xccc3338771048e)) (q (w 0xcbc5fb8ccf040e 0x8cc18186570b5e 0x6c430983c70006 0x30c3e742478cc2) (w 0x61c11982470ef6 0xcbc051877a8467 0xf1c667861317ee 0x28c2a7879c8147)))) (q (q (q (w 0x6c40c380030466 0x198418186570b5e 0xcec23689d68147 0x214c15882bd07c6) (w 0x81c16789170a52 0x61c32b83c707fa 0x28c21f866100f2 0xee412440798006)) (q (w 0x12e405186610cae 0xac431a879c830f 0xf1c03c818707c6 0xc2a780a30cae) (w 0x73429e40798932 0x28e2ff85e911f2 0x16543328d2911ed 0x8bc33641878cfe))) (q (q (w 0x188c26881910452 0xed4166833b003a 0x1b140a585d10752 0x61c56181fb0ada) (w 0x165402341878cfe 0x11c0c787a8808f 0x1e40c383f5110e 0x1e82023c3df0006)) (q (w 0x11c3d5418780f2 0x11e00181870aa6 0x177a0c3c5530f55 0x53449a418f989a) (w 0xa0a6c511195a 0x2e5419941b180c6 0x8e40618782839b 0xb3c2bf82f0840f))))) (q (q (q (q (w 0x14845c78c490c0e 0x1e7c023816b040e 0x1403c83df029a 0x1e404f8002808f) (w 0x2ee2023c0470f3a 0x1444023807907ea 0x1e8400185590f3a 0xc2a687a900f2)) (q (w 0x23aa023c0790f42 0x184c62782770916 0x1e6372871f0666 0x18ca0a6c47b0c65) (w 0x328a103c615089e 0x16a46214229871e 0x47a117c19b033a 0x1fa119c4a9050a))) (q (q (w 0x146a03fc0070012 0x38c0054239858a 0x180426a8b24848f 0x73c00b87ec8493) (w 0xeac269850284ef 0xbc61b38ccc85bf 0xcbe1b283631331 0x72e0e381cb0a65)) (q (w 0x2b421a9c3730a11 0x1c407e435986b2 0xd9e17d86f086cb 0x234c003833707b9) (w 0x2a0a1e3c5ef16c6 0x10b4544443f8c3e 0x14a60d9879e8933 0x1d8229ac4af1471)))) (q (q (q (w 0x12fc25d833313ca 0x130428a45ad9926 0x22b439a83128c0f 0x16443a287470dde) (w 0x16140ae852e8c6b 0x199e1688a428caf 0x22e203ac07518b5 0x19c62f78b630036)) (q (w 0x14fa353c47b0e75 0xe1c279453f8dd2 0xccc2b28c688d67 0x156451e46bb8e86) (w 0x1b8e041889a8db3 0x1b9617984d3173d 0xcea377cd910ce5 0x1654332867f0e92))) (q (q (w 0x67c47c88e08ccb 0x1c3e30e86908e17 0xcca03ac42d00e9 0x102427a471f86c2) (w 0x2564485884a8813 0x7040e285328e53 0x1bba299c1cb055a 0x14b4298857f02b2)) (q (w 0xd0c317452d8c06 0x982377c47f09de 0x21404d426189ce 0x7962b081e489cf) (w 0x2532399c4bd189d 0xeec19347358672 0x135c67c43bb8a2e 0x1cee1a289268e6f)))))) (q (q (q (q (q (w 0xaba3a2c0170f5d 0x26742de4747825e 0x265c4bf4749861e 0x1d8626c87348e9f) (w 0x35421d9c3b31259 0x188c19d45c58b8a 0x1dde06187ea8ee3 0x188c26c889706dd)) (q (w 0x1e261328a108ef7 0x2d7a1a3c347153d 0xc823cac60109b2 0x81462b479785d6) (w 0x1ed626a86f88f67 0x1e8a3dec27518e5 0x2afc03d47bf808e 0x217c19d407b82e6))) (q (q (w 0x1fe402387ec8f83 0x45441f811e8f8b 0x11ec241878c8f93 0x106a3e6c4f10f97) (w 0x9dc3fc47cf9506 0x1f4623f8c7484ef 0x1e7c13589690635 0x67c081800a8fa7)) (q (w 0x11162228ac88207 0x11123eac0bf18f1 0x2a72163c2c71972 0x2ac2222cb8b17f2) (w 0xfa449b47d78856 0x29c5fd87a314fe 0x248c48043e981ce 0xfa4166833b07ce)))) (q (q (q (w 0x6e40118845069a 0x146418f85d110f6 0x17142cb8bbd0bf2 0x144456681b30476) (w 0xd3645e833a863f 0xb1419d88db088d 0x67c1a6800b0596 0x17e418f856d0ad6)) (q (w 0x2b342cb8a5b09ca 0x1e7c06180ed0a22 0x329c118431f8366 0xc7c0b98ad7008a) (w 0x1e7c097826b0bf2 0x2aaa18fc60d0366 0x2b442ae87b10c26 0x1e7c2888bbd063e))) (q (q (w 0x2ecc3d2431f8366 0x146442287b1049e 0x83c0cf856d0a2e 0x2ef42bf831f0422) (w 0x83e2888acd14b6 0x15fc11e8bb30f05 0xc7e2888bbd159a 0x101c3d7820f0ed9)) (q (w 0x83e3d7820f063e 0xf4c05d88610f1d 0x18a218fc7e90a8a 0xf645a6841508c6) (w 0x93c4c388450422 0x30c3d88bb3063e 0xc6c011819b0eda 0x23cc2e085170a32))))) (q (q (q (q (w 0x1ebc107823b047a 0x1e7c2fc8bbd0b2e 0x1444566857f0366 0x1edc4f587ee841f) (w 0x30c448087e8863f 0xf9e6b587b8869b 0x124c12787db0ff6 0xb2c1ac43e98a22)) (q (w 0xd6628888b510ca 0xd341f4800b063e 0x196c32f823b0bf2 0x23cc3468511159a) (w 0x9ac09784e5041e 0xd360d9879f0186 0xf1c56881bb0e15 0x35ac3ec82c50472))) (q (q (w 0x14441ac87b70fde 0x23cc3468d790476 0x1e7c06184e5041e 0xd361a683f50366) (w 0x30c135812f063d 0x1e8218fc1b30f3e 0x2c44a743e99ad6 0x1eac1f4879c880f)) (q (w 0x2404005849307d3 0x8ec2fc834d063e 0x1a342888acd0cb6 0xc7e272820f11e6) (w 0x17e448083590015 0xb143aa434d8a22 0xc7c3d7441585da 0x10562888414863f)))) (q (q (q (w 0x1dca231c6451289 0x1c2a2a2c1ed1aea 0x8e420a83c702a6 0x8ec0d98511058a) (w 0x36141e344159af2 0x844618865d07b6 0xd342a284150016 0x196c32f81b30afe)) (q (w 0x1a342e48511159a 0x83c3be84e511e6 0x8ec11e831f0ede 0x10542498544882b) (w 0x8f418f877d0ede 0x1444566857f0476 0x8ec1f4431f841e 0xf6c5a643e9841e))) (q (q (w 0x8ec0ab43db8c46 0xaf45688b450af2 0x6cc2e483db0676 0x1f2c55a43db8422) (w 0x15745a081bd023a 0x6dc08e87cc837b 0x25c40de85190372 0xaf42598bfb1726)) (q (w 0x110c28880ab078e 0x8ec18f84370f5e 0x6cc3cf84e5041e 0x1bc419a89708157) (w 0x17d4314827d0336 0x2b340d985f90156 0x83c11d82110a22 0x1bc418c88d28157))))))))) (q (q (q (q (q (q (q (q (w 0xf6c0558339066e 0x17e41f484930016 0x2ae18f820f0a22 0x11cc331823f0835) (w 0x17d468883350b56 0x2c10883d903ae 0x10ac210824f130e 0x144456685f90156)) (q (w 0x19b2055c31f041e 0x23e444384050c1a 0x14442fc8d790e16 0x6f606187ee823b) (w 0x14288808f1599 0x8fe1bb83c083af 0x2b3411f81d70131 0x1df204cc4e50a22))) (q (q (w 0x11ec3e941bd837a 0x8fe6bc870a83af 0x1edc13ec1ed1205 0x1ebc0a981d70eea) (w 0x10dc69f8239037a 0xc7c05583e90886 0x6cc3cf8511041e 0x6f62158b108157)) (q (w 0xb1411c801b0f4a 0x6cc28880ab02ce 0x6cc0b387a483af 0x2ac0eb800b0fae) (w 0x16ea0ebc5110926 0x26604c875b12a2 0x157400f801b137e 0x2b342bf8ad1168a)))) (q (q (q (w 0x2ac11d81b31ae2 0x7fc04c401f8a22 0x8428c89550aba 0xf6400f8845003a) (w 0xcd41bf841b1ae2 0x1504378816f045a 0x2ac566857f0bf2 0x144412781b30476)) (q (w 0x223c66985ba803b 0x26340cc831b0aba 0x1444566857f003a 0x1f6a00ec1b30476) (w 0x29f200fc2831ad6 0x4744aa8577036e 0x8ec00f801d0d32 0x2ac0b3851103ae))) (q (q (w 0x8b43e3401d8366 0x1df417487ee803f 0x1f6a00ec23d003a 0x2a010c23b07ce) (w 0x18e431f8901116a 0x168c2d581990636 0x1084416824f07a2 0x17e428881b30476)) (q (w 0x59c01087fa8133 0x262010c1b30156 0x8f456a80210cea 0x144456685f9003a) (w 0x8ec163401d8156 0x6cc055801d0d02 0x8441ec8b4c803b 0x86288824f108a))))) (q (q (q (q (w 0x55c19a800506cd 0x2b445a288d30376 0x7a204cc5110bf2 0x31b43f740ab8aae) (w 0x2ac06187d8836f 0x22bc63940ab8f3e 0x1ebc0db80ab0f06 0x55c37b801b037a)) (q (w 0x15745a281410376 0x2ae0d9823d15a2 0x2ac3b780c30f6d 0x55c37b879f047a) (w 0x2d140d98ad10376 0x1a0c21381068157 0x6de3bb8778820f 0x8f42ba833b020e))) (q (q (w 0x6ec0ab86f70f3e 0xbcc5a281b315a2 0x17cc2078b6e820f 0x35e438588870a6e) (w 0x144408380ab0c9a 0x2ae5688b450376 0x23cc32f822d0825 0x17e429d8541023a)) (q (w 0x109c0db41078a22 0x14ec08386f1003e 0x55c37b80ab0a82 0x17e45688b450376) (w 0x8f40d9879f0a22 0x26340cc8970803f 0x103c19d865d043e 0x89c116898105e6)))) (q (q (q (w 0x6cc28885f911e6 0x41e21387a68157 0xb2408380ab04a1 0x7c28885f9130e) (w 0x87c42f868c8157 0x476164833a820f 0x66c314868309c1 0xf641aa85f50636)) (q (w 0x47400582cd1522 0x23cc1128107113e 0x2ac00f81b3049e 0xbcc554853d146e) (w 0x41e28885f90a76 0x20143bc89090fb9 0x56408384270f76 0x14442fc8a370a7a))) (q (q (w 0x5644874107847a 0x155c18882cf0a82 0x1de43ee81ed00c2 0x109c21587bb100a) (w 0x263208ec5110bf2 0x840cc84530cb6 0x6cc28885190636 0x6644c6402191e6)) (q (w 0x1a0c59189710de2 0x1f1c01083550f4e 0x2ac083811d11e6 0x17e411e801f0562) (w 0x7e00e81b30a22 0x1e1a010c26b13d5 0x170a055c7b70192 0x4e43cf80ab0042)))))) (q (q (q (q (q (w 0x344403d809b0242 0xd342fa83dd000e 0x2b5c11283390702 0x15442d58a9b04b6) (w 0x6640cd81b5131a 0x1a0c3d78b4112e2 0x6cc11e85110bf2 0x59c346402191e6)) (q (w 0xd5401040ab8fee 0x26c09c85a48043 0xe041a68d1100f6 0x2a6c12d8ad7066a) (w 0x66c4c685510b56 0xc6c0dc80230332 0x1a0c0108d510a32 0x8f447985110156))) (q (q (w 0x8647989750366 0xf74195823f0131 0x234c1ac833706a2 0x55c00d80070a22) (w 0x2d140d98ad10376 0x59c34187f680f7 0x26e111876c8133 0x3442055c79f0582)) (q (w 0x17d41a683dd000e 0xce44b8819b0c52 0x89405582fb066a 0x14f429d8aa902e6) (w 0x23cc04c807b0042 0x6cc28885f9047a 0x1e7c219809a8043 0x7c01087a70366)))) (q (q (q (w 0x1e9a00fc23d003a 0x26c3cf40218866 0x843d381b30882 0x8429387a68043) (w 0x7611d801d003e 0x142a00fca771aed 0x9bc3744021876e 0x26641f811480f7)) (q (w 0x138a055c941023d 0x35fa083c59705e6 0x2d4208ec0fd096a 0x9c44f541b38976) (w 0x11c427741b58246 0x11ec1358462836f 0x6f61238a908373 0x37e0de80df1521))) (q (q (w 0x1e8a0dec3d310c1 0x20ea0ebc135117e 0xe9454541e98962 0x8609c8020841f) (w 0x313a0dbc4bb036d 0x846ae42258b0e 0x9cc67686308043 0x16fc1a08c6e844f)) (q (w 0x743d4422d8b6e 0x8fe2518b3c8473 0x1cd2123c4af15f9 0x744552424f8c02) (w 0x96e165897684a3 0x1eca107c983041d 0x17dc5c442838c2e 0x167459f866a858f))))) (q (q (q (q (w 0xbce25f86b285d3 0xbee19c84d905f9 0x13c2106c20d0f3d 0x177411342fd88e2) (w 0x100c5ee8c808633 0x28542de431b89ee 0x80c203431f8b12 0xcd6309825904ca)) (q (w 0xcd449e80b1114d 0x96418d830b063e 0x154c1b880510c26 0x2aac0d18b648637) (w 0xcd61338829055e 0x1af403c839703c9 0x1cec1c8831480f3 0x63c05284008683))) (q (q (w 0xc3445381cb079e 0xc7c31d8ca90616 0x184c2ac858919ce 0x63e02c805306e2) (w 0x313c03c8391042d 0x1e61b88559031e 0x24f435080a518b1 0xffc18581e50dce)) (q (w 0x13141fe864f0a2a 0x14c3098079079a 0xa043cf407980b2 0x63e110879e814b) (w 0x1e7a110c2350f3d 0x82c3cf42098412 0x8d613d879e8417 0x1e7a0a8c1510f3d)))) (q (q (q (w 0x84c121415582aa 0x55e10981568487 0x1e7a13dc2130519 0x25043cf4281850a) (w 0xa3646a879e850b 0x1e7a1a6ca4f0f3d 0x28643cf435994ba 0xf065a9879e86cf)) (q (w 0x1e7a1e3c21316c5 0x21cc3cf43cf940e 0xf761098c0087b7 0x59a1f3cd2d0f3d) (w 0x1bf43cf41678426 0x101636d879e87d3 0x1e7a145c2130515 0x84c0df425784ae))) (q (q (w 0x8ce119879e837f 0x1dfa203c2130ce1 0x2ac3cf42138426 0x1fc400e87ec8157) (w 0x140407d8506882b 0x20841b685e681f7 0x7ba215c6130caa 0x266c18941ef8aa6)) (q (w 0x35ec39a44418306 0x1c3c33741098212 0x1fe2221c5ff0ce6 0x1e1220ac415039e) (w 0x260c1274453817a 0x13542848af3074a 0x10741e888b2849f 0x11ce3008a6288c7))))))) (q (q (q (q (q (q (w 0x281203dc26300f5 0x280a249c3d1083e 0x2d644c98cab10b6 0xf4445144b38252) (w 0x81c2f044e3884a 0x104a280c8ab18e6 0x13541a940f781ee 0x14260a18cca86a7)) (q (w 0xfba293c6f50e85 0xd242b245378bca 0x9ac3198aab0a77 0x154651f86bc8a8b) (w 0xcaa2abc04f0309 0xc7c399457594e2 0x65429d8c94863f 0x2f4c41581f68a77))) (q (q (w 0xd3c25b41f78582 0x16760ef8cd08b2f 0x17bc21c82c10775 0x7dc5e9882b07a6) (w 0x24e43ab41f7976e 0x49c27a43bb8ed6 0x116c1dd81f70176 0xc841c283b9077a)) (q (w 0x49e23681f70582 0x12dc190c3d31145 0x5c43683010ae6 0xeee272812707ea) (w 0x7dc1dd8ba912cd 0xeec0fb845a8777 0x101e20388a28777 0x101a21ccb430015)))) (q (q (q (w 0x10e4203c2c100e6 0xeee3d683bb0e5a 0xb0434385370c1d 0x15a434085c68a6f) (w 0xc741bd853710da 0xeec00e8d190602 0x49e16081271752 0x1b44e1872d096d)) (q (w 0x228c08682130bde 0xb040938005032e 0xcea086c2c107e6 0x2c4e1806d1662) (w 0x2cf42f783d3078e 0x49e16083eb116a 0xf1c00583a70739 0x65e16083d50676))) (q (q (w 0x84e19d83a70f2d 0x12b424d81971145 0x15d2180c10d024e 0x49c24d8301080e) (w 0x242086c2c1021a 0x211a048c2130762 0x10e2093c3e70bde 0x43409382c10122)) (q (w 0x4b43ac40918642 0x4360fb84f50eda 0x43423683d31775 0xec419d8385077a) (w 0x23ac3d8410d874e 0x10c408687a6824f 0x10c43d3410d8122 0x1b46c7412d8122))))) (q (q (q (q (w 0xde462142138016 0x8c2180c59b064a 0xc761928039006e 0x17a431189c30675) (w 0xc5e02283168643 0xe762b681510a3d 0x2dc42e3837f0af5 0x15a44ab8cf70cee)) (q (w 0x178c530437f8582 0x65e1e98196874f 0x117c437827b12c1 0x221c311849b08b2) (w 0xec60fb876c84f7 0x7dc00b84af12cd 0xc921ddc091083e 0x171c0c681f5112a))) (q (q (w 0x34320c6c68b0ba2 0x13c41b18a1b009a 0x2c427a80f50902 0x12b44b3812f0366) (w 0x34c2cd833b067a 0x9ec0c581890b96 0x2b4428f818d110e 0x16bc0fb83030a2e)) (q (w 0x11b40868431083e 0xeec1d882c10d8a 0x1360488437025a 0x626308862f0f5d) (w 0x126c392418b88da 0x80410e82130676 0x62c28989010bea 0x15ac0a783e50282)))) (q (q (q (w 0x4341dd804d0aba 0x1ffa0c5c2c10122 0x180c3d888eb1792 0x244236841f0316) (w 0x157409683bb0762 0xa24278418b809a 0x166c03b8c430972 0x11b413d833b0602)) (q (w 0x2fec478418d8bd2 0x22e4236841f031a 0xeec026856b0316 0x24416086c50762) (w 0x90a026c12d021a 0x134048843703ee 0x171c2bf8626809b 0x1ebc23688eb0aba))) (q (q (w 0x1e920c5c68b0f62 0x107c0c5818d802e 0x4b40868431086e 0x6241f4418b8122) (w 0x13404883e508da 0x1574086818b06fe 0x97431b87ae8313 0xdfc0c4851306ce)) (q (w 0x11b4026818b021a 0x1bcc23041898aba 0x1e1c278854f0972 0x6ce3b5812f1396) (w 0x166c27884b9074d 0x12b424d833b1726 0x18dc31782710366 0x12ec49741b388da)))))) (q (q (q (q (q (w 0x13c45778a2b0686 0x1ea45c9854f09ea 0x6cc236850d0f3a 0x62428b87af0b5e) (w 0xb041ce88870f4a 0x33fc20f85290c06 0xdfc096804d03ee 0x136048810d0316)) (q (w 0x1ba20c4c3170639 0x9cc19987d115e2 0x31cc2a7847108fe 0x1fe43dc8c9511d6) (w 0x310c3d888d90ffe 0xc941678aaf06f6 0xd7c58180050036 0x53c2ae85690ada))) (q (q (w 0x17ac1e288bb032e 0x22e428b89c30bca 0x107c1608c131776 0x134096810d0122) (w 0x1e6408884b2800b 0x13c43c087ff0f86 0x20ec2bf8bfd138e 0xd4045813f0706)) (q (w 0x1ec45fd84df00d2 0xbac1488887064a 0x22ec2b4800b0312 0x270c1f385e507aa) (w 0x2eec5628cff0a2e 0x43421881f71826 0xb041ce804d025a 0x24420f80050412)))) (q (q (q (w 0x1604884370f5a 0x9b201ac85b0725 0xf445e8404d8862 0x22e33f8b0c80d3) (w 0x63a048c02d0d49 0x29042a8410d82a2 0xabc23f84710352 0x22ac555812f16f6)) (q (w 0x2952088c61304d6 0x31cc2b086bd1a42 0x5463b48664827f 0x369a0c4c3970df5) (w 0xe242da418b872e 0x6a621488d6832f 0x6ce159838f061d 0x326a0d2c1a50555))) (q (q (w 0x13dc1e5831505b6 0xe7c2b283e30a86 0x32c2100c54d11d6 0x32ea0e0ca150382) (w 0x63a109c363193e 0x16344e3427b82aa 0xf64073841a8603 0x175c5d0431d8c12)) (q (w 0xb40658c64864b 0x6cc4f082e50796 0xb61cb82b3123a 0xf8c19f80c111c9) (w 0xd7e2ac8d7c8367 0x106a11cc2390f59 0x111207cc41101f2 0xe7605f837f8d42))))) (q (q (q (q (w 0x32a464382951819 0x24442c08b3b135a 0x1c6441743b18c26 0x131c1b543bb8e22) (w 0x104a197c32f0b16 0x1d0c100436b887e 0x98c316807b127a 0x9b6212826c8403)) (q (w 0x210a1e3c3e11449 0x109c26a822b106a 0x1f1c54643cb8cfa 0x7421383cb0456) (w 0xc3c00680908457 0x103c35b400d862a 0x14f468e85408123 0xf5601889ec8797))) (q (q (w 0x105a14bc2970f39 0xf9630282f90ed2 0xd461aa83510645 0x1ea21aac9af134d) (w 0x2a1f3c00b10ae 0x1a9c33043e990ae 0x101e0fb87a087e7 0xa207c5550005)) (q (w 0x78c37444318a8e 0x318415582af0526 0xdb421744399716 0x21541a1839a885f) (w 0xf0c14a829f1372 0x121421543c38b02 0x11c4558475087f 0x11663d387b10f5e)))) (q (q (q (w 0x19ca22fc3b709cd 0xcec3a8811b08d2 0xeac1db8cdb0b52 0x20c04a809703fa) (w 0xcea04ac03f0072 0x46e04583bf11be 0xcec0de84ff0e69 0x2743a883ab077e)) (q (w 0x11a462141fd84a6 0x20ec3a8819903a2 0x24c1db80ab022e 0x310a049c4a30012) (w 0x7fc0e883830ee2 0x20c04287510896 0x128c0fe8093012e 0x20e43e440938c06))) (q (q (w 0x7460cd80a50106 0x26d2024c0490265 0x243c0c187a10096 0x19bc33f87ab03da) (w 0x135c22f833a83fb 0x1eb42a781fd09a2 0xa6c0e981d51252 0x1e740ac817515ce)) (q (w 0x129c05541d38f52 0x48426884d70676 0xa2444380830536 0x25c03f89fc83fb) (w 0x20d203fc083014a 0xdf42098bff09f6 0x1e9420c807f0702 0xcec3d183ab008e)))))))) (q (q (q (q (q (q (q (w 0x47c24b84a70946 0x1eb4052808303fa 0x1adc49488870532 0xa24076812103a6) (w 0x1fe09982090092 0x20c05280090131 0xa6414d80830156 0x7fc04e4083910e)) (q (w 0x2fd433684ff0236 0x23e43d284d50086 0x153c3d180950006 0x5b43d68093050a) (w 0x24a418b8039007e 0x1ea403f80830462 0x484104879d0512 0x33fc02481330c06))) (q (q (w 0xfe099812f0f4e 0xbfc3d6885909f1 0x141c28183830cfa 0x135c1d5808d0b4e) (w 0x464235833b050a 0x2c05380a916fa 0x1eb2021c7a501d6 0x1fe2a780499252)) (q (w 0x20e3d180470091 0xf402280370126 0x1e7403f87a50086 0x128c04140378f52) (w 0xf467f8036807b 0x23c12840378f4a 0x188c17d867309fe 0x20ec14282350212)))) (q (q (q (w 0x254c136844b022e 0x147201ec08109aa 0x268404b83a70036 0x221c26a808d0b4e) (w 0x23c0ff8aa48037 0x6c47c867319fe 0x336c607808b0afa 0x8cc443803d092e)) (q (w 0x2c04081d110ea 0xdc26a80e701d2 0xfc3d386030512 0x48409980ed025e) (w 0x6e09981230f0a 0x1e1401bc1230ed9 0xfe5c987a6807b 0x14a400d404381ca))) (q (q (w 0x11645887a68037 0x1fe4758c69087d 0x1e74079845106cd 0x23629487a88107) (w 0x24e3ce808f8a9e 0x25649487ad19fe 0x22ac12e82a50105 0x8043d0409788da)) (q (w 0x116425c858d04da 0x20844e3846700fe 0x1e943d886130c56 0x261c5b7407f808e) (w 0x12c0ac84250e62 0x21440c2817f0f42 0x31cc242892d035a 0xa8415182931156))))) (q (q (q (q (w 0x25c03f8291052a 0x11c3d285290f52 0x2e4c67f879d0412 0x6c3d88095007a) (w 0xfc3d589290f5a 0x1fe09982890442 0x4b40d688510f41 0x31cc1a487ab125a)) (q (w 0xa8415182931156 0xd9a04bc7a3052a 0xa9404cc8510282 0x13428087a104ba) (w 0x25c41084b9098e 0x1e8c25186d30f4a 0x2e4c67f879d00fe 0xa2401b803d007e))) (q (q (w 0x1eb400d81330f62 0x232026c2211252 0xfc36987a50762 0x8843d88095007a) (w 0x4fa03fc01b009a 0xa5415082930abe 0x14a43d48b3b1ac6 0x7b43ae807f0f46)) (q (w 0x25467f879d009a 0xcea00dc01b0f62 0x1a1426784d31102 0x7b4041404d8a46) (w 0x4f43d2804d0f56 0xa2400d87af0502 0xf43d680950266 0x33fc494879d007e)))) (q (q (q (w 0x7b404c401b8442 0x1e843d68cff0f3a 0x12a416f8b0b084e 0xf609c87af0502) (w 0xc5c67f829d0139 0x13fc00580410076 0xf5c42f81050836 0x824267889107b6)) (q (w 0x254c4c38d530c12 0x1ebc14084a90272 0xcec04282328083 0x16bc09c803d0082) (w 0xa44529403d8f5e 0x24c15680f50306 0x1e7402d89290f5a 0xf43ac81f119fe))) (q (q (w 0xf6304801b0412 0x1065e780bd0f45 0x1360bf8141031d 0xf43c280410f5d) (w 0x1c1c1c582e0807b 0x297c364859d0396 0x6ac02783c30292 0x25ec0bf8183001e)) (q (w 0x7b42aa8c63048a 0x2dbc13d89868083 0x318c148804102b2 0x14a43d489eb04ba) (w 0x24a43ce87ad03da 0xfd401e87a719fe 0x12201ec01b0412 0x1ebc01e87a5027a)))))) (q (q (q (q (q (w 0x1065e787a2807b 0x143d0404999aa 0x335450687a3009f 0x3b40aa818f0502) (w 0x34c07480e70016 0x4f43d2801b0412 0x1fe49487ad0f3a 0x1f3a024c3cf0091)) (q (w 0xe3c3d081b3078a 0x12f42618cdf0666 0x13c427a87a30972 0x1e9423684b1095e) (w 0x12e43e74083827a 0x2834278833d0f42 0x27d44f688270666 0x1e9406080b319be))) (q (q (w 0x172c2cf8a68811b 0x3224428838503b6 0x14158889f0f42 0x31f404687a30a6a) (w 0x20c32485eb0c22 0xd9c3d881411312 0x1e7414083c1093a 0x1e9402487a70ad2)) (q (w 0x1263d680ed027a 0x262411b850d1315 0x28344f682db144e 0x2bc3d180050f42) (w 0x1243c28cd50172 0x14a42b482570f52 0x3b400d820900fe 0x1e7409e87a50c12)))) (q (q (q (w 0x1eac49487ad0126 0xf667f87af007a 0x7a2024c0570635 0x19fc163407f866e) (w 0x23610382fc8107 0x1052049c60916b9 0x4d425a409584ee 0x2663008760812f)) (q (w 0x27da04ec67f0e6d 0x1094127406f80de 0x2a62a58656814f 0x15d2055c67f0f69) (w 0x152c2ce40af858a 0x8609c80208167 0x110a05ec1c50381 0x162411240e7803a))) (q (q (w 0x3ae2ff83ca81d3 0x2dea003c0071a55 0x4d408e41058c26 0x45e16e832e8213) (w 0x1e7208dc1f90f39 0x8ec3ce411d83f6 0x4ce0fa879c825b 0x1e7203bc0770f39)) (q (w 0x5ac3ce406d80da 0x5560b4879c827f 0x1e720a5c14b0f39 0x1cc3ce414f829e) (w 0x5a60c8879c80e7 0x55a0b5c17702e9 0x5dc03e415782ee 0x5b60bb824280fb))))) (q (q (q (q (w 0x5d6139850918e5 0x146c28b81bb02ad 0x295c29d84a482ef 0x1d0c05886a1114e) (w 0x64601a885b017e 0x13d41b182070811 0x6b65a788128357 0x67a0b4c14b02d1)) (q (w 0x2ad208ec11d0266 0x19dc5e1413388f6 0x6ce382885c833f 0x420cbc583032d) (w 0x1a9438887050712 0x6ee02b8051115a 0x14720e0c477189d 0x5cc08141c59826))) (q (q (w 0x184024410382de 0x184c27b834107f6 0x1243868cee8093 0x1db42d78063098a) (w 0x1e841b8813d0f5e 0x18e05f8ade8093 0xdc4031855f1555 0x96434d41738c26)) (q (w 0x5cc5c280d7146a 0x184c024851503ce 0x4f43b687af0f42 0x59c00b80948093) (w 0xb645bc409587ea 0x157c23e80790306 0x4141f8829303da 0x184c13583571556)))) (q (q (q (w 0x31dc2a9813d0f5e 0x1e842d781b10092 0x4f41d887ae8093 0x31ea024c0490a8e) (w 0x1b2c36f80138026 0x59e1338c9c80f3 0x1dea0b9c87715f9 0x124c0b98aa70936)) (q (w 0x1cc036800a82e7 0x74616588fa8363 0x53e288814f0d39 0x74e3ee80051009) (w 0x55a0f3cc1f07d9 0xaf41d141e9872a 0x7e62578a0e83eb 0x1c620bbc5ef02ed))) (q (q (w 0x24842da41fb867e 0x23e462141fd83ca 0x8060aa883283ff 0x1c52112c2950601) (w 0x74a0bbc2c102ee 0x74e40185470a9a 0x190c146834f05d1 0x8ce30e856f1a82)) (q (w 0x8d62cd83730b9d 0x1f9a11dc0050c79 0x242c15b4243800a 0x9460118156849f) (w 0x180426a824916b5 0x28e47b80a28493 0x15e40a982c9139d 0x94e1d48d2282a7))))))) (q (q (w 0x18e40e83cd00c5 0x9660a5856d159d 0x52e2bb814b0a31 0x26a136c6a11ad1) (w 0x9ce243809b98ee 0x3605b83e10019 0x17ac59a8aad0821 0x9de300866d0cde)) (q (w 0x9ac23d81ab09e1 0x51c366873c84f7 0xa0602387a4828f 0xfe425483770a0d) (w 0xa1626a867907ee 0xfe41a9837b01ed 0x10a43d7867907ee 0xf789aa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,16174981321),(3,8117549285463603519621),(6,123616502397244664659386421),(8,97926828689898649003040838),(9,10773461521438949605416),(11,139102516093015),(12,544758906216522944908151144581),(13,426017),(14,2040039),(15,38387564173826530413551648),(16,77380661308244735986737297),(21,77380661375799829842083990),(22,18777455063629804117056425609992413237),(23,328784215422476295),(26,15089828494601804316697),(27,10200817693),(30,8321925145),(31,15033630753),(32,139103322169428),(33,123159731953697),(34,15033565217),(35,123703179010133),(36,7379269653164534194229),(38,56826081031180763581980710),(39,16174981192),(42,3800421132488487018521),(49,255044061059634071797563301913),(50,77380144799411771899355281),(52,1013428677844312221),(54,110510113611816),(55,7231862353554964619397),(57,110510113595432),(58,7933005261542140330129),(59,110510650499112),(60,14499703821029274386472),(61,224858516987950),(62,7379346223155702169641),(63,9334975827192111579276),(65,1148554810352214229),(68,631421964108098477984668860548),(69,1148550411231813822),(70,563003285842657312),(71,66527500337193),(72,77076954050753240528994470),(73,968371787560828991),(74,9334737114967692730421),(75,7969700589106730508421),(76,9445881515601102069975),(77,14227513384),(78,9408924968811891384480),(79,109959283810345),(81,633902378396466156728017879217),(82,103915459944500),(83,9445881507353758081184),(84,508963389318750249),(85,1148550411231879340),(86,14429667475),(87,8892312547007516442757),(89,508963388110790697),(94,572014334193311791),(99,69823015288879),(102,34156139369251540314693640),(108,9076811516241478590662),(110,10268893316),(111,8523395679932774555780),(112,9076653866060902113415),(115,77077876509571710413684926),(116,38388006967750691788636218),(117,77077544414125840653402246),(123,77077876473539614255292540),(124,9076798001593970114713),(125,9445746397716005126297),(129,8523170473009478852740),(130,69827377463343),(131,1085494518219399334),(132,7969700589106730516625),(134,103366039806004),(136,572025878662783001),(137,40878264097695863098152565067800059912),(139,572025879065714767),(141,97318390079528),(142,132503634845736),(146,29139809837073),(147,139646366220380),(150,2039848),(152,53330340814865),(153,563009333559468085),(158,16979533911),(159,127004801294376),(163,1643838055930699780),(165,139103388934184),(166,563017030140862524),(167,127007888285736),(168,1148550411634614487),(169,138002468020357),(170,15503515688),(171,774709854475821097),(178,27204041017111690512547879),(179,62126568153133),(180,792728653314195496),(181,1035923583015108649),(182,136349642825769),(184,1108018014988132550),(185,77077101647232625978974365),(186,38388006927186405009727496),(187,75263749797780328735481897),(188,468414498118631429),(195,131949516365897),(196,4612194978517903646793),(197,4464621033075992436809),(198,139102583955577),(199,103366039732276),(200,2535578525321350880366654837227545),(203,4169450606599632183369),(207,1148557009375305885),(210,4161118240),(212,1013431976379170969),(213,4612122919824219668512),(214,76171181631383852504711209),(216,110510717607976),(217,123314270901802012977987588),(218,563012078579982361),(219,563003285842878544),(220,68725986992181),(221,18777455033915313796304622396339535881),(222,120411020501149),(223,76171182140351087295832117),(224,309519165997558267717840388125),(226,1062970472634286244),(229,468430990793498671),(230,3320796782122099974150),(231,16979255381),(232,118211795427461),(233,8486511197329034125408),(235,954851641957425205),(236,9335174032860353568969),(242,4612194969170645196841),(243,76775054691295452928295118),(244,5152328795947258539200745335857193),(247,544997682218082321),(250,1085486271211053192),(251,14295834777),(252,1139528917520556189),(253,33853465129440271045009424),(254,1405117107468425925369971755242266612084359209),(255,1148548761762775212),(256,15503769640),(259,68725852823612),(260,1466420),(261,12550823988),(262,12013690932),(263,69823768090473734640025733),(265,4169459613798350053421),(266,1463717709329129476),(267,508966138500743209),(271,9335160511064878801074),(272,1253428),(273,14227513369),(274,69827377815599),(275,563017027187785773),(276,436895898267099168),(277,9408961005855583166655),(278,2292179711696996158189207577559084),(279,77078245453459833969295547),(281,77380661434359820882386996),(282,77380661380300130934710448),(283,4464440867097980248089),(284,983142),(285,76171219002310186616430697),(287,1013428677709635731),(288,16711360564),(289,1144046810798473288),(291,9335025395928023670917),(292,631418941572179510276503748808),(295,1148557009375469783),(296,887303695665373225),(297,77380661380305078199910573),(298,117655865196629),(299,139100167708724),(300,132506654711848),(301,118761685950597),(304,2109610787862814789968349610188870),(310,34154442039086787814539268),(313,1736744),(315,633902377621617325143594959038),(317,563003285439946784),(318,4612194978515151822873),(319,139100905914525),(320,123709420413013),(321,4612127419023585878035),(322,631425893449107672498221351069),(325,623988277988702335302706004021),(327,4990042280206309504225031604084886),(331,11073388584),(339,124257968168997),(367,68010194893611054184792209),(370,807168341448901064183173947460),(376,69827377619015),(377,436896997912944672),(378,8302007728900203028615),(379,16980295892),(382,563003286044237856),(388,8486403077402872586264),(395,1107994922492248199),(396,563017029201076269),(398,122060220711059),(399,172884214058004657791356654391719614857274),(400,1148555909863686345),(402,563017579560869933),(409,224306412503116),(410,68723033874464),(416,37783433377475084505653256),(419,4132561604457372418052),(422,1148557009375445044),(424,8744729581171271843976),(426,64987142393719795766599721),(427,572025878998401077),(428,1148557009375043636),(430,1139523419156750481),(431,4464440855001540378631),(432,468430991934496847),(434,7969898751338826875013),(436,38387896246746154290192452),(437,4564091872093495685051750840246422),(439,968384434159108228),(447,38385350312301467625635844),(454,4538394495273078022217),(457,224853684854790),(460,3837359656632179695633),(461,4575283464424686731308),(462,38385350312301468095496198),(463,1639371844329447468),(464,831929559901807477600748306448),(466,123709689569481),(471,1080990367828877417),(472,4686036006805034557527),(473,2535578531971291479010751478612009),(477,18611301549299293467516058235602255888),(483,68725181554747),(490,387348602160300036),(494,1008889885857849397),(498,628946386261009648188560425095),(499,7933005259341841858662),(500,8523364146484884848772),(504,563012079385419817),(505,53332153114692),(514,1148557008368713780),(515,14295441480),(517,1148544913740849359),(518,572010484829126688),(519,544997683157966889),(521,999917878962077846),(523,628947897159993720095716720790),(524,1013428127551529110),(533,38388006891177951707627582),(535,33854018585813373099032620),(536,544997684231725141),(540,1842042070140002336),(541,977347095474798616),(542,1153058410315129033),(544,40878588655868438485289975538365308936),(546,1819524072003149856),(548,4686036006255144190012),(549,77077913344508114605678737),(553,10469679129),(557,1008892088639291445),(558,1148541614467752086),(561,8302025744948517314766),(569,9408839394920943370390),(579,426024),(582,12839492374438441811996),(583,88255421988844984502124548),(585,1148536116775346377),(586,68722496970784),(588,8523395679382079217814),(591,1013431426824708302),(597,123155772473377),(601,38386973832960931631702041),(613,900782054391398432),(614,4649007398023202455628),(622,1148557008301646014),(625,123709488275657),(635,4686036001855420047430),(642,76473708756679523212951740),(647,26106183779),(658,15053106167432971141196),(659,2990397),(660,1892404),(661,4685981958111478079561),(662,631416522428970897253002395718),(665,468430990793367584),(668,139104932864213),(669,13429792697192867651637),(671,4132561602807366795308),(674,13429792702691700809772),(683,3837138962656105013255),(685,9445818456958035165357),(689,563012079989465129),(711,110621398517234025747955790),(713,572013783632502857),(715,9298167940976811319452),(716,8301994186211859808392),(726,15053106176229332672544),(728,51133398310982),(729,436896997912944662),(732,140203907670214),(742,468425493705203782),(746,67625804152854),(752,32946770778245046251143196),(760,140204713058492),(771,572025878663061551),(775,1153058410315030729),(783,68010268680581851062206621),(784,37480131907821365579317276),(794,171520924371698959144977193805692927156242),(800,9408924972110761762992),(803,126451958226985),(807,4685981958111276752969),(816,8322211925),(819,3837359664329499680776),(841,3837314620635906121735),(842,213856219611140),(843,216057591832582),(844,140204713124056),(847,213858904293420),(848,222652312633348),(849,9335137992515777699993),(850,224851335888900),(852,218258762801158),(853,4685909896117984157740),(854,1013427027301343385),(855,28412966872730374540148740),(856,3252501),(858,3350805),(859,1148522370530853014),(860,3252503),(861,123315045791160495952724012),(862,3320765255823988736044),(863,62126433706001),(864,3219739),(867,9445881521099398504638),(870,3252517),(872,3350821),(873,123709488275613),(875,1002769818758124531896023425049),(876,4464472393944773500953),(878,31435023117832311015792677),(879,216057927548972),(880,222656809082886),(881,72845455256526777952116878),(882,1040455223410811033),(883,222105241501740),(884,224854020571180),(886,18610672678221916912980718385530798089),(887,563017030140936269),(892,1153061708514443436),(896,3252549),(897,3318085),(900,3318087),(901,9408879933364702134444),(902,222657145061452),(904,217709342736460),(905,27381252195),(906,9187469457737461080260),(907,990887036851585181),(908,33853465129440271045066768),(909,563009333156831302),(910,3318097),(911,123314270987379752888311884),(912,3318109),(916,77078356160951921304854741),(917,192965498683396),(919,5922721114836959459402475278508036),(927,3285357),(930,117106310848599),(931,53330340872217),(932,40878446666603678975598469288791932976),(935,4685981958661636603974),(936,140202833862860),(937,1135039062661013700),(942,4686036006805034360880),(947,563003284903239712),(964,68725651234869),(970,1148538315999994006),(990,572025879400980509),(991,123709286195287),(992,74357239914028594380767382),(994,8486515701484524347494),(1002,3320765255823653019654),(1034,40878264097695863098152565068404097049),(1037,140203907670182),(1039,77380144799408472895103136),(1040,69827377741886),(1043,1837521980522930254),(1044,7315234848),(1045,110511187443849),(1048,463922444504735766),(1049,15503769766),(1051,1153060609606951132),(1054,51682885394454),(1055,121508518387858),(1056,567514580172357676),(1058,108312969494662),(1060,1148557009912430812),(1061,139103053717710),(1062,118761551593619),(1063,1148557009912299708),(1064,4464440855001540362265),(1066,4464621033075656753200),(1067,1040449724912705683),(1069,391835709717291015),(1070,97926828689894800309157892),(1071,9076811514592278274198),(1073,2875675),(1075,1639378441399410732),(1077,563003285440143392),(1080,120960709206169),(1083,121510330744989),(1086,7969961826475842797703),(1087,1841985443277717510),(1089,972894631259349149),(1090,12013584516),(1091,17114325164),(1094,69825498669118),(1097,139103053660317),(1100,118207768879236),(1103,119861063303365),(1104,122060220833945),(1106,7933005263191407771793),(1107,218254266122244),(1109,69827377725500),(1110,1787969185918369801),(1112,9664471073),(1114,120960776315013),(1115,69827377725493),(1119,10469679157),(1124,900803498021822473),(1126,3136207730449156767750),(1128,3320792278522472734724),(1131,999917878962176153),(1132,572010484829143110),(1139,12013912236),(1140,1139534415614607388),(1141,69827377856604),(1143,9408924972110023606472),(1146,508960090381426720),(1151,563003283896442905),(1154,83015275585544),(1155,9408979007059282010313),(1157,1148557009375387855),(1158,4169401049959085973529),(1159,4169292949822187552793),(1161,508960090515644448),(1162,62128917299217),(1167,10201243701),(1168,38085258954455229361668140),(1170,391853301903335431),(1172,2039860),(1173,572010485164662857),(1174,4132561606655657492524),(1175,4132561614353581309996),(1181,53332488560657),(1182,217707194990636),(1183,1013428677709635717),(1185,68725651431484),(1187,572010485164728352),(1188,9335174030109628235964),(1198,140204713058535),(1199,1013422626637553797),(1205,9445746397715198877729),(1206,38387896282777701094899756),(1209,9371959420870940672028),(1212,32988570296345),(1213,3837251556495415623705),(1214,4058752127208035762198),(1218,118761685827731),(1219,14429642884),(1220,3837386660635610390535),(1225,24741763350557),(1231,118761551593565),(1235,1035937873579024425),(1238,572025879736934494),(1239,127008023036070),(1241,463918595878494230),(1245,131951059410985),(1248,1139534415280120018),(1249,132506319429833),(1251,69827377872958),(1252,77380661402831873436532908),(1254,1080973869852729385),(1256,14647106647829904506884),(1258,62126567981073),(1260,9445872506201682968733),(1261,436899197472735261),(1262,508960090381426713),(1263,3136320334185749331972),(1268,4685972947612547407904),(1269,62126433837088),(1270,387322213545590788),(1271,4575283472122610548780),(1272,53332421550148),(1274,572010485097603104),(1277,1148540514956067020),(1285,508960090381459488),(1286,328785314934104086),(1289,9408965508355497582782),(1291,69825296998447),(1294,9076798001594171465878),(1296,9408979020803647135934),(1297,68725651152941),(1298,8389361723),(1299,468430992672219143),(1300,3837386691975651647561),(1306,8523595835),(1308,120960709206212),(1312,69827377455136),(1314,3099287206958534279172),(1317,69826370846779),(1320,1148557009375428796),(1323,222105241526313),(1324,69822209974304),(1325,132506655146159),(1327,567488191557648428),(1330,38386863166017186210103340),(1332,9335115471767049961629),(1334,116004651442244),(1339,1824027674583752780),(1340,1783495277937418316),(1341,136903963369685),(1343,68725987065885),(1345,981902929958609095),(1346,118211795820677),(1351,999917878962102407),(1353,8117490733720645378193),(1356,140204444623064),(1365,68727664902197),(1376,508963389319012425),(1384,15839584452),(1390,1842020078028251140),(1393,123709823819977),(1394,123709823836373),(1397,563003285842878496),(1398,4612194978516762697760),(1399,68725651120160),(1402,1126035162276708530),(1403,119685870012375052243550249),(1405,77380144799411771899830473),(1406,990910679573143685),(1408,468414496172703761),(1419,9076770979996205965462),(1420,1121518367436087446),(1422,118761551708365),(1423,53330475032593),(1426,9076798002144061571207),(1427,136905372737751),(1428,139104396001444),(1429,1080990367828746281),(1435,123709353959581),(1437,572025879736934462),(1441,118761551634579),(1444,508967238012313617),(1447,508967238012370985),(1459,1067415241073754160),(1461,436891499951816733),(1474,69825095983126),(1475,1148550411634393254),(1476,1153058410315129045),(1477,69822142816288),(1478,88859885128367218314510342),(1480,37783433377475084505653318),(1482,224855832567814),(1483,563003285440069692),(1486,563017029805056045),(1490,1148541614467629209),(1492,14430150857),(1497,572025879535558743),(1498,8389492795),(1503,1139548160853287132),(1510,77380144799411771630887057),(1512,1013428677710069917),(1515,68727060406304),(1519,463918595274121235),(1524,1324083581899038729),(1526,31133160660864922755940356),(1527,4649011904371877331020),(1528,8117526774615044055237),(1532,222105442885678),(1537,508963937866604583),(1538,307043285955930541509908742220),(1539,8191327264454791602311),(1545,124809335447748),(1546,53332622811168),(1547,1139547611097399511),(1552,3837386691974174941191),(1554,66498963705999737574629509),(1560,122060287959187),(1561,1153060609002700976),(1563,29017651170518961356374044),(1564,572004986935435337),(1566,9076838540038265684103),(1570,27203967239142594794635270),(1573,963883583378350217),(1576,563000534983155748),(1577,31434395815932269334568977),(1578,53330475188249),(1585,53330475089945),(1588,68726725238869),(1589,3837251556495415607321),(1592,3837161484502868164616),(1593,69827377856572),(1595,1253416),(1597,68723436593188),(1601,2140043011473245519876),(1602,3837359658831538552840),(1603,8523726907),(1604,3837283095438514528281),(1606,62126568210473),(1610,68726724976693),(1616,508967238012370989),(1620,4612235519711716900941),(1621,222109872152620),(1624,554003234286264358),(1625,468430992672546863),(1627,57177826205701),(1629,508963938873499696),(1636,15053115172981817532478),(1639,572025877991931983),(1642,10470228053),(1643,68725584339004),(1645,123709890871453),(1653,13195683086340),(1655,1819524076835577909),(1666,76473450434699700238286993),(1668,1153060607593136285),(1671,572025878663061566),(1673,132504910110884),(1674,139104396042404),(1675,5192928284427686408865239228973212),(1676,69521204585161854402232454),(1679,31435871780652443064893447),(1680,37782363340203724858834988),(1683,4169459613798484017169),(1699,9445872508950931685533),(1703,1148557009375174813),(1707,436900846203306001),(1708,2039832),(1709,16710803509),(1718,222854899623056136559195734025),(1721,4169401049959085973511),(1722,4169459609948582707241),(1723,1819524076029780000),(1724,17114652847),(1725,122608030015634),(1728,53330340872221),(1736,138001461330070),(1743,1013427027636789384),(1748,10469416985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a144c1390eb1 0x16dc2ec83050c5a 0x161465985330b7a 0x9bc150829f14be) (w 0x51c2a2428d84c6 0xa661a88504828f 0x1be20f8c1f11a4d 0xcec32584d90ae2)) (q (w 0x353c33b890b1126 0x51c63d419f833e 0x70c05f8a5f0c2e 0x4bc19a87470556) (w 0x4a44ed414784d6 0x1c2c2f980908537 0x35e4288814b110e 0x1eba048c1551066))) (q (q (w 0x4c374414b85ee 0x16b419a81e10da2 0x4e135812f0e8e 0xd7a0f0c1551035) (w 0x2cc466415f82be 0x97c0f6839702be 0xa4464681670f52 0x35d42bf861d0ce6)) (q (w 0x160c0e6416783da 0x1ea4237847902be 0x35d40b384b909de 0x1e8430081ed072e) (w 0x59e13987a70f56 0x21c12e8c250049 0xabc258822f057e 0x2a0c173836f1056)))) (q (q (q (w 0x1d461884131376 0x10b43ca861d04e6 0x39403a804501ca 0xe2c4f7822c804b) (w 0x13cc133825f08de 0x7b431589eb09e2 0xd7445840458aaa 0x136c19d833d008a)) (q (w 0x1e543c280250972 0x10b413980c901ca 0x1eac48f87a902ce 0x960e787a50f4e) (w 0x22c2022c1b90f5d 0x1db40908043114a 0x10e3d780c304f6 0x963d380250089))) (q (q (w 0x1e82022c2db1ae5 0x21e25c87af0312 0x920b3ca2713d9 0x7540b540f781ee) (w 0x5ae18b86730d6e 0x17cc0b582910ac5 0x2e940d480e50bd6 0x3dc01284d50c02)) (q (w 0x3de3d5891f04e6 0x9607b82810049 0x32ec0bf81c91241 0x157428240f79aea) (w 0x15fc6ba87a682d7 0x7b4646829101ce 0x13bc10d80f681cf 0x85c2ae850508da))))) (q (q (q (q (w 0x1484326860b072e 0x9cc0f68555004a 0x1e9c12f826704ba 0x1e84139802501ce) (w 0x39e07280250932 0x2a4a03fc21100fd 0x5bc13f80f7826a 0xa44042807f0d6e)) (q (w 0x27ac64681211162 0xe5c0b5821680ff 0x2162aa87a70c16 0x10b442b882b0531) (w 0x97404287a105da 0x3243c2889300fe 0x9cc012860b0f4e 0x136c26c833b01ca))) (q (q (w 0xaa03fc7af01ce 0x18ac2b186910522 0x21a015c0e50c16 0xac31587a70086) (w 0x1b72015c27300fe 0x532021c21d07c2 0x244a03fc2650c2e 0xac48f4085807e)) (q (w 0x257c45f402b8f56 0x1b9407287950676 0x9421480df0852 0x1e9448f802b09aa) (w 0x1e92012c273081e 0x943d5402b881e 0x1db2043c221004b 0x149c13c40df807a)))) (q (q (q (w 0x37a073c1af0ace 0x39a06fc025010e 0x15fc42a85b70686 0xab414882451426) (w 0x39e0f6855513d6 0x13652f81c70099 0xa4425c866d0bda 0x27ac15684f104ba)) (q (w 0x7b4300864d17ae 0x6c23d8555144a 0x37c315860b0d22 0x37e3d38273004a) (w 0x82c1918845031d 0x125c27e883f1506 0x43208ac11f022a 0x1e541b540a5814a))) (q (q (w 0xa344f5410d89aa 0x6c3d487a1055a 0x1ebc012864d03da 0x9cc06f8555050a) (w 0x4540408758829b 0x3d412e804b00b6 0x6c618898713d6 0x187c08680d3151e)) (q (w 0x1db40a68425014e 0x37c26a8273004a 0x21c66a405b810e 0x16e012852900b6) (w 0x297a040c0870ed9 0x98c137828918a6 0x48432689eb055a 0x4e44dd803d0aaa)))))) (q (q (q (q (q (w 0x20402d802508a6 0x16e3d5827301be 0x202a015c2730056 0x1fec001854f0a52) (w 0x9cc012805b0056 0x11fc50540258f46 0x16e12f88408057 0xe5c60181b702c9)) (q (w 0x143c14186948103 0x51415c86ff0d3e 0x204487818103be 0xb5c1cb81e500c2) (w 0x3340fe408185b2 0x2042af8c95010f 0x2434644866705ae 0x1cba040c39700c2))) (q (q (w 0x9bc368807b196e 0x318c09787470b5a 0x27aa03dc55503da 0x29e1f8826f0036) (w 0x3362b1801b0559 0x1e1206fc34d0049 0x4363d287af033e 0x4341348d810f4d)) (q (w 0x294208ac661004a 0x37c157825d1a2e 0x1ebc094810b0cee 0x198401287a7021a) (w 0xd7c34a40df822a 0xd1c52f8739038e 0xf1c0998143073e 0x2dc4a183e318a2)))) (q (q (q (w 0x1934135847b0196 0x37c13980250b5e 0xc341a341158f4e 0x60c4f88c69001e) (w 0xd8c0e384cd02fe 0x2bbc43584f114be 0x1934512801b09ea 0x11ec13980250b5e)) (q (w 0x23c06f811507ea 0x9ca047c11504e6 0x23c12a85290c8e 0x27ea047c7a7022a) (w 0x19dc510890b0466 0x18da06fc7af0c02 0x45623d8b97073e 0x18cc31884851259))) (q (q (w 0x25ec0ac86b68273 0x270c0a987e5130e 0xcec3c085ed0bd2 0x1be42f586230352) (w 0x180426e84d50cda 0x9404582730cfe 0x11c3d2808f0522 0x25ac319414d811e)) (q (w 0x112c3c24153855e 0x11b457d80fb1192 0x1b443a185650c5e 0x5fc0c1800f0292) (w 0x9c41318a5f038e 0x16bc326815304d6 0xcf4308814d04e6 0x19b4311833b076a))))) (q (q (q (q (w 0x22c33f84d50c02 0x3e012808f0522 0x190207dc281011d 0x19fc2ca86c70146) (w 0x3c07d40a38772 0x19b419089a6801f 0x9cc30084d502a2 0x22e012808b0cfe)) (q (w 0x22c3e280a30fb5 0x94139854f0ab2 0x180426a89c88117 0x3c0d087a50cfe) (w 0xa4404780470116 0x9ac00d400f804a 0x9742f880248117 0x23e3d7800f0552))) (q (q (w 0x23c156808b0551 0x14fc5cb400f801e 0x22e135807f0266 0x324001810d0049) (w 0x1d60728074811f 0x24bc0be82d30621 0x28941e38c7b0692 0x9ac66b81e3176a)) (q (w 0x1aa42e98c208147 0x774051893d0272 0xf72051c26b03c6 0x1e4405187dd00ea) (w 0x32404588030ec6 0x78c0ee81eb0b5e 0x9cc0078025011e 0x22e01280df00eb)))) (q (q (q (w 0x22c44383590f5d 0x1aea03ac075004a 0x21ac27a83a1070e 0x1c7439c8115054a) (w 0x2894373869f0dd2 0x78c3d3808b88f6 0x7ac01285af03ba 0x1e9403a800f04e6)) (q (w 0x19dc61940758006 0x23c045880c811f 0x7740f18765077a 0x153c4d3880303d6) (w 0x942d7827300ea 0x22a03ac00f03b6 0x11ec51181eb03ba 0x944ae87ae8117))) (q (q (w 0x9cc007808b00ea 0x1d63d380250b5e 0x1ebc03a824f0049 0x22e03a80470f4a) (w 0x1e2c032ccdb00c9 0x3c0ed875f04a6 0x1d426a80250cfe 0x1d940328792811f)) (q (w 0x16bc129808f0146 0x7ac012867f03b6 0x9cc03a84d5001e 0x2ac2ad808b0192) (w 0x9433f800f03b6 0x29466a406580ea 0x19405582090442 0x1d2032c075004a))))))) (q (q (q (q (q (q (w 0x196032802502a2 0x5443ef855b0155 0x9cc032854f0ab2 0x1d433f800f03b6) (w 0x1e8c03a8281004a 0x1960ee8190801f 0x284c14880b104d9 0x1441a485b50afe)) (q (w 0x3c1e8811300ae 0x1cfc43340578c02 0xc2c482847280eb 0x174376408b859e) (w 0x23e381801080bb 0xc8a051c41f120d 0x165c1b7800b00da 0x2a141f5884d10ee))) (q (q (w 0xcec15d841f07a2 0x1db2036c6910132 0x1dca04cc00f1142 0x12e463b877d010a) (w 0x21663b87790132 0x160c10980750e45 0x2ec3108491032e 0x23d41cb844f00ae)) (q (w 0xf7c3d087a91226 0x18ac1d7812f001e 0x2143d584870c3a 0x2c416981ba80af) (w 0x1ea43d78767099a 0x23d41cb844f0226 0x18041ef864d1226 0x4bc1fa800f07a2)))) (q (q (q (w 0x15c3d584870f42 0x132a02bc085075e 0x15c3d5812f0972 0x1b202bc7a7010a) (w 0x15c05184930c16 0x18043944057801e 0x29fc24181aa80db 0x22c0bc407584e2)) (q (w 0xf7c07a8113148a 0x21600783d10c02 0x261c20e893f1b51 0x15c007845d0132) (w 0x4a403a4057890e 0x28e44f8a3880eb 0x106c35b82f91109 0x2960aa8601130e))) (q (q (w 0x2463d7809100ad 0x23fc148814f0149 0x3c04c805707a2 0x261a048c0910f4e) (w 0x15c048845d029e 0x4fc61e4091801e 0x188c57a820d0016 0x1444205851b113e)) (q (w 0x15c048814f052e 0x15e00783d10c02 0x107c0b988831505 0x296002800e8123) (w 0x15c055c06d0f5d 0xe643b640df801e 0x24ec2368a390562 0x3ec0a3877281f7))))) (q (q (q (q (w 0x193403c86eb03e6 0xabc15581c3001e 0x16bc01f833504d6 0x37c00788a100ae) (w 0x6544978c9480f3 0x1e603c87a681bf 0xe14007899f09e9 0xcac1de84ab08b6)) (q (w 0x2c04882c300e6 0x107c59284111862 0x15c1e8860100f2 0xc22039c00f1142) (w 0x8ec0e980a5028e 0x15c03685af0c9a 0x784039800f1142 0x8d2036c48700ae))) (q (q (w 0x166c3348625023a 0x107427183d10492 0x1b40a8867f0c02 0x205202bc00f00ae) (w 0x1e84036c397025e 0x27341e886010eda 0x1eac02b800f1142 0x287412d898680e7)) (q (w 0x3c3008073083e 0x3c05580738f4e 0xe1c468823680f3 0x20540458767011a) (w 0x1804135812f017e 0x156400783d107be 0x228403c876d00ae 0x1cc00287a1001e)))) (q (q (q (w 0x14b2039c7a7001e 0x22c0698257110e 0x6c286881501ea 0x1b4409880b080a) (w 0x18043b680610a52 0x82400788a107a2 0x3c05580570ab2 0x9144c98a5e80db)) (q (w 0x7b463180a901ce 0x1f8428687df13d6 0xd3420285290036 0x1b43f287730c3a) (w 0x3c1e8864d1142 0x3c5d4807300ae 0x1e635a870480db 0x22c000885d01a2))) (q (q (w 0x205450680850142 0xf7c300801b00ea 0x1842ac800f07a2 0x1cc036809900ae) (w 0x1e9c0078ba90f42 0x8dc15883ee80db 0x107402b83d10132 0x3c30080d9059e)) (q (w 0x1b427187a100da 0x108c58e4057801e 0x28a036c76d07a2 0x3a039c4f108da) (w 0x136c26c833b00da 0x4bc039406d80ae 0x136c25c800f00da 0x13543d3805709b2)))))) (q (q (q (q (q (w 0x1b63d8805780ae 0x29946558a170559 0xb6c68f40738e1a 0x8742eb85db0b1e) (w 0xabc5ca83e10346 0xccc278807304ce 0x13cc1c3870d0e96 0xf8a039c22913ea)) (q (w 0x1644ef8333001a 0xc3c18a833d05a6 0x8c15882cd13e2 0x115a011c5190a2e) (w 0x292c12584bd08de 0xe6c4f789df0c36 0x5ec18a82b3056a 0x8c2868ac10a5e))) (q (q (w 0x35d40c58ca10aba 0xe5c02285810166 0x1b43d5809b0f52 0xc7c0c440238f42) (w 0x24ac3d58613072e 0x11623d807f11d6 0x8e03680230f42 0x1665a788410ac5)) (q (w 0x14440f683e10e91 0x18142368d0902de 0x7b4220407f872e 0x3014354857f00a6) (w 0x13bc01684bd14f2 0xe5c28885211256 0x182c347807e805b 0xfd401684e500ae)))) (q (q (q (w 0x26c036862b0c0a 0x34413407f8046 0x6b42c3802d010b 0x26c03f8045072e) (w 0x1b4011860507ea 0x19440f840238f56 0x1e82016c915163e 0x2c02011c8bf0046)) (q (w 0x209a022c1310436 0x1fe26184e90872 0x32c2045c58b0109 0x194c15085d70086) (w 0x1cc276808b0cb2 0x10e4199404380fe 0x22e25e838f09d6 0x2361878d6d0625))) (q (q (w 0xb6c07c8c4514d9 0x12f4045808d059e 0x24649580b70972 0x1c4452b815f0d51) (w 0x1aa436140998e1a 0x115c15180ff02be 0x2641e48619111a 0x1cc51a84ef071e)) (q (w 0x10c05b892b0122 0x26c02287588087 0x1cc2768084808b 0x1aa457b408580fe) (w 0xb542eb82950542 0x3418783691992 0x28d4276808507c2 0x3623c807f00e6))))) (q (q (q (q (w 0x2c0c0814100dd 0x311418380270066 0xc741e283e30562 0x22c04682cf0836) (w 0x39430484b9097a 0x6140a18a64804f 0x1aa41af805302b6 0x28d4386871114ae)) (q (w 0xc340a181848067 0x22344f8896d0546 0x13bc1c780330c32 0x2dc495802700e6) (w 0x26c0218045001a 0x1b408580230b5e 0x22fc3d0891f0c12 0x1c0c15c8368801b))) (q (q (w 0x31ec3a08145125e 0x184c0ca8c950a76 0x1eb2011c47108fe 0xbc2984027825a) (w 0x11b453d87a28067 0x94428b40438f5a 0x15a441b85e91652 0x14e6a38199008b)) (q (w 0x10e3d68d5b0085 0x2d3a022c6810089 0xb6c3ea406f870a 0x134c231407385a6) (w 0x10643e0407f899e 0xbb41074085884a 0x344c03881e88117 0xf64084408d83ea)))) (q (q (q (w 0x10a417a4091851e 0x1a621480688133 0x2ae3b684210445 0x2ce0ae80bd0305) (w 0x23d2055c0ab0f59 0x1db409787ab0086 0x25cc53d40b78f42 0x1e9a06cc8b70176)) (q (w 0x1fa073c3d11382 0x36203fc4d3093e 0x1ebc3d387ad0086 0x36605b80ab01ce) (w 0x1dac3d782751155 0x1de453d84a30942 0x2dc02180d90f06 0x3663b682230f5a))) (q (q (w 0x9da05bc0b70f4d 0x7426a867d0456 0x1eb405580d9016e 0x1fe03f88a08157) (w 0x2ae3d6823d0155 0x2ac3b68ba90445 0x9ac09887588157 0x1eb411e80aa816f)) (q (w 0x203c45b880c8157 0x2c5c24d84e081b3 0x34c53d879b1632 0x1ebc45b8a0d0176) (w 0x305c1e88b270bf6 0x4b43d0812f0842 0x1db41118b270f4e 0x10e05587ad0086)))))))) (q (q (q (q (q (q (q (w 0x10c11184211531 0x10e3b687ad0156 0x2ac02180050445 0x10e3d6823d0eda) (w 0x24941c985b30665 0xccc02883928157 0x4bc57585b30626 0x12fc3ea40d385ae)) (q (w 0x14f2073c12f15d6 0x1f5207cc51102aa 0x24942798593071e 0x3ee09782f30982) (w 0x18c2086c12f1419 0x44e30988ab0bc2 0x304a08ac2931905 0x2e1c29e85ef17e2))) (q (q (w 0x476301859502aa 0x10d440f87511799 0x422096c13b0cfe 0xce400380dd047e) (w 0x1e3568435026e 0x1e02084c0430f49 0xdc4f5413383ee 0x9c3d6823d04d2)) (q (w 0x5da01bc7850f56 0x103209dc437048e 0x1d4a09fc397025e 0xb0419587150bde) (w 0x9744f54145886e 0x4bc09f880f109e 0x4ec3ef414d803a 0x536257801d029a)))) (q (q (q (w 0x1e820a8c2d71219 0x12bc0a681510276 0x1eb402187a5006e 0x2bf40bb413b804e) (w 0x1e9c09d87ae829b 0x1eb411e87828277 0x12bc0a687a082a3 0x9c3d680370876)) (q (w 0x4ec02187a50cc2 0x5445b3884882a7 0x152c0a9852b072e 0x1e9401b84af0472) (w 0x1e9c01381ed0f5a 0x1f9209dc0430276 0x4ec3d741338266 0x4ec021814a8277))) (q (q (w 0x14e43d7413b8f56 0x19843d187ad0276 0x21da09dc0430f4a 0x5141938d1905d6) (w 0x741608b430362 0x35c0734145886e 0x15241cb8aed01a6 0x8e43d0812f0276)) (q (w 0x51409784cb0212 0x18ac01b87ad0086 0x34e3d587a70276 0x1e9c069827d0275) (w 0x35643d640d38f56 0x131408940d381a6 0x1bc28140e7898e 0x1ec42c0864f0972))))) (q (q (q (q (w 0x128c13586bf0512 0x19f4010875880df 0x10cc25186bf00de 0x1e84135801d1656) (w 0xdc09d81090472 0x863d6802701a6 0x22d428c871702ad 0x10cc25183ed0bde)) (q (w 0x1db42518137037e 0x4ec31580270042 0x8601b80d30f5a 0x18ac01b80430289) (w 0x53401087ad0276 0x128c3d684330042 0x88c3d5803701a6 0xcca010c7ad1ab2))) (q (q (w 0x111c34c40378ece 0x1e82037c7f30fea 0x2fb420140d38c1e 0x11fc17e80bf0162) (w 0x14a09dc4c1128e 0x1e4c0108681095e 0x1eb400e80270176 0x2ac06a837e80a7)) (q (w 0x36423f8471017e 0x4bc4928053101a 0x1eb400e864d004e 0x1a1c5c440538212) (w 0x7402988030157 0x14e3d685fd0042 0x7402980050fbd 0x112029c7ad0042)))) (q (q (q (w 0x12bc4ec8045850e 0x842b487ad0d02 0x2fc08a82aa81b3 0x1e4208ac26912f2) (w 0x17f401380d91712 0x51601087ad0d02 0x283406a80d7022a 0x424013805301f6)) (q (w 0x4540918144822b 0x456084805301f6 0x283406a80d70739 0x39c077883081ab) (w 0x1ebc13580d50246 0x3ec1ef811501ab 0x39e084802700a6 0x1e2a08ac2690965))) (q (q (w 0x9c01081d901b2 0x2eca091c7ad0bfa 0x11fc56e83330b16 0x4ec4a382fd017e) (w 0x4ee260812f0fca 0x9c08a80e70245 0x1409d41158212 0x39c0298021022a)) (q (w 0x2ac3ee40538212 0x840738053000a 0xe72029c7ad0bfa 0x9c097885b0162) (w 0x1a1c21e40e78212 0x1e344748044822b 0x252405d80210f5a 0x1eb418180270042)))))) (q (q (q (q (q (w 0x35402980e70fd6 0x14c3d6801d0fda 0x30c013810901ce 0x1f6408a87ea803b) (w 0x14c3d685fd0042 0x76061801d01ce 0x1eba01bcadd006d 0x116013878501b2)) (q (w 0x43405f82f3006d 0x11201bc12f15d6 0x42401380370176 0x1eb4021803700de) (w 0x1394181801d01da 0x2022013c109004e 0x1e9a021c7f50156 0x17f400e80430106))) (q (q (w 0x9e3d680270042 0x1e8a021c1c90a61 0x1fd2013c0c3004e 0x8400e80270486) (w 0x17f401380d2803b 0x1eb4010801d0cf6 0x1eb46ac80c30f46 0x1c241a282e4803b)) (q (w 0x244c6bb801f0986 0x4bc1cb89dd027e 0x1ec400e81870f56 0x62c1a4801e8043) (w 0x742c089dd1226 0x843d887ab025e 0x1e8a00fc76d0f4e 0x15c0c6400d801a)))) (q (q (q (w 0x7c3d7801d004a 0x7402b87a48043 0x1eac010801f0026 0x8404087a4804f) (w 0x15c01283df0c9a 0x740138559003e 0xf345f7401f8f56 0x7e00f87a68043)) (q (w 0x9e16883890db1 0x1e1200fc01f0ed9 0x2ec1e8841d17a2 0x11600f82230f4a) (w 0x1a84029c2db10b9 0x20604a87ae80df 0xc0c00e80490f61 0x3c40d94049808a))) (q (q (w 0x1c444e883108107 0xc1a0809591a2 0x21a055c01d0aa6 0x25430b83910abe) (w 0x1842a980030156 0x2172013c01d004e 0x1d140124087842a 0x25600e80450092)) (q (w 0x2d244ea826700b5 0x742a9812b0d7e 0x1c2c08d816880b7 0x312c004808907a6) (w 0x8040758d790b42 0x17fc288814f01f2 0x1afc3ab408982aa 0x16c3ac40ab84d6))))) (q (q (q (q (w 0x2243d4405b8c9a 0x941fa830300b6 0x9600e80450092 0xffc2ef8add0e25) (w 0x9c30a83cd040e 0x74428821b0432 0x940f680b1017e 0x25402280490c9a)) (q (w 0x160c5c88c36804b 0x25f42ea82071286 0x154c00188311366 0x21a013c01d05ae) (w 0x2fc041404981e2 0x2ec01380d70726 0xb5c2a9800304d6 0x11400f84e5003a))) (q (q (w 0x1db43d58025012a 0x10040108402803f 0x60c1af830b19d6 0x297c1c48391038e) (w 0x32dc2b183f100b2 0x72010c01d03da 0x9e3d2802580da 0xc42022c06d0f49)) (q (w 0x87a02dc0f507aa 0x9640518a5b11ce 0x55408386050a22 0x5543d781071096) (w 0x26c3d2801f0f52 0x26ba036c01d0102 0x60411b8159059e 0x345456881410562)))) (q (q (q (w 0x7403085590ad2 0x1b400f87a90f4a 0x1b600e80810f5e 0x1b4040c1110f4d) (w 0x22ac2368ae48107 0x1e9406187a304d6 0x44a041c08300da 0x3bc2ee8b851872)) (q (w 0x1b5c6558335044e 0x22ac1a483570176 0x13943098aab04d6 0x1b404180c30102) (w 0x1ec2043c0270107 0x7c3d481e10106 0x1960328c708113 0x1e14251809d11dd))) (q (q (w 0x19409087b1001e 0x2ec3d480370f4e 0xfd4044855900c2 0xc0c0368083010e) (w 0xde00e801f0b5e 0x19605e829518c5 0x321402d87030571 0x1d1c62a805d1956)) (q (w 0x4bc05880bf0186 0x16e00e854d00ca 0x1c0c35088ad00a5 0x97c5fc8053927a) (w 0x2c405f80c300b6 0x16e00e854d00ca 0x2e34297830b13d1 0x14434b86d502c6))))))) (q (q (q (q (q (q (w 0x3d2036c01d0a9a 0x8742ed806d02ce 0x99c0d287470346 0x4bc05880bf00b6) (w 0x16e00e854d00ca 0x174032c70300dd 0xaac15782951956 0x1154080405d8a9a)) (q (w 0x80c51a861b049a 0x7cc37586c10dbe 0xaa405e806d8552 0x4ac07980651956) (w 0x30c00e854d00ba 0x1be05880bb017e 0x14e2a680530dcd 0x153402980bd14b1))) (q (q (w 0x1cac2644083803a 0x18646588a2902c2 0x163432c86550ba6 0x3cc150806517f2) (w 0x1534037825f0106 0x2c405f80c3003a 0x97c041406f80b6 0xd2c22b80728107)) (q (w 0x14bc183830b0ca2 0x12345f48b8d01fe 0x1c9c36a86c301ea 0xe4c34b88a713da) (w 0x2fc061801d0a9a 0xca039c0b10176 0x176c2ee807305b6 0x68c0d3821d0bae)))) (q (q (q (w 0x15340d282af1052 0x741338193032a 0x1ebc020803e8067 0x30c03780330f4a) (w 0x7c2d7803700b6 0x89452080528067 0x1b40328caa8083 0x1534020812b01e6)) (q (w 0x2fc13580c3044a 0x10600e80b10176 0x1e9401f8ae50f45 0x11b40618041066a) (w 0xdc019826b1156 0x9e013801f0b5e 0xce00e808300b9 0x8742ee80491365))) (q (q (w 0xcc13382af0346 0x153400180bf17be 0x7ea019c01d05ae 0x20c41888313098e) (w 0xcc09580ef01e6 0x15342d7859301f6 0x2172019c01d05ae 0x1b3c34a870300a2)) (q (w 0x10c31a403f8d92 0x25f42ec83cd06da 0xb5c2a688311366 0x2fc024801d17be) (w 0xb5c2d780330083 0x9c00e854d0006 0x1b9a013c037003e 0x18400e854d00ca))))) (q (q (q (q (w 0xce05880bf0186 0x115426488630201 0x321c62a824d0b16 0x80c51a82930c36) (w 0x78c635404384be 0x2cc02180330286 0x2ec030801d0a9a 0xdc00e80450162)) (q (w 0x4ac01a4033804e 0x164c26083330e32 0x15419f80630b5e 0xb5c2a686d906c2) (w 0xb5c0018041003a 0xdc2a680270066 0x1db400f85af003a 0x250c2e68260803f))) (q (q (w 0xc16b88311366 0x2362013c01d0a9a 0x1e22019c6130632 0x1b9c00e85590046) (w 0x742ac80030c0e 0x17c05986bc8047 0x156427b83bb01be 0x13dc3868023003a)) (q (w 0x15640018593022e 0x1c7a011c2d7003a 0xc49680110e36 0x1ba438282d7003a) (w 0x1d041b0808e8023 0x17342d8853b125e 0x15640018789192a 0xeea01ac2d7003a)))) (q (q (q (w 0x8c0ba803300be 0xc2c9811709ee 0x8e16b801d0ab2 0xce0ee81cb0551) (w 0x1d3431985910719 0x44374832d0b9a 0xb5c00e8559006a 0x29dc6ab40118046)) (q (w 0x1e12011cbf90d7a 0xd611180bb03f2 0x1e9401a801f0f41 0x5b201ac01d027a) (w 0x138c3d140378c16 0xd601a87ae8083 0x15c3f340438222 0x15c3c740518fb6))) (q (q (w 0x10c02240538f36 0x3c3fa405b803a 0x16c009814680bb 0x1eaa009c0350086) (w 0x2ea43d24043823a 0x17e23f852480b7 0x2e72031c04f0f55 0x1043d24065864a)) (q (w 0x4c00f87a10f4e 0x35c17140418186 0x13141e68b8507fa 0x30c245406d8662) (w 0x157c384872100da 0x22ac6398cef0176 0x2cdc3c2406d84d6 0x1e8400e804700ba)))))) (q (q (q (q (q (w 0x1b603687a70176 0x1be00e85470761 0x2cdc05580771b3d 0x1743d380bb0f42) (w 0x74036843100de 0x22ac2368ae280db 0x7402387a304d6 0x1ec2037c0810f42)) (q (w 0x1e1425187a90086 0x11c02e80bb0f42 0x2944024043803a 0x10c039c7dd1012) (w 0x4c036801d00de 0x32aa021c01f006a 0x2e1441080ef066a 0x2ec08986d7098a))) (q (q (w 0x22ac6398349022e 0x1e9c00e804704d6 0x11c031805c80df 0x10c0378073003a) (w 0x4c00e801f00da 0x1ec2009c041006a 0x15740e2401f801e 0x31ec64a846d0282)) (q (w 0xdc00e40358f12 0x33a009c76d0026 0x4014885d00f2 0x31dc00940298142) (w 0x108c216800c806f 0x7402b81e68083 0x3941e88b1707a2 0x10e00988a10c12)))) (q (q (q (w 0x11e20b83750651 0x15c0358a8f05de 0x4c0728609003a 0x3054133802280bb) (w 0xdc5c587590262 0x1c407e812103ae 0x113423280ad0016 0x2c5c25c84e1146a)) (q (w 0x394304805711ae 0x10c02e801d0026 0xb405787aa8047 0x3f40eb80370eb2) (w 0xf5c1ec882b0016 0x4c072805d0046 0x74021800d0086 0x774063400d8f4e))) (q (q (w 0x340124023806e 0x340208012801b 0x1d7409c400d803a 0x10ac14982a31a42) (w 0x335c63988ab0692 0x1e9a011c0230c26 0x1a4009400d801a 0xb7c07b833a805b)) (q (w 0x10600981370852 0x66c0ce835b14d1 0x2646038d7b0676 0x464020807d0012) (w 0x262548019023e 0x182c009808d0d11 0x1eaa00cc037003a 0x6435187a90e9e))))) (q (q (q (q (w 0x12e44c28857059e 0x187c253800b0a16 0x2140358365074a 0x10a407e885f00ae) (w 0x4c072801d026e 0x1eba00cc00d0c12 0xdc12e800904d6 0x39407e860910be)) (q (w 0x2600981370852 0xc4422282f10e19 0x5d41a483e10046 0x1ebc66b8c731156) (w 0xfd427287a10f46 0x6401b80090096 0x10a407280fd005a 0x8e0068013026e))) (q (q (w 0x7bc6c88bbf0f55 0xaa40c1829102b2 0xb600e803703d6 0x2b408180931919) (w 0x2c14387ab0422 0x24403380411a0a 0x1e840168759012e 0x6400480230952)) (q (w 0x3f4025860910be 0x3409b842901ca 0x2601280370026 0x1e8c072885f00fd) (w 0x10a430487850192 0x260048013001a 0xd52006c125006d 0x7401d806b0072)))) (q (q (q (w 0x1ea200cc0370026 0xca41ba84170c0a 0x153c02b82ef0826 0x4c0718037003a) (w 0xf944d340238032 0x15c01b8023139a 0x8e00980e3003a 0x153c009807107cd)) (q (w 0xfa2012c037003a 0x191c00e402d8116 0x11c24c4041806e 0x8c012804105da) (w 0x8e00e80570026 0x202a00cc01910f9 0x21400c802d011a 0x742a7855500ae))) (q (q (w 0x4c0728609006e 0x4c07286090046 0x2401b801d013e 0x6421687a08033) (w 0xdc00485590026 0x1d143d24009803a 0x8e004801d0033 0x333c018887f00bd)) (q (w 0x1774102883d11b2 0xa4c23880e90766 0x13044558c730dde 0x181c3098d0f1766) (w 0x9ac01b801301da 0xb600487a4804b 0x52a018c4070025 0x128c00340418012))))))))) (q (q (q (q (q (q (w 0x1e9c05b8022800f 0xa46754043806e 0xcc00881e3196e 0x9ac00182d7004e) (w 0xdc016801301da 0x1b8c0ff4027803a 0xeb40b7837906fa 0x1654477881b0b72)) (q (w 0x4d400487b10f52 0x9c3d5801303ee 0x1e9c01180250062 0x263c28043005a) (w 0x13a415886930d5d 0x1645128035196e 0xc0768031072e 0x27ac1f881ed004a))) (q (q (w 0xb400987a70012 0x8c1358037003a 0x440b887648013 0x7ac0ee89bb0ebe) (w 0x68411882910552 0x1664145803b0072 0x2c00385e50be6 0xb2c44f83ed01ba)) (q (w 0x1ab4251823f037a 0xb400b8037026e 0x10d4011826b003a 0x1e1400981f70012) (w 0x17cc0708598800f 0xfb406e800b0bca 0x1ab421a82cb047e 0xa4400484a30026)))) (q (q (q (w 0xdc01180070ac6 0x1d409940078f0a 0x1c00b801301da 0x263d3801d005a) (w 0x2d435282b90d25 0xccc3888701018a 0xa6c0948b6b05e6 0x1e9c00380370006)) (q (w 0x26004801d005a 0x43c4c98a411259 0x1ef445581050912 0x702005c275006e) (w 0x22ac082875d0526 0x7b42b182750f7a 0x2c3d84011806e 0x1d62005c0070046))) (q (q (w 0x2c0968007001a 0x2e3d580130012 0x4c07687890041 0xb401b800909ca) (w 0x2c01180110062 0x2c4f5810f000e 0xdc003802304ea 0x7401680030f46)) (q (w 0x4c2ac84068007 0x1e0018037003a 0x1c3d140098082 0x32c1a381268017) (w 0x2c23d83f300ca 0xc2aa8559005a 0x74003800f006e 0x1efc01640038012))))) (q (q (q (q (w 0x7400380030f4e 0x902003c2210007 0x182458b40098006 0x21c40e8884b1132) (w 0x643d7842307a2 0x2600487ac8017 0x22006c0031251 0x5402440098016)) (q (w 0x18402a82d701ea 0x3e00184868017 0xc01e80090ed9 0x5fc15385b68013) (w 0x2a40e385850a1a 0x2ea43f0401194be 0x1b4c3ed40138ff6 0x2ea400ac78b0fba))) (q (q (w 0x1e003876c802f 0x26b4053802b0d55 0x1fdc3fc801b1676 0x14a40048b371752) (w 0x32a453b40198006 0x16044d680a71956 0x643ef80151676 0x42c29480090c26)) (q (w 0x16c02840158006 0x3c0278013002a 0x34400080da802b 0x24f405086b10d72) (w 0x12545c58a4101ea 0x600180610036 0x3c085800907be 0x560038045002a)))) (q (q (q (w 0x29da00bc0170f1d 0x5c65589ad0056 0x29c06680530f26 0x6c00981ed036a) (w 0x13c00185290012 0x40294013801e 0xb6c01f848e8003 0x2e43d489ed005e)) (q (w 0x6c07a80a10002 0x54009800300c2 0x3c294800907be 0x1eaa000c003000e) (w 0x4004804f00f6 0x4e0018007001e 0x563d483b10f55 0x5e3f08b371009))) (q (q (w 0x33412e82630099 0x5400b81ed13d6 0x6c24a8013009e 0x400782090a52) (w 0x42009c0030012 0x1e4c13183b10582 0x6d44f580cd0f16 0x6c24a806303da)) (q (w 0xc004800f0a52 0x2600380010026 0xc00d800b0f51 0x400483df0a52) (w 0x60018007001e 0x153c4d380051015 0x14a400780010aaa 0xc49487ad0006)))))) (q (q (q (w 0x7a002c7a30003 0xc0a440018002 0x2e00185288013 0x6a008c0030079) (w 0x9bc21740038006 0x112441089c704c6 0x4600880068027 0x26242ab829f0025)) (q (w 0x1b3400486e70dc2 0x184c09c80c1127a 0x1c5c58a41092a 0x191c0078003000a) (w 0x1b82005c00f0016 0x2c0f685550aae 0x24f437386cd0012 0x12545208b8b0182))) (q (w 0x3c0028003000e 0x343d680110002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h27 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u91 := (R (R (R Z3965 u15 15) u27 27) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z284,Z1543,Z2344,Z3301⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1817 u97 97),Z2482,Z3635⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),Z2811,Z3938⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1339 u74 74) u122 122),Z2252,(R u121 Z3138 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u32 Z1609 32),Z2367,Z3325⟩,⟨Z777,(R Z1865 u116 116),Z2594,Z3743⟩,⟨Z1076,Z2034,Z2849,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1436 92),Z2268,Z3204⟩,⟨(R u10 Z474 10),(R u114 Z1752 114),Z2388,Z3443⟩,⟨Z883,(R u37 Z1907 37),(R Z2644 u116 116),Z3816⟩,⟨(R u21 Z1130 21),Z2058,Z2887,Z4031⟩⟩,⟨⟨Z161,(R u32 Z1503 32),(R u101 Z2313 101),Z3246⟩,⟨(R u91 Z546 91),(R Z1787 u33 33),(R Z2432 u79 79),Z3519⟩,⟨Z955,(R u37 Z1959 37),Z2768,Z3908⟩,⟨(R u32 Z1191 32),(R u10 Z2135 10),(R u121 Z2935 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2201,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z293,(R Z1547 u96 96),Z2349,(R Z3312 u96 96)⟩,⟨(R (R Z670 u69 69) u79 79),Z1824,Z2486,Z3649⟩,⟨(R u92 Z1017 92),Z2017,Z2815,Z3944⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1372 91) 92),Z2256,(R Z3155 u117 117)⟩,⟨(R u65 Z447 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2371,Z3351⟩,⟨(R u32 Z793 32),(R Z1869 u116 116),Z2610,Z3752⟩,⟨(R u21 Z1080 21),Z2045,(R Z2855 u117 117),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z139,(R u21 Z1458 21),Z2273,(R Z3209 u122 122)⟩,⟨(R u10 Z478 10),(R u114 Z1757 114),(R Z2404 u15 15),Z3488⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1913 37),Z2653,Z3823⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R Z2907 u116 116),Z4039⟩⟩,⟨⟨Z174,(R u32 Z1512 32),(R u101 Z2322 101),Z3258⟩,⟨(R u91 Z558 91),Z1797,Z2439,Z3525⟩,⟨(R u91 Z971 91),(R u37 Z1970 37),(R u114 Z2790 114),Z3917⟩,⟨(R u32 Z1197 32),Z2154,(R u121 Z2939 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2217,Z3105⟩,⟨Z371,Z1553,Z2354,(R Z3316 u96 96)⟩,⟨(R u10 Z690 10),(R (R Z1842 u44 44) u164 164),(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨(R Z1038 u116 116),Z2023,(R Z2830 u53 53),Z3952⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1393 91),Z2260,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z462 10),Z1712,Z2375,Z3415⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),(R (R Z2618 u59 59) u179 179),Z3765⟩,⟨(R u85 Z1103 85),Z2049,Z2862,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z150,(R u85 Z1481 85),(R u37 Z2281 37),Z3231⟩,⟨(R u10 Z484 10),Z1770,Z2411,Z3496⟩,⟨(R u114 Z927 114),(R u101 Z1934 101),Z2657,Z3866⟩,⟨(R u85 Z1159 85),(R u121 Z2093 121),(R Z2911 u116 116),Z4046⟩⟩,⟨⟨Z182,(R u32 Z1516 32),Z2332,Z3262⟩,⟨(R u10 Z567 10),Z1801,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3561⟩,⟨Z981,(R Z1983 u167 167),Z2794,Z3923⟩,⟨(R u32 Z1202 32),(R (R Z2168 u74 74) u122 122),(R u121 Z2943 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4166,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u10 Z1296 10),Z2221,(R u57 Z3117 57)⟩,⟨Z402,(R u91 Z1592 91),Z2361,Z3320⟩,⟨(R Z720 u74 74),Z1846,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3689⟩,⟨(R u85 Z1060 85),Z2029,Z2839,Z3959⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1428 91) 92),Z2264,Z3186⟩,⟨(R u10 Z470 10),(R (R Z1737 u33 33) u50 50),Z2382,Z3425⟩,⟨Z818,(R u101 Z1895 101),Z2639,Z3810⟩,⟨(R u85 Z1108 85),Z2054,(R Z2882 u184 184),Z4024⟩⟩,⟨⟨Z157,(R u85 Z1493 85),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u15 15) u27 27),Z1774,Z2420,Z3503⟩,⟨Z936,(R u101 Z1939 101),Z2667,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1171 85),(R u121 Z2106 121),(R u57 Z2926 57),Z4103⟩⟩,⟨⟨Z187,Z1525,Z2340,Z3293⟩,⟨(R u92 Z601 92),Z1811,Z2468,Z3610⟩,⟨Z992,(R u101 Z1995 101),(R u114 Z2798 114),Z3931⟩,⟨Z1220,Z2185,(R u121 Z3027 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4134,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z287,Z1544,Z2345,Z3302⟩,⟨Z650,Z1818,Z2483,Z3639⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,Z2812,Z3939⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u91 Z1368 91) 92),Z2253,(R u121 Z3143 121)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u32 Z1614 32),Z2368,Z3326⟩,⟨(R u32 Z789 32),Z1866,Z2600,Z3746⟩,⟨(R u21 Z1077 21),Z2035,Z2850,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u92 Z1446 92) u96 96),Z2269,(R Z3205 u122 122)⟩,⟨(R u10 Z475 10),Z1753,Z2390,Z3445⟩,⟨Z894,(R u37 Z1908 37),(R Z2645 u116 116),Z3817⟩,⟨(R u21 Z1131 21),Z2060,Z2888,Z4032⟩⟩,⟨⟨Z163,(R u32 Z1504 32),(R u101 Z2316 101),Z3251⟩,⟨Z547,(R Z1788 u33 33),(R Z2433 u79 79),Z3521⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1960 37),Z2769,Z3909⟩,⟨(R u32 Z1193 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2936 121),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4150,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u121 Z1268 121),Z2205,Z3052⟩,⟨(R Z296 u69 69),(R Z1548 u96 96),Z2351,(R Z3313 u96 96)⟩,⟨Z671,Z1825,Z2487,Z3651⟩,⟨(R u92 Z1026 92),Z2019,Z2823,Z3949⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u91 Z1373 91) 92),Z2257,Z3158⟩,⟨(R u65 Z450 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2372,Z3352⟩,⟨(R u32 Z794 32),(R Z1870 u116 116),Z2613,Z3753⟩,⟨(R u21 Z1081 21),Z2046,(R Z2856 u117 117),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R u21 Z1461 21),Z2274,(R Z3210 u122 122)⟩,⟨(R u10 Z479 10),(R u114 Z1758 114),(R Z2406 u15 15),Z3489⟩,⟨(R u114 Z922 114),(R Z1931 u166 166),Z2654,Z3824⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R Z2908 u116 116),Z4040⟩⟩,⟨⟨Z176,(R u32 Z1513 32),Z2325,Z3259⟩,⟨(R Z560 u79 79),Z1798,Z2444,Z3546⟩,⟨Z972,(R u37 Z1971 37),(R u114 Z2791 114),Z3918⟩,⟨(R u32 Z1199 32),(R Z2164 u122 122),(R u121 Z2940 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4163,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1288,Z2218,(R u57 Z3106 57)⟩,⟨Z395,(R u32 Z1557 32),Z2355,Z3317⟩,⟨Z700,(R (R Z1843 u44 44) u164 164),(R u114 Z2574 114),Z3666⟩,⟨(R u21 Z1044 21),Z2025,(R Z2832 u53 53),Z3954⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1422 91) 92),Z2261,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z463 10),Z1723,Z2376,Z3417⟩,⟨(R Z799 u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2619 u59 59) u179 179),Z3769⟩,⟨(R u85 Z1104 85),Z2050,Z2863,Z4017⟩⟩,⟨⟨Z151,(R u85 Z1482 85),(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1771,Z2413,Z3498⟩,⟨(R u114 Z928 114),(R u101 Z1936 101),Z2664,Z3868⟩,⟨(R u85 Z1167 85),(R u121 Z2096 121),(R u57 Z2923 57),Z4047⟩⟩,⟨⟨Z183,Z1518,Z2333,Z3263⟩,⟨(R u10 Z576 10),Z1808,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u91 Z982 91),(R u101 Z1985 101),Z2795,Z3928⟩,⟨Z1205,(R (R Z2169 u74 74) u122 122),(R u121 Z2944 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u10 Z1305 10),Z2222,(R u57 Z3118 57)⟩,⟨Z403,(R u91 Z1597 91),Z2362,Z3321⟩,⟨Z721,Z1849,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3690⟩,⟨(R u85 Z1062 85),Z2030,Z2840,Z3960⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1429 91) 92),Z2265,Z3187⟩,⟨(R u10 Z471 10),Z1749,Z2383,Z3427⟩,⟨Z821,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2641 u116 116),Z3811⟩,⟨(R u85 Z1109 85),Z2055,(R (R Z2883 u64 64) u184 184),Z4025⟩⟩,⟨⟨Z158,Z1496,(R u101 Z2307 101),Z3239⟩,⟨(R (R Z538 u15 15) u27 27),Z1775,Z2425,Z3505⟩,⟨Z942,(R u101 Z1941 101),(R Z2670 u50 50),Z3900⟩,⟨Z1182,(R u121 Z2109 121),(R u57 Z2927 57),Z4104⟩⟩,⟨⟨Z188,Z1532,Z2341,Z3295⟩,⟨(R u92 Z610 92),(R Z1813 u97 97),Z2473,Z3612⟩,⟨Z995,(R u101 Z1996 101),Z2799,Z3933⟩,⟨Z1221,Z2188,(R u121 Z3028 121),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1245 57),Z2197,(R u121 Z3039 121)⟩,⟨Z288,Z1545,Z2346,Z3304⟩,⟨Z651,Z1819,Z2484,Z3641⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,Z2813,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R Z87 u74 74),(R u92 (R u91 Z1369 91) 92),Z2254,(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),(R u32 Z1620 32),Z2369,Z3327⟩,⟨(R u32 Z791 32),(R Z1867 u116 116),Z2606,Z3747⟩,⟨(R u21 Z1078 21),Z2042,Z2851,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2270,(R Z3206 u122 122)⟩,⟨(R u10 Z476 10),(R u114 Z1754 114),Z2394,Z3473⟩,⟨Z897,(R u37 Z1910 37),Z2646,Z3820⟩,⟨(R u21 Z1133 21),Z2064,Z2889,Z4033⟩⟩,⟨⟨Z164,Z1507,(R u101 Z2317 101),Z3252⟩,⟨(R u91 Z548 91),(R Z1791 u33 33),Z2435,Z3522⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1961 37),(R (R Z2776 u50 50) u53 53),Z3911⟩,⟨Z1195,Z2144,(R u121 Z2937 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4152,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u121 Z1271 121),Z2207,(R u92 Z3097 92)⟩,⟨Z336,(R Z1549 u96 96),Z2352,(R Z3314 u96 96)⟩,⟨(R u10 Z683 10),Z1831,Z2488,Z3661⟩,⟨Z1027,Z2020,Z2824,Z3950⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u91 Z1375 91) 92),Z2258,Z3178⟩,⟨(R Z455 u74 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2373,Z3353⟩,⟨Z795,(R u37 Z1873 37),(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨(R u21 Z1083 21),Z2047,(R Z2858 u117 117),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z146,(R Z1470 u157 157),Z2276,Z3211⟩,⟨(R u10 Z480 10),(R Z1760 u97 97),(R Z2408 u15 15),Z3491⟩,⟨(R u114 Z924 114),(R u101 Z1932 101),Z2655,Z3825⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),Z2909,Z4041⟩⟩,⟨⟨Z177,(R u32 Z1514 32),Z2329,Z3260⟩,⟨Z565,Z1799,Z2450,Z3547⟩,⟨(R u91 Z979 91),(R u37 Z1972 37),(R u114 Z2792 114),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u32 Z1200 32),(R (R Z2166 u74 74) u122 122),(R u121 Z2941 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4164,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1293,Z2219,(R u57 Z3111 57)⟩,⟨Z400,(R u32 Z1562 32),Z2358,Z3318⟩,⟨(R Z718 u74 74),(R (R Z1844 u44 44) u164 164),(R u114 Z2586 114),Z3668⟩,⟨(R u21 Z1046 21),Z2026,Z2837,Z3957⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u91 Z1423 91) 92),Z2262,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z465 10),Z1727,Z2377,Z3420⟩,⟨Z814,(R u101 Z1889 101),(R (R Z2620 u59 59) u179 179),Z3774⟩,⟨(R u85 Z1106 85),Z2051,(R (R Z2880 u64 64) u184 184),Z4022⟩⟩,⟨⟨Z155,(R u85 Z1488 85),(R u37 Z2291 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1772,Z2414,Z3500⟩,⟨(R u114 Z929 114),(R u101 Z1937 101),Z2665,Z3895⟩,⟨(R u85 Z1168 85),(R u121 Z2100 121),(R u57 Z2924 57),Z4048⟩⟩,⟨⟨Z185,Z1519,Z2335,Z3291⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1809,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨(R Z985 u81 81),(R u101 Z1986 101),(R u114 Z2796 114),Z3929⟩,⟨Z1215,Z2170,(R (R u121 Z2945 121) u122 122),Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,(R u121 Z3132 121)⟩,⟨Z404,(R (R Z1603 u79 79) u96 96),Z2365,Z3322⟩,⟨(R Z722 u74 74),Z1851,(R (R u114 Z2592 114) u122 122),Z3694⟩,⟨(R u85 Z1066 85),Z2031,Z2841,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R u91 Z1430 91) 92),Z2266,Z3193⟩,⟨(R u10 Z472 10),(R u114 Z1750 114),Z2385,Z3428⟩,⟨(R (R Z824 u79 79) u96 96),Z1905,(R Z2642 u116 116),Z3813⟩,⟨(R u85 Z1111 85),Z2056,(R (R Z2884 u64 64) u184 184),Z4027⟩⟩,⟨⟨Z159,Z1500,(R u101 Z2310 101),Z3242⟩,⟨(R u91 Z541 91),Z1782,(R Z2430 u79 79),Z3506⟩,⟨Z943,Z1957,Z2753,Z3901⟩,⟨(R u32 Z1187 32),(R Z2112 u97 97),(R u57 Z2928 57),Z4105⟩⟩,⟨⟨Z190,Z1533,Z2342,Z3296⟩,⟨(R Z613 u74 74),(R Z1814 u97 97),Z2475,Z3613⟩,⟨Z1001,(R u101 Z1997 101),(R Z2803 u117 117),Z3936⟩,⟨Z1224,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u91 Z3029 91) 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1256 u17 17) u27 27),Z2198,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z291,Z1546,Z2348,Z3307⟩,⟨(R (R Z665 u69 69) u79 79),Z1822,Z2485,Z3642⟩,⟨Z1016,Z2016,Z2814,Z3943⟩⟩,⟨⟨Z88,(R u92 (R u91 Z1370 91) 92),Z2255,(R u121 Z3150 121)⟩,⟨(R u65 Z443 65),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2370,Z3328⟩,⟨Z792,(R Z1868 u116 116),Z2607,Z3749⟩,⟨(R u21 Z1079 21),Z2043,Z2852,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),Z2271,(R Z3207 u122 122)⟩,⟨(R u10 Z477 10),(R u114 Z1755 114),Z2399,Z3475⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1911 37),Z2652,Z3821⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R Z2906 u116 116),Z4038⟩⟩,⟨⟨Z172,(R u32 Z1511 32),(R u101 Z2320 101),Z3257⟩,⟨(R u91 Z554 91),Z1796,Z2437,Z3524⟩,⟨Z969,(R u37 Z1969 37),(R (R Z2778 u50 50) u53 53),Z3914⟩,⟨(R u32 Z1196 32),Z2145,(R u121 Z2938 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2211,(R (R Z3099 u116 116) u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1552 u96 96),Z2353,(R Z3315 u96 96)⟩,⟨(R u10 Z684 10),(R (R Z1839 u44 44) u164 164),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3663⟩,⟨(R u92 Z1029 92),Z2022,(R Z2829 u53 53),Z3951⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u91 Z1376 91) 92),Z2259,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z460 10),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2374,Z3412⟩,⟨(R u32 Z796 32),(R u37 Z1875 37),(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨(R u21 Z1085 21),Z2048,Z2859,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z149,(R u85 Z1475 85),(R u37 Z2278 37),Z3227⟩,⟨(R u10 Z481 10),Z1765,Z2409,Z3495⟩,⟨(R u114 Z925 114),(R u101 Z1933 101),Z2656,Z3854⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R Z2910 u116 116),Z4043⟩⟩,⟨⟨Z178,(R u32 Z1515 32),Z2330,Z3261⟩,⟨(R u10 Z566 10),Z1800,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u91 Z980 91),(R u37 Z1974 37),Z2793,Z3922⟩,⟨Z1201,(R (R Z2167 u74 74) u122 122),(R u121 Z2942 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u10 Z1294 10),Z2220,(R u57 Z3112 57)⟩,⟨Z401,(R (R Z1579 u15 15) u27 27),Z2359,Z3319⟩,⟨(R Z719 u74 74),Z1845,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3670⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2028,Z2838,Z3958⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u91 Z1424 91) 92),Z2263,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z469 10),(R (R Z1735 u33 33) u50 50),Z2379,Z3424⟩,⟨Z816,(R u101 Z1891 101),Z2636,Z3794⟩,⟨(R u85 Z1107 85),Z2052,(R (R Z2881 u64 64) u184 184),Z4023⟩⟩,⟨⟨Z156,(R u85 Z1490 85),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1773,Z2416,Z3501⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),Z2666,Z3896⟩,⟨(R u85 Z1170 85),(R u121 Z2102 121),(R u57 Z2925 57),Z4049⟩⟩,⟨⟨Z186,Z1520,Z2339,Z3292⟩,⟨(R u92 Z597 92),Z1810,Z2462,Z3608⟩,⟨Z989,(R u101 Z1987 101),(R u114 Z2797 114),Z3930⟩,⟨Z1218,Z2181,(R u121 Z3026 121),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1325 92),Z2251,(R u121 Z3137 121)⟩,⟨Z406,(R u32 Z1608 32),Z2366,Z3323⟩,⟨(R Z723 u74 74),Z1855,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3742⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2033,Z2842,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1435 92),Z2267,Z3198⟩,⟨(R u10 Z473 10),Z1751,Z2387,Z3430⟩,⟨(R (R Z828 u79 79) u96 96),(R u37 Z1906 37),(R Z2643 u116 116),Z3814⟩,⟨(R u85 Z1112 85),Z2057,(R (R Z2885 u64 64) u184 184),Z4030⟩⟩,⟨⟨Z160,(R u32 Z1501 32),(R u101 Z2311 101),Z3245⟩,⟨Z542,Z1785,(R Z2431 u79 79),Z3517⟩,⟨Z946,Z1958,Z2767,Z3906⟩,⟨Z1189,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4107⟩⟩,⟨⟨Z191,Z1536,Z2343,Z3298⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1815 u97 97),Z2478,Z3632⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1998 101),Z2806,Z3937⟩,⟨(R Z1230 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
