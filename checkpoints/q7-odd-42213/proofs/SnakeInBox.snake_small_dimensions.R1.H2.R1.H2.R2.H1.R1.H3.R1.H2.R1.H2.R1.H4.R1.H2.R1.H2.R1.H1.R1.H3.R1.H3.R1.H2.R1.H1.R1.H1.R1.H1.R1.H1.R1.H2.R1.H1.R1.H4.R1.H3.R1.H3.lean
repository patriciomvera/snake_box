import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2589281 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723839311931) (lf 1941613) (lf 14227767331)) (node (lf 29139004465171) (lf 5839069255) (lf 3227907) (lf 14227783764)) (node (lf 53328528744465) (lf 53331750412305) (lf 3408201) (lf 53328528744465)) (node (lf 1433647) (lf 68725987057693) (lf 3416479) (lf 1433647))) (node (node (lf 2483200005) (lf 139101174472885) (lf 131957436268718) (lf 109962437656616)) (node (lf 117108257235077) (lf 12101532530700077023240) (lf 3424537) (lf 16912449643)) (node (lf 811043) (lf 132506252353741) (lf 3539285) (lf 811043)) (node (lf 35737416572945) (lf 53332690034775) (lf 105562780467216) (lf 35737416572945))) (node (node (lf 22541666164743) (lf 1441187619047702576) (lf 1007699) (lf 15772057652)) (node (lf 18143619768329) (lf 5436448837) (lf 3457321) (lf 18143619768329)) (node (lf 319495) (lf 12544200348022960848916) (lf 3440993) (lf 319495)) (node (lf 1482805) (lf 1585320401457250336) (lf 116558433779736) (lf 1482805))) (node (node (lf 11745239183) (lf 1630403) (lf 1711436585126035516) (lf 14228676692)) (node (lf 51131384569883) (lf 7449731143) (lf 3424567) (lf 51131384569883)) (node (lf 1925293) (lf 104576584825608357357961242) (lf 3408241) (lf 1925293)) (node (lf 12953493657) (lf 7449665575) (lf 704540) (lf 12953493657)))) (node (node (node (lf 1335429) (lf 35738221977629) (lf 13429788191944845393964) (lf 15033172003)) (node (lf 46731190542357) (lf 5839052807) (lf 3350935) (lf 138552693194836)) (node (lf 10625756950164750401552) (lf 62128917192781) (lf 3162443) (lf 10625756950164750401552)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 3359103) (lf 4228243495))) (node (node (lf 10000343173) (lf 1135012671898730668) (lf 62129856946225) (lf 11275165736)) (node (lf 954862087049461892) (lf 110514207752328) (lf 3162395) (lf 954862087049461892)) (node (lf 29139809902597) (lf 132505178546321) (lf 3473751) (lf 29139809902597)) (node (lf 91882494582086001678942224) (lf 6510338127) (lf 9664380944) (lf 91882494582086001678942224))) (node (node (lf 22541666230281) (lf 1441187618913386528) (lf 679987) (lf 13087801408)) (node (lf 1261021641035644936) (lf 7315497029) (lf 3244331) (lf 1261021641035644936)) (node (lf 57727112241189) (lf 14765695124) (lf 3539297) (lf 57727112241189)) (node (lf 1387137825643986964) (lf 1013431976714698912) (lf 15771828248) (lf 1387137825643986964))) (node (node (lf 26940249612297) (lf 11953832472922519257092) (lf 16980345020) (lf 15033983072)) (node (lf 85837127663781805736280084) (lf 100949364644900102929432590) (lf 3375425) (lf 85837127663781805736280084)) (node (lf 1532067) (lf 122060556427418) (lf 3539313) (lf 1532067)) (node (lf 1581225) (lf 1612349146718060582) (lf 16107044892) (lf 1581225)))) (node (node (node (lf 1597575) (lf 68723839311901) (lf 16980484269) (lf 16107044899)) (node (lf 29139004465157) (lf 1646665) (lf 3514795) (lf 16107044950)) (node (lf 15100813465) (lf 62127843385361) (lf 3293515) (lf 15100813465)) (node (lf 1450033) (lf 123709890928845) (lf 3473791) (lf 1450033))) (node (node (lf 13221798021) (lf 4362592303) (lf 13577312605488510795824) (lf 105565196386356)) (node (lf 1677910023) (lf 1695949) (lf 3211553) (lf 1677910023)) (node (lf 12148056197) (lf 6107603027) (lf 3440987) (lf 12148056197)) (node (lf 132503030800529) (lf 15101321435) (lf 10200834072) (lf 132503030800529))) (node (node (lf 79791760533807327459983364) (lf 12953460897) (lf 8389615675) (lf 123158187999296)) (node (lf 10805780629) (lf 15906513101) (lf 3375413) (lf 10805780629)) (node (lf 10920940892388331929636) (lf 52232641372183) (lf 3457383) (lf 10920940892388331929636)) (node (lf 12148056213) (lf 123709823778976) (lf 1335324) (lf 12148056213))) (node (node (lf 1543675923) (lf 14295834821) (lf 7449862207) (lf 16912449603)) (node (lf 999903581619536014) (lf 14027448463) (lf 3506497) (lf 999903581619536014)) (node (lf 4094042157) (lf 53332555816989) (lf 3506547) (lf 4094042157)) (node (lf 4228358203) (lf 7047028777) (lf 12080021539) (lf 4228358203)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 7584211023) (lf 98967321215016)) (node (lf 83417800140907063963435012) (lf 12101532530700077023300) (lf 3391763) (lf 131956428636256)) (node (lf 123708011454617) (lf 132506252353743) (lf 3391829) (lf 123708011454617)) (node (lf 62126769446959) (lf 1135030266232520916) (lf 9663905808) (lf 62126769446959))) (node (node (lf 2617434119) (lf 516143) (lf 132507124990128) (lf 116560312827956)) (node (lf 5838659591) (lf 1794255) (lf 3309861) (lf 5838659591)) (node (lf 2751782919) (lf 1744981) (lf 3211615) (lf 2751782919)) (node (lf 434227) (lf 53332690051105) (lf 105563317338136) (lf 434227))) (node (node (lf 110512261243017) (lf 581699) (lf 1711436586065690716) (lf 138551351017536)) (node (lf 1270064576834273307) (lf 5436465223) (lf 3506485) (lf 1270064576834273307)) (node (lf 11879653513) (lf 1540282755446259734) (lf 3244397) (lf 11879653513)) (node (lf 170428463464470) (lf 1605796) (lf 548892) (lf 170428463464470))) (node (node (lf 10403094675) (lf 7822338331541218279556) (lf 210014103650366) (lf 123158724870216)) (node (lf 53328528777241) (lf 8781650092566125265038) (lf 3260741) (lf 53328528777241)) (node (lf 11879686309) (lf 53332555767885) (lf 3187075) (lf 11879686309)) (node (lf 12819325083) (lf 876643) (lf 1335363) (lf 12819325083))))) (node (node (node (node (lf 9518817198302440767492) (lf 33539064504349) (lf 68727060930637) (lf 14228414548)) (node (lf 46732801122323) (lf 47833655336967) (lf 3252619) (lf 123159530176596)) (node (lf 53330676293657) (lf 53331750395977) (lf 3424585) (lf 53330676293657)) (node (lf 3288719399) (lf 68725718556749) (lf 3441021) (lf 3288719399))) (node (node (lf 4630683653) (lf 139101174472877) (lf 131407344681134) (lf 116559507521576)) (node (lf 117110136316053) (lf 12101532530700077006856) (lf 3473689) (lf 16913358972)) (node (lf 1351843) (lf 123709085556881) (lf 3359063) (lf 1351843)) (node (lf 62126769446953) (lf 6510338139) (lf 9664225296) (lf 62126769446953))) (node (node (lf 22541666164741) (lf 1441187619047702560) (lf 1007667) (lf 131953475846196)) (node (lf 18143619751945) (lf 6241787981) (lf 3506473) (lf 18143619751945)) (node (lf 1384489) (lf 1531274456545656852) (lf 3473761) (lf 1384489)) (node (lf 33538661720085) (lf 1585320401323032608) (lf 10201251864) (lf 33538661720085))) (node (node (lf 13892722831) (lf 1613893) (lf 139104127525053) (lf 704579)) (node (lf 33537319477269) (lf 5302181903) (lf 3473719) (lf 33537319477269)) (node (lf 1433763) (lf 14967087323) (lf 3441009) (lf 1433763)) (node (lf 1581237) (lf 1612349146718289990) (lf 15033171996) (lf 1581237)))) (node (node (node (lf 1597573) (lf 68723839311925) (lf 16980517101) (lf 15033720928)) (node (lf 29138736029701) (lf 113812943986823) (lf 3416479) (lf 15033172054)) (node (lf 10625756967207516209168) (lf 53331750395921) (lf 3195211) (lf 10625756967207516209168)) (node (lf 7449600047) (lf 123709890978005) (lf 3383707) (lf 7449600047))) (node (node (lf 13221568645) (lf 1564735) (lf 13577312605488510992464) (lf 15771959336)) (node (lf 1237015) (lf 114362699792520) (lf 3293467) (lf 1237015)) (node (lf 10773096719422698307588) (lf 132506252353681) (lf 3490135) (lf 10773096719422698307588)) (node (lf 91882494649641645491191824) (lf 6376087639) (lf 123154966773776) (lf 91882494649641645491191824))) (node (node (lf 40133852274697) (lf 12953575613) (lf 1666398938913718322) (lf 109964048269376)) (node (lf 1261025489527685128) (lf 7315628109) (lf 3309867) (lf 1261025489527685128)) (node (lf 26940786663433) (lf 14295793812) (lf 3359079) (lf 26940786663433)) (node (lf 1387141674136010772) (lf 123709958095008) (lf 131951596797976) (lf 1387141674136010772))) (node (node (lf 97317584773257) (lf 11953868503918561476612) (lf 139104060407996) (lf 1925187)) (node (lf 855771900466610318) (lf 14027448519) (lf 3408193) (lf 855771900466610318)) (node (lf 1925307) (lf 1810525) (lf 3359091) (lf 1925307)) (node (lf 1581209) (lf 1612349146315407398) (lf 16912449564) (lf 1581209)))) (node (node (node (lf 1335443) (lf 33538661785629) (lf 9298240007368015970476) (lf 16107462768)) (node (lf 46731190509573) (lf 44535120453701) (lf 3547567) (lf 16912449622)) (node (lf 12953329809) (lf 62128917192721) (lf 3342667) (lf 12953329809)) (node (lf 35737416622121) (lf 139103322218709) (lf 3506559) (lf 35737416622121))) (node (node (lf 1543577607) (lf 532543) (lf 13577312605488242360368) (lf 12080144436)) (node (lf 47830433718279) (lf 1679555) (lf 3244321) (lf 47830433718279)) (node (lf 6641602578041397330052) (lf 5704933395) (lf 3178845) (lf 6641602578041397330052)) (node (lf 132504104607889) (lf 15101321423) (lf 10939990040) (lf 132504104607889))) (node (node (lf 110511187370119) (lf 869299194305052832) (lf 1007707) (lf 12885778496)) (node (lf 720660063086346376) (lf 14832738501) (lf 3391797) (lf 720660063086346376)) (node (lf 10920940888539839889416) (lf 1540282755446358086) (lf 3506535) (lf 10920940888539839889416)) (node (lf 103366241058964) (lf 1933508) (lf 11274616860) (lf 103366241058964))) (node (node (lf 1812111379) (lf 13490495621) (lf 210014909087838) (lf 16913031292)) (node (lf 1318945) (lf 14966972615) (lf 3522881) (lf 1318945)) (node (lf 7315267629) (lf 68725718605909) (lf 3539315) (lf 7315267629)) (node (lf 4228341787) (lf 62129453998121) (lf 12080930868) (lf 4228341787)))) (node (node (node (lf 1409359877) (lf 139101174472891) (lf 909391) (lf 105564391079976)) (node (lf 83418980732527781374738436) (lf 12101424440460528091144) (lf 3178773) (lf 138553498501216)) (node (lf 303139) (lf 123709085573265) (lf 3424597) (lf 303139)) (node (lf 35737416605737) (lf 1135030266232520908) (lf 9663963152) (lf 35737416605737))) (node (node (lf 9597689991) (lf 1581121) (lf 132507124760752) (lf 12080300084)) (node (lf 10268893319) (lf 1794243) (lf 3375401) (lf 10268893319)) (node (lf 335911) (lf 1531274456545771588) (lf 3318163) (lf 335911)) (node (lf 3557187603) (lf 53332555735073) (lf 10201096216) (lf 3557187603))) (node (node (lf 6198790635083801870468) (lf 680003) (lf 1711436586065690684) (lf 13422362691)) (node (lf 119859250946194) (lf 6376005711) (lf 3522869) (lf 119859250946194)) (node (lf 10994736881380318609442) (lf 12617996332616565440534) (lf 3309933) (lf 10994736881380318609442)) (node (lf 170427658059798) (lf 7047241767) (lf 1597468) (lf 170427658059798))) (node (node (lf 1220629) (lf 1630279) (lf 1720442135247568958) (lf 13422649416)) (node (lf 35736342732817) (lf 1712209) (lf 3293509) (lf 35736342732817)) (node (lf 12684992677) (lf 68725987057749) (lf 3219847) (lf 12684992677)) (node (lf 1548349) (lf 1007723) (lf 1597603) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 68723570860085) (lf 68727060930605) (lf 704547)) (node (lf 15944596496389) (lf 4899528711) (lf 3293443) (lf 15772319828)) (node (lf 53330676293649) (lf 62127843418185) (lf 3457353) (lf 53330676293649)) (node (lf 4228259887) (lf 68725718556701) (lf 3506557) (lf 4228259887))) (node (node (lf 4630814725) (lf 139100905971885) (lf 1974385) (lf 11274993704)) (node (lf 117110136283269) (lf 114912455614601) (lf 3490073) (lf 138554572243056)) (node (lf 1351717) (lf 132506252353737) (lf 3408215) (lf 1351717)) (node (lf 62125695639569) (lf 53332690001999) (lf 109960827043856) (lf 62125695639569))) (node (node (lf 40133852209157) (lf 11806208975238779502624) (lf 811091) (lf 138550545711156)) (node (lf 10330320810210796666888) (lf 7315529805) (lf 3162411) (lf 10330320810210796666888)) (node (lf 26940786663461) (lf 121510330671253) (lf 3490145) (lf 26940786663461)) (node (lf 1387141674136125476) (lf 123710025212113) (lf 123155503644696) (lf 1387141674136125476))) (node (node (lf 13892706439) (lf 46734412161093) (lf 16980476124) (lf 1597526)) (node (lf 51129505521685) (lf 7449862223) (lf 3506487) (lf 51129505521685)) (node (lf 1532079) (lf 14832853147) (lf 3457393) (lf 1532079)) (node (lf 1482921) (lf 1612349146718289958) (lf 876572) (lf 1482921)))) (node (node (node (lf 1204359) (lf 35738221912093) (lf 16175177933) (lf 1925155)) (node (lf 46730922074117) (lf 109964519030918) (lf 3449251) (lf 876630)) (node (lf 10805780625) (lf 62128917192777) (lf 3244363) (lf 10805780625)) (node (lf 16040468655) (lf 139103322218715) (lf 3408255) (lf 16040468655))) (node (node (lf 11074183301) (lf 4362592315) (lf 13577312605488510992432) (lf 131952670539816)) (node (lf 1677910035) (lf 114362699776136) (lf 3391773) (lf 1677910035)) (node (lf 11611218085) (lf 8855378520966094717072) (lf 3539287) (lf 11611218085)) (node (lf 132504104607919) (lf 6376054863) (lf 131951059927056) (lf 132504104607919))) (node (node (lf 40134926016521) (lf 12953559217) (lf 1024123) (lf 116561118134336)) (node (lf 1261025489527668744) (lf 14027432133) (lf 3326251) (lf 1261025489527668744)) (node (lf 26940786647049) (lf 120960574849172) (lf 3408231) (lf 26940786647049)) (node (lf 12685058213) (lf 1013431976714698912) (lf 138548666662936) (lf 12685058213))) (node (node (lf 7674638256168252850316) (lf 117111747322053) (lf 139104060407996) (lf 16107044931)) (node (lf 999887088542466190) (lf 14966989007) (lf 3440961) (lf 999887088542466190)) (node (lf 1053944579064430754) (lf 53332555817045) (lf 3391859) (lf 1053944579064430754)) (node (lf 1384601) (lf 7584161865) (lf 11274616867) (lf 1384601)))) (node (node (node (lf 1597587) (lf 68723570810925) (lf 1957999) (lf 16912449571)) (node (lf 46732801187861) (lf 40136939708425) (lf 3383707) (lf 15033262176)) (node (lf 15100813457) (lf 123709085573321) (lf 3359055) (lf 15100813457)) (node (lf 26941189333009) (lf 139103322218701) (lf 3539327) (lf 26941189333009))) (node (node (lf 2617319431) (lf 4362592303) (lf 13577312604388730732592) (lf 13087703092)) (node (lf 5838675991) (lf 1794253) (lf 3178789) (lf 5838675991)) (node (lf 3154452519) (lf 6107619411) (lf 3277149) (lf 3154452519)) (node (lf 7084346957107568115856) (lf 123160269373646) (lf 92369177608216) (lf 7084346957107568115856))) (node (node (lf 110512261111943) (lf 1597507) (lf 1007675) (lf 15772155968)) (node (lf 1269787) (lf 15906480325) (lf 3424565) (lf 1269787)) (node (lf 10920940892388331929608) (lf 1540282755446358038) (lf 3539303) (lf 10920940892388331929608)) (node (lf 4228177943) (lf 1933476) (lf 12080021532) (lf 4228177943))) (node (node (lf 82814444134824463330082835) (lf 14295867589) (lf 210014909087806) (lf 116561655005256)) (node (lf 18143888220177) (lf 16040714439) (lf 3547567) (lf 18143888220177)) (node (lf 4094009381) (lf 51133398294557) (lf 3252619) (lf 4094009381)) (node (lf 12819341499) (lf 893035) (lf 12885426211) (lf 12819341499)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 909359) (lf 11274838056)) (node (lf 117108257235091) (lf 99135754491495030974873608) (lf 3375385) (lf 16107044971)) (node (lf 319523) (lf 123709085556937) (lf 3473749) (lf 319523)) (node (lf 26941055115281) (lf 1135030266232471756) (lf 92368640737296) (lf 26941055115281))) (node (node (lf 13355786375) (lf 35738356260897) (lf 132506990543024) (lf 123157382692916)) (node (lf 1253401) (lf 1053962173398220994) (lf 3408169) (lf 1253401)) (node (lf 2751782919) (lf 1531274456545771540) (lf 3375457) (lf 2751782919)) (node (lf 483379) (lf 1585320401457348688) (lf 13087473688) (lf 483379))) (node (node (lf 7379454313395251101828) (lf 811075) (lf 1711436586065559612) (lf 13423370312)) (node (lf 33537319477275) (lf 7449747535) (lf 3359031) (lf 33537319477275)) (node (lf 1433773) (lf 6376104027) (lf 3285391) (lf 1433773)) (node (lf 170428463366166) (lf 7047012391) (lf 13422362652) (lf 170428463366166))) (node (node (lf 15944596496403) (lf 47834058006599) (lf 3162371) (lf 131954818023496)) (node (lf 53330676293661) (lf 62127843434569) (lf 3342661) (lf 53330676293661)) (node (lf 15906218149) (lf 53332555767837) (lf 3375485) (lf 15906218149)) (node (lf 35738222026805) (lf 1941739) (lf 13422362659) (lf 35738222026805))))) (node (node (node (node (lf 1204357) (lf 35738221977645) (lf 13429734148749316948012) (lf 1335382)) (node (lf 29139004497941) (lf 5839118407) (lf 3326211) (lf 131955623329876)) (node (lf 10625612834976674545680) (lf 44535388905489) (lf 3490121) (lf 10625612834976674545680)) (node (lf 7449485359) (lf 68725718491165) (lf 3539325) (lf 7449485359))) (node (node (lf 9463472261) (lf 864795044787683500) (lf 62129856946257) (lf 123156577386536)) (node (lf 810731505810817156) (lf 114362699792580) (lf 3522841) (lf 810731505810817156)) (node (lf 29140078370853) (lf 123709085524113) (lf 3424599) (lf 29140078370853)) (node (lf 62126769446929) (lf 6510338135) (lf 116557896908816) (lf 62126769446929))) (node (node (lf 40134925950981) (lf 1441187619047604256) (lf 811059) (lf 12885450816)) (node (lf 1261025489527685140) (lf 6241755205) (lf 3195179) (lf 1261025489527685140)) (node (lf 22542605918217) (lf 14765695172) (lf 3514795) (lf 22542605918217)) (node (lf 1387141674136125460) (lf 123709958095056) (lf 10201423896) (lf 1387141674136125460))) (node (node (lf 927837190414786694) (lf 46734143692805) (lf 16980476092) (lf 15033172035)) (node (lf 51131384602653) (lf 7449731087) (lf 3522871) (lf 51131384602653)) (node (lf 1925295) (lf 14967070875) (lf 3482023) (lf 1925295)) (node (lf 1482905) (lf 1612345847780524070) (lf 1925148) (lf 1482905)))) (node (node (node (lf 1335431) (lf 68723839311917) (lf 16980484301) (lf 1925283)) (node (lf 46732801155093) (lf 113263053914246) (lf 3482023) (lf 1925206)) (node (lf 12953329817) (lf 53331750363153) (lf 3260747) (lf 12953329817)) (node (lf 12819226767) (lf 139103053766869) (lf 3441023) (lf 12819226767))) (node (node (lf 13221666949) (lf 4362592315) (lf 111225344864161882050265136) (lf 138549740404776)) (node (lf 47830433718291) (lf 12175328519692063703106) (lf 3440925) (lf 47830433718291)) (node (lf 12148088997) (lf 5839167571) (lf 3391835) (lf 12148088997)) (node (lf 132503030849681) (lf 12913153249393756520526) (lf 10200776728) (lf 132503030849681))) (node (node (lf 40134926082057) (lf 12953559201) (lf 8389615707) (lf 12885606464)) (node (lf 10268893333) (lf 14832771277) (lf 3178801) (lf 10268893333)) (node (lf 57727649128485) (lf 52232641470535) (lf 3424615) (lf 57727649128485)) (node (lf 12685058197) (lf 123709957996704) (lf 286748) (lf 12685058197))) (node (node (lf 7674638256168252850312) (lf 13758963909) (lf 8255168575) (lf 16107724912)) (node (lf 999903581619568790) (lf 16040730831) (lf 3473729) (lf 999903581619568790)) (node (lf 3288703013) (lf 68725987057755) (lf 3473779) (lf 3288703013)) (node (lf 105565197238424) (lf 7584161833) (lf 11275624488) (lf 105565197238424)))) (node (node (node (lf 873787397950718084) (lf 68723570810909) (lf 925807) (lf 16912769148)) (node (lf 46732801122309) (lf 57729259970569) (lf 3178761) (lf 15772418144)) (node (lf 15101075617) (lf 114912858284177) (lf 3375445) (lf 15101075617)) (node (lf 62125695688745) (lf 139103053717709) (lf 83572547584016) (lf 62125695688745))) (node (node (lf 4764803079) (lf 516155) (lf 132507124990160) (lf 109963242962996)) (node (lf 5838659603) (lf 1695939) (lf 3227941) (lf 5838659603)) (node (lf 3154452519) (lf 5839151123) (lf 3342685) (lf 3154452519)) (node (lf 8855301943827497320616) (lf 1843297) (lf 98966247473176) (lf 8855301943827497320616))) (node (node (lf 110511187435657) (lf 565315) (lf 2072701) (lf 131954281152576)) (node (lf 1270046982634954770) (lf 15906611405) (lf 3473717) (lf 1270046982634954770)) (node (lf 11342749833) (lf 1540278906820018198) (lf 3178861) (lf 11342749833)) (node (lf 170428463464486) (lf 15839297700) (lf 12885426204) (lf 170428463464486))) (node (node (lf 10134659219) (lf 14295801989) (lf 210014908956734) (lf 13422477384)) (node (lf 35736342732825) (lf 16040845519) (lf 3178821) (lf 35736342732825)) (node (lf 7315365933) (lf 68725718605853) (lf 3449251) (lf 7315365933)) (node (lf 12685107355) (lf 909419) (lf 12886237248) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 132507191861423) (lf 13087604776)) (node (lf 117110136283283) (lf 12101532526851584983048) (lf 3408153) (lf 16108052592)) (node (lf 417827) (lf 114912724066449) (lf 3490133) (lf 417827)) (node (lf 62125695672361) (lf 1826911) (lf 98965710602256) (lf 62125695672361))) (node (node (lf 1122313) (lf 35738221944865) (lf 1007715) (lf 12080472116)) (node (lf 18143619768341) (lf 1679437) (lf 3424553) (lf 18143619768341)) (node (lf 385063) (lf 1531270608053633044) (lf 3408225) (lf 385063)) (node (lf 417811) (lf 1585320401457348640) (lf 109961363914776) (lf 417811))) (node (node (lf 112161729912964) (lf 1614019) (lf 14020088513050138345532) (lf 14227767363)) (node (lf 33537051025429) (lf 6375989319) (lf 3408183) (lf 33537051025429)) (node (lf 1417379) (lf 6376087635) (lf 3375473) (lf 1417379)) (node (lf 1396149972701069334) (lf 7449894951) (lf 14227767324) (lf 1396149972701069334))) (node (node (lf 46730922074131) (lf 5302198343) (lf 3187075) (lf 138551887888456)) (node (lf 35736342700049) (lf 62128917192783) (lf 3375433) (lf 35736342700049)) (node (lf 15906349229) (lf 68725987057741) (lf 3391869) (lf 15906349229)) (node (lf 35738222026781) (lf 1958123) (lf 13423108168) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4a353c28106a5 0x1502354c287074a 0x11da2a0c4a10aee 0xcbc1aa46ab889a) (w 0x1164220833a8d5b 0x1ac622084768d5f 0x127424a852306b1 0x6e404781c68d67)) (q (w 0x1ade2c585228d6b 0x111c0ed46b989fe 0x12442a884e507ce 0xd64294852b091e) (w 0x123e14083f10276 0x127435dc58b09b9 0x6e406381d90d7b 0x15fa360c08f0d7f))) (q (q (w 0x1b1629f86c38b02 0x1b261df86c788b2 0x56c11c813503ad 0x120c25a84c90256) (w 0xc23e848108fe 0x1b3605a80c68d97 0x1192367c41708e9 0x1adc24e46d18816)) (q (w 0x1b5622181d88da7 0x12442c784e508ee 0x1b5e293852b091a 0x1b661d983b10579) (w 0xcf236dc44906a9 0x162c2c446dd865e 0x1582370c57d0dbf 0x1b8e21584590d86)))) (q (q (q (w 0x824372c087038d 0x7b430d46e78892 0x190c20586448dd3 0x1bb620586888dd7) (w 0x160425646ef8d0e 0x148c2c58516895b 0x13542bb84ae8de3 0x1bce2c084ea895f)) (q (w 0x142a374c1eb0dd1 0x162c29e450b8af6 0xcfa37bc5890deb 0x15ac22546f98de2) (w 0x15dc26a456b892a 0x1bf62b385288df7 0x1aec26846ff8aa2 0x1c0e2c085188e03))) (q (q (w 0x9c415447058a7e 0x148e37a85228e0f 0x151c2a246f586a6 0xf04384c4f10a8b) (w 0x1c3637984d28e17 0x1ba42da81e90b71 0x1c3e2bb851a8dd3 0xd4c388c44108e5)) (q (w 0x9b613683468e27 0x1c560f381ed0c31 0x13a238bc23308ed 0xc9415547198b16) (w 0x1c7635d84e88e37 0x174a38fc24703ae 0x6e40e4472183da 0x1c962c5855e8e47))))) (q (q (q (q (w 0x102c23647278a96 0x15862c085608e53 0xabc265853b0a21 0xb9c389472b82b6) (w 0x88423442e385c6 0x1c4e0fd846885cf 0x1224266472d86d6 0x1ac41a944cd82b6)) (q (w 0x1cc62c084d28e5f 0x147c399c54709b1 0xcfc39bc1c90e6b 0x162239dc1b90e73) (w 0x151c28f47198e32 0x1cfe2c5854a8e7b 0xcfa3a0c45308ed 0x132c0ad47438892))) (q (q (w 0x1c9639285888997 0xaf23a2c3650795 0xf44179836305a6 0x1ac41aa4747879e) (w 0x1d2638e82428d63 0x71c37dc6fb0b05 0x21c1c0821708ba 0x1d3637d845c8e97)) (q (w 0xd2a3a7c38108b9 0x15c069475184e2 0x644079824880af 0x75c35d857c8ea7) (w 0x1d56226823308ba 0x18e23abc2d107a5 0x75a3acc5c103ce 0x13a4121475b8466)))) (q (q (q (w 0x8cc3a481d68ebb 0x1d86379857e8ebf 0x15dc27647638486 0xd9c1da4765897e) (w 0x1d9e13883d8876b 0x1cba3b4c12502a1 0x1234248858f0a56 0xe9c0eb84e109ca)) (q (w 0x4941ea472f8466 0x149e2bb85268ed7 0x1dbe1a9876d8b1e 0x1cbc22184490e2e) (w 0x15dc270472f874e 0x11dc0eb84e18b1e 0x1dce02685968ee3 0x13243bac5750901))) (q (q (w 0x5f420947778006 0x5b23bcc3d307b2 0x15dc25f4225844a 0x87610e8224897f) (w 0xabc00187750a19 0x1b1e36383bc844b 0x1dd6245857f08b9 0xf0c3bdc6c508b9)) (q (w 0x125426e81da8efb 0x1e060dc81c48eff 0x14023c1c3a706a5 0x1c7a3c2c5190b02) (w 0x103c1e9471f8466 0x1e260dc81d68f0f 0x121a3c5c12f07a9 0x151c29544878912)))))) (q (q (q (q (q (w 0x9a23c6c4e50913 0x142427bc47f09ee 0x8cc3c4478f855e 0x1e4e11987708f23) (w 0x1e561be80950679 0x11723cbc26307b1 0x15f422e4799889a 0x1bd637a83be8f37)) (q (w 0x146c246858308b1 0xcbc1a9479d867a 0x1e863b1845c8f3f 0x71c3d1c70d0485) (w 0x1e9e18683c28f4b 0xefa3bdc77b077d 0x8442ea47a98a46 0x1eb63b0845a8f57))) (q (q (w 0x116a3d7c78d03b5 0x1b0c24f47b1880a 0x141e2a385068f67 0x129a3dac42908b5) (w 0xc4c1e044a78926 0x1ee604485d48f6f 0xd0c3ddc70f0b05 0xf64200826308b2)) (q (w 0x110419e47bd87aa 0x160c28f87bf88ba 0x135426c848d0922 0x120c24080028923) (w 0x123428d833c8903 0x11740e385830892 0x4941eb44838922 0x13563788782891b)))) (q (q (q (w 0x32a28dc32f067a 0xb2422c451f8092 0x11fc2ab84068f83 0x139a3e1c2af0a12) (w 0x1f160eb84e78926 0x136a391c08f0e45 0x1ddc0ad44938926 0x1dde200845889b7)) (q (w 0x110c248c491038d 0x1326264815a8f8f 0xaba3e4c44703ad 0x8640b6450d8a1a) (w 0x1f2e220845c8433 0x122c28c857f0676 0x15962b385648aff 0x160424f45438a86))) (q (q (w 0x1c043ad44d389a6 0x1f3e04485e88f9b 0x1f4608180f90bad 0x128c282c5670a09) (w 0x1ee604787b88fa7 0x3323eac2090bcd 0x110c38b47d78fa6 0x13742c4875b0fb3)) (q (w 0x40c1e0853d092a 0x122c28c8342892b 0x13c025859c8b13 0x1f7622184768fb7) (w 0x1af60ee86bd0195 0xcea3efc703093d 0x11f400147e186f2 0x146419e447f88fe))))) (q (q (q (q (w 0x1adc268448b8916 0x13062b384c08fc7 0x13dc23e47e58946 0x1b4c1ab447d8006) (w 0x1f9e05a84f78d9a 0xdf41df47e9865e 0x1fb63d783568fd7 0x31a3f7c0b50372)) (q (w 0x32a3f8c33d0fbe 0x2242eb47f38162 0x12862bb84a08feb 0x1bd23fbc37d0ba9) (w 0xcbc3c147f9874e 0x1bce37985188ff7 0x17823fec1130b51 0x6e40ed47ff8412))) (q (q (w 0x1ec1b583489003 0x201613b83d89007 0x1e8622682330f41 0x1172403c7490f11) (w 0x12a2404c1c70886 0x82c40344a98af2 0x129439981c6900f 0x202e13882ac8e67)) (q (w 0x1892406c271068d 0xdf428d480f874e 0x162c25d4811812a 0x124226ec4dd1027) (w 0x712248c217012a 0x142c29c47a38f46 0x1e341ab450b855e 0x17520efc1df0a73)))) (q (q (q (w 0x87c10c478d81fa 0x87e38081c68433 0x2056123871d03b9 0x205e1ec82d507a9) (w 0x206604480f70fd1 0x124240dc0f70bc5 0xe142414491870a 0x1eec22e481d842e)) (q (w 0xe1440fc6dd0f77 0x332410c217012a 0x13c0aa48238fca 0xf8c21f847a904b) (w 0xd5c22283e2904f 0x2241c286dc9053 0x20b61c983469057 0x11341c287bb0679))) (q (q (w 0x20be20b84728f77 0x10ca418c3850679 0x15dc2c747258e4a 0x1e163c282a29067) (w 0x20d635686f10679 0x169602780490b49 0x86611086a30431 0x20de1f486ff06ad)) (q (w 0x20e620d841d0e55 0x158a41dc44507cd 0x153c21685638aee 0x8e41d5872a907b) (w 0xb6c1628405046e 0x10cc216847508e6 0x162c2bb855f0b1e 0x4ec1f4854b0a9e))))))) (q (q (q (q (q (q (w 0x10ca41fc417089a 0x20f41f248418abe 0x1b743788356907b 0xf9a421c32f0502) (w 0x14ac22385470aa6 0x211621f83e28a57 0x77a423c38508b9 0xf420efc3570a56)) (q (w 0x21261ca852b863a 0x1b62419c8330a9d 0x154236cc6350c82 0xc641e745678ace) (w 0x152e409854a9097 0xd02409c2fb07a1 0x158c281484d8e6a 0xc4415184350a07))) (q (q (w 0x20ec1ab4563809a 0x2146192843a909f 0x19f2429c40b08cd 0xd2a42ac6910502) (w 0xb441e840a38146 0x121e243800285a3 0xa8242bc71908f1 0xc4420b84330a06)) (q (w 0x10b42b085188623 0x6842d64503867a 0x13d427945198346 0x165c0d285ca89e7) (w 0x105c140883689eb 0x154437e86ac8ac3 0x22419787ba8aa3 0x1eee41984788dfb)))) (q (q (q (w 0xd222a7c5770a9d 0xe7c1e545778726 0x88c10d816c906f 0x216604a88308437) (w 0x195a41ac32f1069 0x21762d0885b834a 0x11d242fc36b106d 0x8442ee4861889a)) (q (w 0xffc21148638cfe 0xa3e130828e8847 0x9e2210c3ff0841 0x984146427984be) (w 0x104e1fe8412851b 0x1022099c1230265 0xfd4203440987ea 0x9ae12b826a880f))) (q (q (w 0x4aa134c25704d1 0x97c3a3412b8236 0x207604a881c8e8f 0x158a171c3ad05c5) (w 0xfb42b04563834a 0x20e61fb88388ac3 0x20fa188c3ed0621 0x46c365483f87de)) (q (w 0xe24280028d97 0x56a03ac49900e9 0x131c0ad4485898a 0x126628482ae82b7) (w 0xaba262c50f055d 0x144c15744c78a22 0xba628a82e8855f 0xd82284c52f06c1))))) (q (q (q (q (w 0x15b422543618a62 0x14462b9844a8a1f 0x112a289c5710895 0x162c174444b8ade) (w 0x1d62c0807485d3 0x143a284c5810a11 0x151c252450f8b02 0x12162bc8484894b)) (q (w 0x56a24cc5790931 0x15d425b415b8af6 0x13e62ae84f8896f 0x12aa262c55d0989) (w 0x14ec27d44ab8a76 0xe29d800289f7 0x5a263c53b098d 0x97c00b42b7856e))) (q (q (w 0x95612a801684bf 0x5a130c261002d 0xaec00b42b38566 0x145630f80168577) (w 0x5a297c65d002d 0x192400b45318cc2 0x151e33980168a77 0x5a2aec66f002d)) (q (w 0x16f400b456d8cca 0x15c633480168adf 0x5a2b9c635002d 0x5415e40178bb6) (w 0x15d62fd82bc802b 0xaf2005c00b0579 0x183c2ba40118022 0x9562fc8254857b)))) (q (q (q (w 0x14ba28ac5ef0a29 0x180c298452f8bfe 0x14ee2fb853a8a63 0x15722a3c6170a8d) (w 0x181c2b6455d8c26 0x15be2d9856e8adb 0x15ca2b8c60b0ae1 0x174400b45738be6)) (q (w 0x158e1f98562802f 0x15d6104820b0bd5 0x7622bcc3251015 0x16062ca857b89ce) (w 0x190a2c5c2810c6d 0x82c3d545bd882e 0x17ee36b86ac8bb7 0x89619983310449))) (q (q (w 0xd0a307c30d0545 0x71a30fc0cd0fbe 0x18d639887030e86 0x136a241c7c70905) (w 0x120209bc137027a 0xe8c3a0413d815a 0xbfc18482ae89b7 0xfd41fb842c85ff)) (q (w 0x131c2ad84088613 0x136c37b83be8813 0x762324c36d0746 0x1986056865d837e) (w 0x19961b683a3077d 0x952334c13b07cd 0xa337c09f014a 0x5429d407d80fa)))))) (q (q (q (q (q (w 0x76a339c00b0022 0x2c409e47418272 0x1d0e1bd83c2827b 0x11723d5c3fb08b1) (w 0x61c23a445188a2 0x95c19d4187830a 0x121426747c784b6 0x8dc0eb41ab8356)) (q (w 0x111c1f3480b837a 0x1eae1fa87aa90cb 0x219e08e811b02a5 0x11420b8c17108c1) (w 0x23406648698402 0xfdc239486b8086 0x13c150486d87f6 0xf0416e847290df))) (q (q (w 0x8bc12142dd8752 0x21ce018825e90e3 0x1fca151c30f0545 0x840a947f38082) (w 0x5c60b9817090eb 0x55243bc14703b5 0x185c10c48798982 0x48c43942198442)) (q (w 0x19ce32a867290e7 0xe6a22ac45508e9 0x10f243dc34b05a6 0x21c243ec4590802) (w 0x66c26548718402 0x442b6487f8326 0x220634780150016 0x91c3b2c76502a9)))) (q (q (q (w 0x221627982429107 0x762443c857048d 0x1f6635d86df0fb2 0x11da2a5c54b02a9) (w 0x4ec0a948898dbe 0x6cc08982529117 0x94e11c84ca8227 0x1e621cdc2b90735)) (q (w 0x139c2aa47638ec6 0x1eb63d68242911b 0x223e1d483a30a19 0x11e2448c703067d) (w 0x1c241df48938b2a 0x225625280c48e13 0x1f960aa87e50195 0x5a44bc381077d))) (q (q (w 0x1aec0ec4899814a 0x27c130489b89d2 0x226604f8898913b 0xa9a3ecc2330fb1) (w 0x91a015c2ab0056 0x1f6611987d909d2 0x205242dc1a110b5 0x1aec0ee489f8276)) (q (w 0x27e04f834a9143 0x1da2451c13b1105 0x1c1419e4769897e 0x122a453c3bf114b) (w 0x1bdc23948a98112 0x113423946f7877e 0xa8e02582a29157 0x197a418c0891061))))) (q (q (q (q (w 0x13ec2ad48ad8f8e 0x75a27dc40704d2 0x76a2adc231027e 0xc09e88af8282) (w 0x196a458c4cb0992 0x22ce12c82570532 0x22d6037802700d9 0xef245bc20b08b5)) (q (w 0xad41cc48b9861a 0x9c02f4399873a 0x1faa013c06d00de 0xe142e9405f81fa) (w 0xecc18a83ce80db 0x105c22686e2873b 0x3b40c780668dc7 0x19e15c83b101de))) (q (q (w 0xa3a0c7c50f0b19 0x164c23c47eb85e6 0x22f61b583ca9177 0x36a188c2810621) (w 0x11041aa48bf83ee 0xefc29183549183 0x11343ba858c8a47 0x230e20b84788eeb)) (q (w 0x1a9a291c4410a45 0x122445d483b9076 0xba245dc6a7082e 0x1adc20c827d05c6) (w 0x1bfc1f142e38dbe 0x231637f83e685d3 0x20a2188c04b0621 0xa82414c6b70e7e)))) (q (q (q (w 0xc9421e48c789fe 0x232e3b6882e9193 0x922466c32f0ac1 0xf3a0b8c20f02e2) (w 0xd7c19e48cf864a 0x2d41ab435f86ba 0x32c02585a291a3 0x235604485d891a7)) (q (w 0xd2246bc1b9038d 0xf2a017c347005e 0xdec3e341198232 0x236e04380c691b3) (w 0x1fa246ec27704a9 0x1b5c1ad48d591aa 0x238604487e891bf 0xd24471c07904a9))) (q (q (w 0x1b5a472c365005e 0x89a473c3a70466 0x4441e548e983ce 0x9043da847491d7) (w 0x15ac275858d0afa 0x96c0dc820b0a1e 0x1ed6119844d04ba 0x23b612d825911a1)) (q (w 0x23b4477c8eb0b75 0x23c612c87fb0cce 0x1b3202fc3a700bd 0x23ac2dd80f70112) (w 0x129c29e805f0cce 0x1764478852d0d6e 0x197a478c36506ce 0xcfa478c8f111ca)))))))) (q (q (q (q (q (q (q (w 0x176412b825b0112 0x23ce47685250e06 0x17623e3c3850f8d 0x19c417386331022) (w 0x1e0c292870311b2 0x23cc2dd81190cce 0x23c432388e50cbe 0xd9c12d82590cc6)) (q (w 0x1cd40e3411986ca 0x204605088e285cf 0x1762471c0950bb1 0xcac1e648e581fa) (w 0x8cc2b5875c879b 0x96c1e480f3089a 0xf2610581b904ba 0x1e6a3aec2110bb1))) (q (q (w 0x96c0dc820b0ad6 0x2c12a479b84ba 0x23ce18c88f1802a 0x71a47ac66b059e) (w 0xbc4078484d909a 0x2540e348f7879e 0x23ee0be813291f3 0x96c471c8e3067d)) (q (w 0x96433448fd84ae 0xc8447948ff84ba 0x15ee2bd852c91e7 0x2d43c183a70dad) (w 0x198c480c25b04b2 0xba482c2331207 0xd2a483c2550726 0x24142dd80a111ba)))) (q (q (q (w 0x237612a89070cce 0x90a235c40f08d5 0x25410483410de6 0x16ea379c25704b6) (w 0x1bcc31981e71206 0x17641be80fd0466 0x1adc3fd49038c8e 0x240c32f49058a2e)) (q (w 0x1872481c64711ba 0x1bcc31981e50ac6 0xc6c33685a301f6 0xe741e7865b11ea) (w 0xdac1d9823304ae 0x1bce3f486628ac7 0x3cc08885bb0112 0xe54200800b0ac6))) (q (q (w 0x22fc2ec846908ce 0x237432f89030cce 0x95408c866b04b2 0xc6c1e742558c8e) (w 0x22fe47686628ac7 0x145c35b81eb0b76 0x95c12d80950682 0x198a46ec36b0bb2)) (q (w 0x96407c80870fce 0x7ac2dd47e784b6 0x197c48386670fce 0x78c234863311ba) (w 0x9542ec80db03ee 0x3e427b42558232 0x149227bc25b04b2 0xe4c32f88ed0b12))))) (q (q (q (q (w 0x95c04384f70cce 0x198c2ec80b506d6 0x7ac2dd81e30c66 0x3f43fc458988d2) (w 0xdac1ca86670bb2 0x11ae235825b04b2 0x1fe202bc10d00ad 0xdac472825b04b2)) (q (w 0x168c1d98562821b 0x3a22b1c0f301f6 0x254257c1c7095e 0x79c31981b90412) (w 0x197c2b188e10b76 0x43433383930bb2 0x11a406a825906d6 0x191c331846b002a))) (q (q (w 0x199a235c66b0b12 0x1e42bb8349021a 0x1cf41b58340821b 0x2540e384d908ca) (w 0x95c12d810d0cbe 0x79c31981b903f6 0x96c04a884c821b 0x5fc086456384ae)) (q (w 0x7dc2ec81e7044e 0x11ac0f586630c8e 0x162640c85d8821b 0x7ec27982330485) (w 0x1764468852d01ee 0x1f9e331825b04b2 0x149227bc0b509ed 0x15dc32f88ed0c6a)))) (q (q (q (w 0x21c12b84f70cce 0x8842ec86330cc6 0x4342dd87e70c8e 0x95403c846b03f6) (w 0x21c25740798232 0xd2a086c1b9042e 0xd22110c34905a6 0x18cc337825590f6)) (q (w 0x19c41c080d5021a 0x11ae2ec866701f2 0x952257c1e30c8d 0x46423585bb1022) (w 0xfc447f425580f2 0x13de44d824288d7 0x684123466f8416 0x198c48288d88fcf))) (q (q (w 0x96433382550cbe 0x23ca12ac0790ce2 0x113438b47f98cd6 0xdac3fc83c89023) (w 0x18cc3da879b0cda 0x204240cc44d03ce 0x96c1cf844d031e 0x20640c7c1b904ba)) (q (w 0xf8a40cc1e70c66 0x105c367884d9066 0x95243dc25d04b2 0x46403c86711032) (w 0x105c426882e9033 0x2136226825d04b2 0x206640c81eb0c8d 0x1e8246cc1b90a1d)))))) (q (q (q (q (q (w 0x18cc0f186470422 0x3cc1b585d9021a 0x35606a83cf078e 0x6e4287854d11fd) (w 0x7a40f1861d0c66 0x19c4226825d04b6 0x13cc3ae8240821b 0x2d41ad48dd8466)) (q (w 0x23760d188dc86b7 0xd6e12d825906b5 0x144c24488e58cc6 0x113412e825b0372) (w 0x204425748f3873e 0x18cc47284890b26 0x144a257c39f11e6 0x113412e825b0372))) (q (q (w 0x23963fc80d48a27 0x187447288dd0cd9 0x12bc0f181e50c8e 0x122428986330a5a) (w 0x144e11986ce895f 0x22fa1a6c3910699 0x46403c8671095e 0x1e612a88190b76)) (q (w 0x19b208cc1e30c65 0xfbc43d425587da 0x206620583d4895f 0x13c14f86b911a1) (w 0x79c30e85bb07e6 0x95c12d825903ca 0x11a40e785768d73 0x1ae4336487b8726)))) (q (q (q (w 0x119c0e683d48d73 0x1ae635c88dd8816 0x78c2dd85890c8d 0x23aa2c4c25903ce) (w 0x7dc06d80a706ce 0x1ae4002800d08d2 0x199c2bb86670726 0xbb4190801091cb)) (q (w 0x23d61e583d106ce 0x1e7c476839f11dd 0x1c0c47148ef84b2 0x95c12d88ef0a4a) (w 0x1ae4319865f0cce 0x16ec08880f091c7 0x1adc42188ed0156 0x1940fc80950766))) (q (q (w 0x36c2ec80110a2e 0xdac1b28395115a 0x18cc472865f11c6 0x199c006866b0d72) (w 0x16ec0f6861c8d73 0x1adc39f88ed08d6 0x238e19c88ad0a2e 0x239608880bb01e1)) (q (w 0x234e079811511a5 0xc6412ac2550531 0x141446983cf05f6 0x23442968529094e) (w 0xecc12b825b04b2 0x7e447285bb016a 0x4406d83b300ca 0xd94471865f0722))))) (q (q (q (q (w 0x199c006866b06d6 0x23d417d825491c7 0x129c28288d307a2 0x2d4468852d0a52) (w 0x95c12d866b04b2 0x19b41f6884c84ab 0x4441e588f5073e 0x238c33582550b76)) (q (w 0x198c33386b90ce2 0x3541cf88de84ab 0xc940f385bb016a 0x79430e84af0cda) (w 0x8cc226825b04b2 0xdac19283c881ab 0x63c3da879b0cda 0x35622680d50c66))) (q (q (w 0x7ac1e788f30b75 0x7a430e418f864a 0x19b420b83eb0276 0x6e42258567031e) (w 0x113412e825b04b2 0x35432381170232 0x1554273875a81ab 0x12bc1f584430233)) (q (w 0x4ec12e8259082e 0x21ec32f418f8466 0x1d1c15643c98b12 0x14e02981110556) (w 0x764272848911d9 0x14c225c5bb016a 0x6e403c866b064a 0x7b422540538c66)))) (q (q (q (w 0x14c336818f0c3a 0xf2431981b90466 0x95432d80d50ce2 0x14e03c86630cce) (w 0x441b3c3670e89 0x112e08b839d1092 0x19c422580530c8d 0x95432d866b01aa)) (q (w 0x14e03c86630cce 0x16ec30e813b0fdd 0x78c0f581e90c66 0x1cba03cc25b04b2) (w 0x7b430e80d58276 0x191c11989010b76 0x198c03cc25900f2 0xe9c408405380a6))) (q (q (w 0xb46168846c84ab 0x90a225c07b0ea1 0x78405444af81ee 0x443fc40a981a6) (w 0x162608883d083c3 0x78235cc01111e1 0x1ae20f0c3190cd6 0xe341b4466b8cd6)) (q (w 0x1cbe173833e8d73 0x19aa3a2c2330481 0x1fbe1d987b58762 0x1e6a3fcc271054d) (w 0xb341a3479b889a 0x213608883ce859b 0x198c1a986f10f8d 0xe5432f86710bb2))))))) (q (q (q (q (q (q (w 0xe7c12d82590722 0x22b22c4c589109a 0x2352378c36b0722 0x882426c0f304b2) (w 0x213432f80c700f6 0x1c0c37883d101e6 0x2d42968525094e 0x198c2c485bb06b6)) (q (w 0x83c3d84221873e 0x145c35b88be86b7 0x197c2ec80890682 0x8841e3836b0722) (w 0x95c12d85890b76 0x6e411981d88443 0x191c2c4c0b50683 0x7940f485bb0c66))) (q (q (w 0xfac09d861d03da 0x97412c8663082e 0x144428784e70a9a 0x6e412e825b089a) (w 0x19c43ae87a087d7 0x78c32386630792 0x45c0f743c981e6 0xe4c3cd86708de3)) (q (w 0x23c379475d86d6 0x7a4323875d0cbe 0x3cc12c85bb0de2 0x158c32f45bb8c66) (w 0x191c2ec875d0412 0x6e41b585bb03d6 0xf3c1b583c90c66 0x88611087ef078e)))) (q (q (q (w 0xa7427f873f08d5 0x196c2d183f3009a 0x78418a831b0cda 0xbec12b82590cd6) (w 0x63c0868646853b 0x436192866d07de 0x11ac2a687030f8d 0x197c2ec810d0cb6)) (q (w 0x88402983690716 0x436110829d08ae 0x105c2358727085d 0x196c2d183f3034a) (w 0x78418a831b0cda 0x11941b484010cd6 0x152a0c7c2fb00a6 0xfcc0d2846b009a))) (q (q (w 0xc6c336865b0b46 0xe3433581e1062a 0x434338813b031e 0xbb43da410d8442) (w 0x436110810d031f 0xf8c2a985071165 0x97412c829107da 0xe34338425d882e)) (q (w 0x18cc33583eb06d2 0x97432d81e5062a 0x187411082fb00a6 0x113440e429d821a) (w 0x197c2ec86330793 0xe341c581e50ce2 0xa7433681e106d2 0x43430e822100a6))))) (q (q (q (q (w 0x19b2029c221031e 0xc7432d82fb04ba 0x14e11080530642 0x224a086c1a30865) (w 0x1e4333418f89ce 0x322029c66300a6 0x7ec42940798fbe 0x88607e824283c3)) (q (w 0x90a12ec3250559 0x2d4374429d8416 0xfae04786cc86d3 0x14c2217c6db03b5) (w 0x1a14008800b002a 0x1d541dc877088d7 0xee6119844d0ebe 0xab417a803d051d))) (q (q (w 0x8e43954507854e 0x1134364454b846e 0xc4099455386f6 0x20c04b84868ac7) (w 0x15fe1bd857e8b47 0x2c00880150add 0x7e406d45bb8b92 0xc5418e801081b7)) (q (w 0x2d436d81d883f3 0x5b232fc6b70d76 0x11a4232817f03ea 0x5fe06d80ec82db) (w 0x7d622682170e9d 0x9b2335c21508b9 0x1d04095426d8722 0x132400184b70172)))) (q (q (q (w 0xe9c35844b78996 0xdac41a46c98466 0xe04108877a8de3 0x47414083e68de7) (w 0x1c441aa474f8242 0x1d7602480cc8e23 0x18423cdc56707c9 0x17b442987b187de)) (q (w 0x102c3d847b583ca 0x7340f285ed07aa 0x1aec3ad47b18f6a 0x4743dac1530976) (w 0x17b43d8811b023e 0x1ec60f185f503ca 0x181407988e10b9d 0xab4300827b0e8e))) (q (q (w 0x166c193887b0556 0xfc02780490bfa 0x18340f285ed0f62 0x76a2cdc1e70b62) (w 0x1ebc1aa460d816a 0x1ec619783a70f5f 0x18023e3c0890b9d 0x31c03d87c70ea2)) (q (w 0x2d40ed84e5094a 0x17d4081811f023a 0x18240f385b103c6 0x1ed22cdc6050b36) (w 0x166c2fe83f1009e 0x16c408d811f023a 0x17b40f185f503ce 0x1eec1f2459b83ca)))))) (q (q (q (q (q (w 0x1eee27084748f6b 0x143a3e3c52511a1 0x1fbe090811f065e 0x17f43b381d10ea1) (w 0x1c6c2fe481d87e2 0x219c3a7827b007e 0x1b3c308881d07ce 0x113411987ef0c02)) (q (w 0x17b42cd86150242 0x137c0f185f503ca 0x165427185670982 0x16c405a81db09ce) (w 0x47c08e860503ce 0x11341d3882e8243 0x17f63cb833a8bdb 0x180608f811d0c19))) (q (q (w 0x183622683a708e5 0x47422683a70f25 0x4843048605023e 0x17d2090c59b0c2a) (w 0x1b72090c12103c6 0x3d4066459b86f6 0x72404385ce8c13 0x4842f887310236)) (q (w 0x1aec3c84611823e 0x184426f461589a2 0x16c60f585b10c02 0x1cc40e282090b9d) (w 0x47c08e875b09be 0x17d409085f10236 0xbb41e8411b8b62 0xb642208782823b)))) (q (q (q (w 0x1cd419e411f85ba 0x23243a983d08243 0x46e08d86048b63 0x173e226858708b9) (w 0x10e421e82ef0845 0xc601882788be3 0xb422fac3931019 0xb3c16642d1872a)) (q (w 0x18061c786d0859b 0xe6a204c3f50811 0xeb4171439b8562 0xde415742e385fa) (w 0x21403e460586da 0x1dcc2df407d8236 0x7c441c40858b4a 0x1164355847302ee))) (q (q (w 0x122436185090b26 0x2dc03986ad0a4a 0x1ce08d832f00a6 0x1aac0bb81f104a5) (w 0x1b0c2c987ab08b2 0x94e08d85250912 0x14c05c80030d4e 0x37c06b45a58236)) (q (w 0x101c20c84c706c2 0x7c411c84850aae 0x1164355847302ee 0x1b0c2c984ab0f56) (w 0x1494244852704a6 0x14c03985a50d5a 0x46c1328267065e 0x35e35b86a680e7))))) (q (q (q (q (w 0x145c22e80730679 0x1ce19780d70afa 0x1cc19d80d70a2d 0x46c23e4073865e) (w 0xcf439a81ca81af 0x1194233836b03f6 0x5de16a846c81bf 0x21ec32883a7091d)) (q (w 0x10ba0f8c64f016a 0x31a129c6bb0d6e 0x4ec129849d0896 0x1f4430d81f10c96) (w 0x2d443d8651074e 0x7c60f285b90c9e 0x23421b0c40b0f15 0x11b614080c90da6))) (q (q (w 0xf4223ec0b5009e 0x1684328836b064e 0x3cc07a87d1067a 0x14942538703018e) (w 0xcbc2eb80890a5a 0x3cc30f44ab816a 0xf3c1b5803f04c6 0xc941e382ab054e)) (q (w 0x9ec1cf83a70ca2 0x192c25588d10d5a 0x186c2eb808908fa 0x193405a832f06c2) (w 0x7c632785b903e2 0xf4c1ea82d30061 0x7c2018c40b0da2 0x1b4c35641f183ce)))) (q (q (q (w 0x2d44214361818e 0x16963e483e48957 0xf1a308c28107c5 0xa041ab46d3864a) (w 0x296052889c8e9f 0x35c15783730675 0x76a3a9c11b090e 0xcea0dfc0b7037e)) (q (w 0x1b0c38183830f82 0x11fc24d80988ee7 0x82c1dc40998236 0x4741e543b98372) (w 0x2dc05c8098823b 0x226c1204099816a 0x11e23c9c2330372 0xeac23947258e4a))) (q (q (w 0xeb4395479788a6 0x2a3e0c11b0756 0xefa3e4c3230636 0x20fa3f7c3c10586) (w 0x46c41c481d8236 0x4de08d81369073 0x89223fc11b08fd 0x46c24342258236)) (q (w 0x120608d8480890f 0x132a001c11b0005 0x46c26644cb8236 0x132608d84c8899b) (w 0x56a242c11b0909 0x46c395415b8236 0x20fe08d887e8e57 0x4f20d5c11b0355))))))))) (q (q (q (q (q (q (q (q (w 0x46c458413d8236 0x152e08d854a909b 0x12da2d1c11b0b45 0xc265411b8236) (w 0x219e4428594896f 0x12e224bc47f092d 0xd8225cc12b0006 0x442b8487f816a)) (q (w 0x221634b80150016 0x20fa449c487055d 0x226e1218249045a 0xf9244bc0fd112d) (w 0x227639f81db088e 0x107411c87bb0f11 0xb4c0bb47bb827e 0x22b604385de82ef))) (q (q (w 0x110c24848b1811e 0x8425c48b39042 0x89a25cc1c5038e 0x14320b2c15d02ca) (w 0x202245fc3a50742 0x1b0c3988385012a 0x234e10488f89013 0x163a46ac2651125)) (q (w 0x4ec23a8151097e 0x12fe226841707de 0x237e0dc80b503b1 0x1ca471c3fd08cd) (w 0x1e22039c44d074e 0x113436748e58276 0x1dae3b5815091db 0xf4c1ea81e30ac5)))) (q (q (q (w 0x322477c3fd02c2 0x101439548f1894e 0x23d6223861091e7 0x59c351821911c5) (w 0x23be0f488ee8433 0xd6247cc0b504a5 0x112446848ff816a 0x158c1e9490183b6)) (q (w 0xff40b0890387aa 0x241e05b8354920b 0x26619d80230131 0xe9c08180b50fb1) (w 0xe9c47383588fb3 0x1e2e1fe878a9213 0x1724485c0f70bcd 0x243e1a881dc921b))) (q (q (w 0x1a3a386c70d0481 0x19043ea8793016a 0x1e2c47786550322 0x1e2c0f685c88f17) (w 0x1a5c1d384948f17 0x1a3c21b82fb0656 0x79c2e483fd07fe 0x18ac32a813b120a)) (q (w 0x23bc0b081b7036a 0x20ea0b3c78b02ce 0x125c02841b58502 0xa2405c884e80a3) (w 0x125643281d6836f 0x243a24bc4e70e7e 0x1cfc0da478b89ce 0xff41ea41b58d6e))))) (q (q (q (q (w 0x8640f489048fab 0x5ac0b088e88433 0x11e41d3868e82c3 0x59c21c869f082e) (w 0x1a3a0b5c3fd07fe 0x1a142f380890d9a 0x17240b586970726 0x13b436f84a102c2)) (q (w 0x238c0fd824309d2 0x195411983fd08ca 0x24320b5c6a30432 0x86432a816b02c2) (w 0x237a0b0c6a311c6 0x8cc347816b8e92 0x190410581ed0b92 0x584477865503ca))) (q (q (w 0x172447786551216 0x4943ea421983da 0x86431581a3097e 0x58447786550466) (w 0xffc0b384390d3e 0x160423c416187fa 0x2d411988e70db6 0x1c425c4167874e)) (q (w 0x6e447281c703b2 0x82c3c8835b0282 0x165424984e7089a 0x8cc476858d0d86) (w 0x1b6c1f0877080e3 0x59c1d388e71212 0x20e20b3c0b50466 0x2d4466421986de)))) (q (q (q (w 0x1114308435b8276 0x163c293854f0d4e 0x18421fec3a70c1a 0x1c2412443ff8e4e) (w 0x1726414849c897f 0x160636b86db0b01 0x179e11980b51022 0x1842315c76f105d)) (q (w 0x18ac2c784450a9e 0x18461408417105e 0x1322320c2331145 0x7ec0e34655827a) (w 0x1a3e1d388fe8d0b 0x155a34bc1bd03ad 0x2cc243469f890a 0x113441746a3815e))) (q (q (w 0xde61bc872a8daf 0x240214ec1030539 0xd605a8037006a 0x132a01bc2c30869) (w 0xfa2117c235045e 0x21143674235882e 0x1dca36dc4170587 0x10fc1f24709865e)) (q (w 0x1f5620b882f0e93 0x1202414c13b0369 0x5040db483b8172 0x1e240a281c4836f) (w 0x13cc27384930482 0x1f9e08287e6828b 0x322422c0970901 0x10ca427c0410166)))))) (q (q (q (q (q (w 0x90216dc2e505b6 0x2e424340e381c6 0xd4c17088aa90cb 0x14d41c448a3875a) (w 0x10406444c5898a 0x23360d181548083 0xaba471c23308e9 0xa543c748e98706)) (q (w 0xd5c06482df003e 0xcfc16386ad06be 0x174a14ac32f067a 0xf8423c435f8112) (w 0x113438482ae87c3 0x10f2477c3ab075a 0x9f444948ff8816 0x6c43a490184ce))) (q (q (w 0xfec1fc856a90eb 0x6560ca84c88ad7 0x241609382070395 0x11dc1708453055d) (w 0x2542eb42e188f2 0x242e04a85ae88ef 0x24360dc81270d95 0x126427c827d04d1)) (q (w 0xb1c1c485330a6a 0xe0c1b9850c84d3 0x6560ce819489f3 0x6540c1805102a5) (w 0x54402984810992 0x35a09bc053026e 0x60e19e833f058e 0x67613282831201)))) (q (q (q (w 0xda29ac0950bd5 0xb6c1ae84c50596 0x49c10981ca806f 0xd5c05b847e8597) (w 0xb1c1c482690a66 0x239423883e885b7 0x4ec0ed44718276 0xe261ae83888a67)) (q (w 0x10da480c13b07d1 0x2dc32e490f85ea 0x244620881328cbb 0x1de23a3c1610e8d) (w 0x58410d477982c2 0x8760b0821c8437 0x42005c1610015 0x58400a401182c2))) (q (q (w 0x5b60b0816c802b 0x1f220fcc16103f1 0x202c0ca416182c2 0x14c24080510296) (w 0x43c08b85c480a3 0x52e0058572821f 0x2c0cac0150a8d 0x7e618e831503f2)) (q (w 0x178a3e4c4150875 0x242c2db480b822e 0x440a549138f72 0x2542e9414b802a) (w 0x245e04a85e8922b 0x145248cc5650859 0x3c248dc00b002a 0x19605d806502fe))))) (q (q (q (q (w 0x5fe00580110329 0x71425c816f0481 0x7f410384ca82df 0x12e629a8644832b) (w 0x166248ec2110ba5 0xa0c1ab491f81fe 0x248e19383ce9243 0x1752490c0b91241)) (q (w 0x940c14925870a 0x540088016924f 0x4143db49298016 0x14262278508820b) (w 0x7223dbc3850b5d 0x242a495c33f124e 0x249c0e5490b811e 0x246e008891a924f))) (q (q (w 0x1fbc35182d9055d 0x2fc04683c10cca 0x1ca216cc259074e 0x99c46a466586d6) (w 0x1e3e12b878e8e53 0x20c04b848109f1 0x4aa3f7c33f0676 0x1bfc3a7417582ea)) (q (w 0x150e2a184328dff 0x151435682d906a5 0x229216cc32f0912 0x17e197805f06fa) (w 0x105c476883307d1 0x159c2c987d49067 0x1b32452c5290912 0x1f7e197833f0fbe)))) (q (q (q (w 0x1fc2462c8c511a1 0x239c35648d581ee 0x122414a492d874e 0x139438184a5125f) (w 0xdec039493189be 0x24ce24088be80e7 0x20c22b4c4f30ad1 0x137c0ec48318e06)) (q (w 0x1d3c3b686ce926b 0xa240a081de926f 0x764221847483bf 0xd406549398dbe) (w 0x100e20188f2806b 0x91a479c0b51259 0x3fc0d384350ad2 0x10d617d83270b3e))) (q (q (w 0x24ee05a892d0c61 0x1e619f801d00f1 0x244a49ec01f067d 0x24fe0f281430e2a) (w 0xcbc0ec8443126d 0xf343218931016a 0x2d407980ff0b3e 0x18f438a85b706d6)) (q (w 0x1c542db87df073e 0x2384330819c879b 0x994262893101ee 0x249405a83ad079a) (w 0x17ec1ae87150b6e 0x7a431880b5127e 0x50c02987150b6e 0x10d41e343cd83ca))))))) (q (q (q (q (q (q (w 0x11941cf86430802 0xf3431b85fb0da2 0x2494322836b016a 0x1c542db81e90c62) (w 0x8cc0f2863d0286 0xf360f281e90c62 0x145c35b858b11a1 0x17543dc88d4886b)) (q (w 0x1c542db80b5065e 0x7940f486310286 0x7943fb83cd879a 0x1fdc48987f08fef) (w 0x18c41e68103065e 0x1c542db80b503d2 0x209a1e6c1e50286 0x14a424485670b26))) (q (q (w 0xa1c1d6841b06a6 0x209e07a87f08fef 0x139c2b388f503b1 0x23563a7852d0a52) (w 0x23d61c683950295 0x9f4408876d0f3d 0x1c0446f427d875a 0xa3a3b6c2330d6a)) (q (w 0xbae15482ad05d6 0x237a351c6a3055d 0x249611980b51262 0x76427284890e9d) (w 0x24de11981b9065e 0x5ba49fc3ad0e51 0x1ca24a0c4f30926 0x161c3f7879906e6)))) (q (q (q (w 0x2dc13e89410a42 0xcbc11989370172 0x168a3f7c1b90416 0x159c24481c7036e) (w 0x138c272873111de 0x8cc0ec85fb09be 0xa520dbc1b90416 0x136435b84a50e7a)) (q (w 0x17ee35a829589a2 0x1fbe02981430fdd 0x17ea038c05300e1 0x17aa2fdc08f016a) (w 0x137c39888ef91a6 0x17a49bc23303b2 0x1cd44694943812a 0x25160dc87950e6b))) (q (q (w 0x95401c89410b29 0x6e41dc892d0466 0xdec10584830106 0x251e1e680530286) (w 0x133439486050675 0x81c0fe855b09b6 0x250427387030b26 0x2e429685250912)) (q (w 0x24243fd87f7016e 0x6e40a1832f0466 0x175a26dc281079a 0x1e2484c44d1042) (w 0x121425a812b004a 0x1a7e34f840680f3 0x113430684270f39 0x17a2213c37b065e))))) (q (q (q (q (w 0x109c1de44918922 0x145c38186df0a7e 0x109e1bd832f067a 0xa04353843f05d1) (w 0x105c1d382e98c22 0x109a4a5c32f1293 0x1cd442c4427874e 0x1b8412a47358372)) (q (w 0x1c141de494d8f32 0xc841e84705867a 0x1cd639a85ae929f 0x25461e6832f0b72) (w 0x23c23f7c7ef0799 0x1ab4085852d0096 0x56c3e084b106c2 0x237c10282150472))) (q (q (w 0xe1414a89310d6a 0xda4255808f0706 0x14c1db81430fde 0xf340f68951011e) (w 0x56e05a81b68217 0xe7c37841b780a6 0xc9405a83cf07a2 0x23c08581b70c96)) (q (w 0x42e0f683cd12a2 0x6dc1b0c1ed12a1 0x129c1f541b7879a 0x6dc2eb88590a42) (w 0x42c07983cd065e 0x134c35a410b86c2 0x23c3388924836f 0x19641e681ed0b9a)))) (q (q (q (w 0x1c42e5410b8216 0x50c37481ed079a 0x7b42e6410b8216 0x1e2085c10b06c3) (w 0x1c8c46f81db0312 0xa544988205042a 0x14c0dc80b50bf6 0x42c0478143065e)) (q (w 0xb1c1c44079879a 0x1fc43ef887f0a6e 0x237c118823d099a 0x82410381fd1262) (w 0x19c432c80b50bf6 0xedc085808f00f2 0x171203cc3cd065e 0xf340ad894703da))) (q (q (w 0x1ba2085c05300f2 0xe26085815b8286 0xfae05a83a71069 0x19441bd8389011e) (w 0x42e03c83cd0216 0x8c41bc438986c2 0xb7c1d0820703fa 0x21fc2fd86c10fe2)) (q (w 0x40c16fc0b50fd2 0x19c432c8389011e 0xcbc03c810b0d36 0x173203cc1e9079a) (w 0x7414f410b83d6 0x7f427385050d96 0x1cbc290851d040e 0x760dc873b067e)))))) (q (q (q (q (q (w 0x1ca41d584530c21 0x235405c80b7003a 0xcbc14084170fee 0x1c0c49543798466) (w 0x12a425a43898e62 0x7f4095836d01b2 0x405b8075040e 0xe240e381c9067a)) (q (w 0x25140dc87310e06 0xdb40ce40d9865e 0xd5c01282688257 0x234c0e4833f067a) (w 0x139439887030912 0x6e419781d909be 0xdb62bd86ac84d3 0xa7c18280450d45))) (q (q (w 0xcfc28e85050532 0x116057832f0e52 0x1fb2057c8bd0679 0x9a2254c1410512) (w 0x234a134c3ab0466 0x249c31a41218242 0x1192258c7310e06 0x124c35a4537881e)) (q (w 0x1ab41b6823d0a5a 0x2d40dc808f10fe 0xdf407c87f0847b 0x15ee05a826886fb) (w 0xc4c0d385430209 0x230c1c4858c820b 0x8cc0dc832f0627 0x2540f685ae8a87)))) (q (q (q (w 0xd02351c3cd011e 0x1312360c52d09ce 0x13fc14c833b060a 0x105c17442998a2e) (w 0xc1602984da85d3 0x7602987290039 0x9a405c80b706a2 0xf3419783ad0756)) (q (w 0x14c351807908ae 0x11ec1ef8790898b 0x114c27385930a1e 0x7429685250912) (w 0x2dc14087f70f3e 0x6e4119836d0172 0x131435183cd065e 0xdac09085ae803b))) (q (q (w 0xc94197839f078e 0x1c6c0ab88188243 0x13161c4852487bf 0x2dc1ef827b0f3e) (w 0x8cc090836d0172 0x17142e585bf0372 0x14c35183cd065e 0xf7e00e81ed00f2)) (q (w 0xf341ef857b0479 0x1e402986a308ae 0x1e7a182c30507bf 0x14942c6879107c2) (w 0x1a8c0a180d909be 0x8cc18283a700a6 0xf341ef892d0172 0xf7e24e80c6860b))))) (q (q (q (q (w 0xc1419789490039 0x15342c686da803b 0x2e405b83510712 0x1e422b832f04d2) (w 0xf340dc83050d46 0x1e600e80530466 0xdb405c80b70625 0xc14351832f00f2)) (q (w 0x14c11983cd0372 0x2dc2a14079803a 0x1e41d3892d0172 0x1a8c1828053003a) (w 0x1cb40e3401d879a 0x124c38986b480f3 0x20d41aa836b0a5a 0x23c19783a7060b))) (q (q (w 0x23c19783048627 0x50c1b48312860b 0x19cc079839c87c3 0xdac1ca838d0fe2) (w 0x7ec0db86cc89b7 0x136c1e5846901e6 0x23c1978305073e 0x12ac1b58468836f)) (q (w 0x192c2fd81fb011e 0x19440a18369036e 0x7a40ad864707c2 0x4a4486415b879a) (w 0x12a605c84a887c3 0xd4a03cc0791085 0x1aec35b873f08e2 0x71c396833c88e3)))) (q (q (q (w 0xd5442f833c8957 0x134426c86b70e7a 0x4ac19f44db865e 0x1adc39e8783067a) (w 0x4ae19784d109b2 0x1e522a1c7370679 0xa0c3f6457b8e7a 0x1cf449e42838272)) (q (w 0x5440a984d900a2 0x239411b83e10392 0x14c1c484df097a 0x2ba028c13b0372) (w 0xe9c38185c5021e 0x6fc3d784df073e 0x12a44858051016e 0x2be09d832f0372))) (q (q (w 0x134428b890b0955 0x7ac057828108e2 0x2be0dc832f0dd2 0x7ec332447788ee) (w 0x25240e3851b0cae 0x2dc028812b0502 0x12a402983a70f5e 0x4ae09d832f0372)) (q (w 0xcf419f80e105b5 0x1c0c03a8489038e 0x137c27283ab0e62 0x405b81bf0f5e) (w 0x19ca000c1b9065e 0xb441e5811d0762 0xcf408881fb06d6 0x11c42688517038e)))))))) (q (q (q (q (q (q (q (w 0x194400080510502 0x12a409d84770256 0x6e405785b90c36 0x14c0ad8457065e) (w 0x7ac0f185b68003 0x252432140518002 0x2be0f3863080eb 0x600080510b72)) (q (w 0xc4a028c1010a3d 0x4043ae40e1816a 0x6cc19487c88203 0x18dc028859f07ca) (w 0x1ebc247849d088e 0x4ae05a813b04a6 0x1ab4223879b0a51 0x16f409d80b50f5e))) (q (q (w 0x24c429942d1865e 0x23c16dc0b50372 0x246a247c05308ef 0x95c39444ab871a) (w 0x147e23e86368a37 0x158a070c0e10001 0x214c1e983d50446 0x4aa2b1c40b0447)) (q (w 0xcbc16880b50aa2 0x38400081e3074e 0xb460f186188257 0x3860ad80e10256) (w 0x246a095c48f0001 0x18841ca838d073a 0xa540fd807908d2 0x2d40dc81170bf6)))) (q (q (q (w 0x56c047812b0c4e 0x4ae07080530002 0x1b641ce88f50795 0x154608b848f9092) (w 0x15422fdc1e30c79 0x1ee428f466583c6 0x17ec33281e3065e 0xb4409580e10002)) (q (w 0x76a070c15b0256 0x4ae05a81b91262 0x38432384770c35 0x175a168c15b0002) (w 0x232a1bec32f06fa 0x1ebc35686570886 0xb4449d83a703e2 0x56c30d813b065e))) (q (q (w 0xb4600080e1016a 0x21e2095c08f0255 0x1684251804910b6 0x147e0798115018e) (w 0x16861d883670d71 0x147c1ce88490ce6 0x175c1ad80890c96 0x4ac31881f10cae)) (q (w 0x4ec05a82d10ca2 0x4070861b0c8e 0x21dc391400182b6 0x127426884df0192) (w 0x18a40dc856b0a1e 0x23c1fc83fb03d2 0xf940ea847a81c3 0x14942a6858d06aa))))) (q (q (q (q (w 0x7560f1863e82b7 0xcbc1d3815b11b2 0xb461fc83f707f6 0xcf41b581170795) (w 0x15ac0ad8517073e 0xcbc0dc88d9012a 0x7541fc83f707f6 0x194c16886950bca)) (q (w 0x1fd41be40018002 0x524391415b816a 0x23c05a812b052a 0xfbc2b185ca8257) (w 0x78c0f481eb0dd2 0x1bac11141498002 0x115c1f7812b0c86 0x4ae0f481e300a6))) (q (q (w 0xf741ed88d90f8d 0x24c446f81db08de 0x2d404781b9060a 0x78c0f4812b0c32) (w 0x40a48053065e 0x9cc0bd81328257 0x102c42983d307aa 0xfbc1f886570c96)) (q (w 0x16e437481ed03ce 0x195a0a4c12b0002 0x50c1f781ef03e2 0x1e40db864a83ab) (w 0x6e418982950ca2 0x186c0f28631011e 0x2f4029800103aa 0x60958149016a)))) (q (q (q (w 0x38203cc1f10c61 0xcbc0f1863f016a 0x432981eb0b8e 0x2e409c87ae8003) (w 0xf4c48883d881c3 0x4ac00c81828257 0x98c39e80b9016e 0x71c39784d909b6)) (q (w 0x70419786990372 0x4e629f83bc8033 0x1f520a4c5950fa9 0x23fa0c1c73f0dbe) (w 0x4429741b7864a 0x1ad20eac0150016 0x5d625a872302ea 0x10f20f8c3b311ed))) (q (q (w 0x9bc3c341b18362 0x9ce20f84368447 0x1d7c12187190fb9 0x5e421e42958466) (w 0x240c0bd83d485a3 0x46a0bdc40b10a6 0x23942ad81bf045a 0x1484093812909ce)) (q (w 0x6e4197833d0a86 0xb441ea43058276 0x212425542d19206 0xd5614080d48627) (w 0xd5c1a980b3127d 0x71c0dd819d065e 0x127c24e87310d6e 0x67607b8375019a)))))) (q (q (q (q (q (w 0x103c169848d01bd 0x135447e40df8a6e 0x137a0ddc32f04b2 0x1e2405b83578712) (w 0x8cc496813b01c2 0x6ec1d3832f0372 0x3642c6435b8002 0x8cc49680b91186)) (q (w 0x41d3835b0c5a 0x8ec0f741bb8376 0x1794182435b8002 0x7ec104846906d6) (w 0x13ac3a243058002 0x44400c43758962 0x14c1ba40198d32 0x1e4c05c80b70346))) (q (q (w 0x7bc18280190346 0x6ec000823b065e 0x246a00cc17b00a6 0x37c088839d0b42) (w 0x64310862703de 0x5ec11d832f0376 0x138446140198002 0x4da0ddc8e501bf)) (q (w 0x12a447285e509ba 0x70c10381fd07de 0xf840e241378372 0x15ac20b873108aa) (w 0x13a427586bb0dbe 0x4dc3c982410172 0x17a40d181b90466 0x25c04a8001065e)))) (q (q (q (w 0x174c04780530106 0x660bd8019012a 0x221c2c683bb0915 0xfbc20b88c30e4a) (w 0xb1420441378346 0x81e086842d03fb 0x190c1978233026d 0x1f6209bc3a70002)) (q (w 0x167a182c0010346 0x24b408280ab00ae 0xc142db85bd07de 0x190c31b813700f6) (w 0x123a02bc3a70002 0x15c31e835b0222 0x6430c817b0c6e 0x15e39482988033))) (q (q (w 0x250c2f483f31291 0x81a082c001065e 0x14742498565120a 0xde209bc1a30a42) (w 0x1a64333869507e6 0x1b72082c001020a 0x127c3818635033a 0x82402780f7019a)) (q (w 0x1a7433685e90b96 0x1160598044833b 0xfdc1fc83ff0611 0x2cc02983788167) (w 0x40ce83f30346 0x11c426888d2833b 0x17a41f882810372 0x1e5c09b4207865e))))) (q (q (q (q (w 0x145c36f82e3082e 0x41f9805308ae 0xba41cf88ea826f 0xfcc09b86dd06d6) (w 0xcbc082819d040e 0xfcc4a541058002 0x11c42548056826f 0xba41d683ab0372)) (q (w 0x68c05981370502 0x115c197891707e6 0x14c04180950002 0xfb41bc4057820a) (w 0x15c316861d0c52 0x15e02b89150002 0x2102082c3550001 0x4de17e82e30832))) (q (q (w 0xcbc32183f300e9 0xf3c1ca86d880eb 0x11b20cec11107a2 0x18fc197804f008a) (w 0x162c32183f30c66 0x1c9c08640458522 0x4360ce82fb1202 0x4342db89130089)) (q (w 0x16f42c582e90756 0x68c09b80750c7a 0x15c321861907e6 0x419780190522) (w 0x49c0e2401982f6 0x8cc38681c6808b 0x2e414140578372 0x43612d822480eb)))) (q (q (q (w 0x19206bc25701ad 0xfd42014065801a 0x77e05c81de840f 0xba2112c3ed0c21) (w 0x964170425787da 0xde18480368507 0x202214cc10d0ea5 0xae403242e1842e)) (q (w 0xa0e436828280cb 0xba63f480f70ba5 0xf5427784011231 0x3cc1cf88ce85fb) (w 0xc260798836860b 0x1a5409d893103b9 0x405a892d0466 0x166419382aa86b7))) (q (q (w 0x3fc07b803f04f6 0x122436680c911a2 0x4ec0ee84e5094a 0x8cc029832f06b6) (w 0x7721adc0b50002 0x1b3424e86bb0276 0x2d41ad85dd01ee 0x621adc0010466)) (q (w 0x111c3e2437591ba 0x105c46187b50b2a 0x10041b5850286f3 0x9021bec46708d2) (w 0x7360fd81cd05fa 0xfbc0d1841706fa 0x8cc19781e70b96 0x641ad83750002))))))) (q (q (q (q (q (q (w 0xd6e19c803085fb 0x1b3424e86bb1271 0x2d42e9841701ee 0x446e862d0466) (w 0xdf60f385b486eb 0xbf600c82fd06ea 0x11f21adc29106b5 0x7f42194375865e)) (q (w 0xd0c28e8565085a 0x904123820d01ce 0x39c44884ea81cf 0x7f61aa869881cf) (w 0x157c07380370685 0x153439f851b0e06 0x15841f483ab016e 0xa040ef88bb082e))) (q (q (w 0x2cc08280378276 0x7f40d183f3026e 0x14c197845706b6 0xda059c0010466) (w 0x172c1f981a3026e 0x8cc029832f0b8e 0x39e28d833e806f 0xedc1ad81e7006d)) (q (w 0xdd400084570166 0xa041748000806f 0xbf401b837d006e 0xfe428840378032) (w 0x237c13484e707f6 0x8cc19781b9047a 0x2ce05a892d00a6 0x1fa424e83dd1141)))) (q (q (q (w 0xf3424780f30d9a 0x2cc31e863f0c6e 0x8cc22b80b5125a 0xf743c141058002) (w 0x36426f85250f12 0x50c19785c7003a 0x24b405c80530466 0x1e2206cc00103da)) (q (w 0x13143cf83dd06ae 0x74029836d016e 0x40dc84a90b8e 0x248c2cb4137865e) (w 0x15c3d281a701e6 0x4842e585af0412 0x16fc2e28137073e 0x40dc823303da))) (q (q (w 0x36601b810501b2 0x41406c81ed0b6d 0x36601b81e5006e 0x12e07f804b0199) (w 0xcfa082c32b0361 0x2d4197846d052e 0x2cc31f83cd086a 0x4148832f08ae)) (q (w 0x1b441b586dc8167 0x7ec0e384d90e7a 0x16dc2e581b910a6 0x7b42e3801d07da) (w 0x401b80d90166 0x239200ec03703ca 0x125c28b40378e02 0x22341f340b38a42))))) (q (q (q (q (w 0x4861f7815081b3 0x127209bc0f7018d 0x4a40e441b18efe 0x3f408185ae83fb) (w 0x231422387ec847b 0x38c1234269816a 0xa0409d823481c7 0xa5e1af85b4846b)) (q (w 0x13a40aa80c3048d 0x1aec0d183ef0982 0x23740ee85e909c6 0x22405a82330276) (w 0x1da40e940c38002 0x105c07181cd09da 0x23742e581a307de 0x16bc119807b0276))) (q (q (w 0x400e82970186 0x600c81e70032 0x14a427385670929 0x1d2436740198a5a) (w 0x1adc25080348187 0xd627484ed0d76 0x8cc20e818f0ab5 0x7b4489801c831f)) (q (w 0x600081e50002 0x761d3886d05b1 0x1b620e6c6b3018d 0x246a16cc3cb059a) (w 0xf02174c38f072e 0x3e42e9411f823e 0xd5e07b85de85fb 0xd6e1c6839508d5)))) (q (q (q (w 0x18c07882ed00dd 0xd7e1c986d080df 0x132a1b6c3930bbd 0x132a0ffc1ff041a) (w 0x1e9a1bac2030426 0x5412f437d8a82 0x9dc13a82bd0022 0x96412d8352857b)) (q (w 0x70e0e1824084b3 0x46a12dc0b50d91 0x1384358411b824e 0xe9c119834111ce) (w 0x14c0dc811a8777 0x11fc24d809a8237 0xcdc483409b80a6 0x8e409a8788866f))) (q (q (w 0x68c0d3859c826b 0xf6e05c8740879b 0xdd404080910005 0x2be0f580ae86eb) (w 0x235a1eec38f068d 0x31a1f2c0c709a6 0x2d407c80870e66 0xed407843e78372)) (q (w 0x1be030806f01d6 0x362075c25307bd 0x3663f681db088a 0x3c605a82690892) (w 0xa0407842698276 0xc541e340f18276 0x1de03b80a6876b 0x237a1efc31d078d)))))) (q (q (q (q (q (w 0xaf4416421f843e 0xfde1c98468857b 0x19f21fcc0f31025 0x192a1fdc3f107de) (w 0xf3a1ffc65707da 0x3c2201c3190766 0x6bc013440987e2 0x7fc44d402782ba)) (q (w 0x8c40c98246835f 0x1b320d7c1af0327 0x110412b41ff81f2 0x3e42f44225844a) (w 0x60e09d81828463 0x95e12c833710c9 0x47e36f86b7023d 0x922013c061004d))) (q (q (w 0xbfa030c20d0336 0x8361e083bf06e2 0x26a12cc4170f2d 0x2dc41d42ff8042) (w 0xf0605a88da86e3 0xd3e222834f07c5 0x22ba1f1c1170c35 0x8bc264800306e2)) (q (w 0x1214267422d845a 0x22340ec41a98352 0x23020ecc449069e 0xe9c05a816711ce) (w 0xd3e04780c682cf 0x103e1c082170ef5 0x143427c83770135 0x22da20cc0530902)))) (q (q (q (w 0x1b7c2c384750852 0x71c02b84d10926 0x71202bc44d0372 0x6e427384930236) (w 0x10b6260876a883f 0x1a6c34485790cfd 0x10d616484068867 0xe140e386fb08bd)) (q (w 0x24ba233c217012a 0x2162236c4a50e7a 0x1ce204ac09505ce 0xcb2173c12904ce) (w 0x11be15a82b90c02 0xcb2238c38d101a 0xe3415a82b90da2 0x10c62b4843088f7))) (q (q (w 0x105c0d38233048e 0xc9432786910b52 0x11ec232840105f6 0x11bc376447b871a) (w 0x115c15a82b9065a 0x105c21882448573 0x169c3438233034e 0xae419284710c9a)) (q (w 0x7ec200847b0002 0xbec079846908ca 0xf2c08a8117078e 0x431d4245871a) (w 0x1782218c6390573 0x4235446f810e 0x6c06344719102 0x128433084870196))))) (q (q (q (q (w 0x6e27484ed0d76 0x36a022c2150089 0xdbc15740db86ce 0xcc00f810c86cf) (w 0x31c0668343067a 0x43601886888067 0x13a223dc3a70449 0xeac353447d9112)) (q (w 0x6e410f447f866a 0x1adc373874e843f 0x4dc24f849d0e62 0x23ec1e94137810e) (w 0x3cc467448187b2 0x23940a0816e8917 0x139c24987910cba 0x6e422d858709e6))) (q (q (w 0x185c1058233089a 0x48c1ea84010816 0x15cc303853b0bf2 0x4c004800f03ce) (w 0x159c2ca80c282df 0x23941f784e309ce 0x8cc0f685150276 0x79c2b9853b082e)) (q (w 0x184c0098009001e 0xeba0b7c5b302de 0x48c1ea43af8a16 0x123e0418844891b) (w 0x16ca24ac1230ecd 0x14aa24bc16f03d6 0x48c40b449b8722 0x104e1ea84130943)))) (q (q (q (w 0x24009847b0ad9 0x57c20944ab801e 0x22640e944138246 0x8dc22a44b18be6) (w 0x12d611c820688ab 0x131621284570825 0x132630180010ad9 0x3c00480130ece)) (q (w 0x12ac2ff84cb8246 0x104a255c4c50c2e 0x1f8c46844c58996 0x1454078856c8997) (w 0x14bc1f6849703d2 0x3c0048425098a 0x8442e840f18026 0x104a262c0f30492))) (q (q (w 0x8442584413884a 0x48c00781fb0416 0x2f405385768247 0x2400980f102de) (w 0x12ac305841310f6 0x2400984130992 0xe2c1e540f1801e 0x12ae0dc866e8827)) (w 0x12c603f808d0005 0x5220c1c3ef0305 0x52627184e70ace 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(12,1544791851490852902),(13,1012731970867714597359175516166),(14,129671387903038291399876629),(19,8892267504412428337297),(21,114362699792517),(23,14765695109),(24,139104395886792),(25,56497869158019043824780075127055523860),(26,11843201526082977316871),(27,169878707675177),(32,10330361342607443001351),(34,11363757328498919055401),(37,10330505479785952739345),(40,10330613552982870114321),(41,67),(43,37783101119885884734742548),(47,3579060210200840740884),(48,11806208965891655467037),(50,999912927468396679),(51,68010157747887788702957702),(54,756673463116800040),(55,554654568070324189892155941000),(56,68727060570165),(57,563003285574426697),(58,3210102804130436554759),(59,810731505945059460),(60,1139543209761308724),(62,14942159953224739758086),(66,900803498021822473),(74,37782068178777850683736093),(76,56494056017969720086977076164397555733),(77,25388475337673277540712452),(79,117111143178387),(81,117111143178393),(82,7859209291242790887558),(84,524944913231444879218123538564),(87,10268180532),(89,1535784652236111910),(97,115465624150921100235620390),(106,436896997308899369),(107,2804229396311381688324),(108,3837314618985430695958),(109,1013414930257502354),(111,170981642190910),(112,3468379744108309454855),(113,11806208975237974040597),(115,56494339979131811446129347815173931014),(117,28412966665566990771601428),(120,1335409),(128,10330613552982870097937),(130,1085497267669246097),(133,138551418126360),(134,1085484071851622484),(135,106113677393944),(137,1085473625820594321),(140,197366699671590),(141,51509734987502575367690101888523583492),(142,123709823770784),(143,124834577819939200553312288),(144,10920981424784978264100),(145,959356339216719933),(149,1139518469945229444),(153,810742502202318980),(154,170427859460137),(155,26296830094016060927975446),(156,1873550777609060432),(158,1787965337627713540),(162,130868618329269356206637097),(164,1400681613499285542),(165,981897982156111924),(173,7083986621302783344665),(176,1013429776952729733),(178,105565801316527),(179,53332152950809),(181,26296534932603932594405401),(182,1139531664823009442),(183,12886237208),(184,114859759342597481028755488),(186,117277168079803543099482116),(187,139101979844796),(189,139104395624616),(191,1135026966690889852),(193,227056735207465),(195,210014908588079),(199,51681408991279),(201,1441187618040913952),(202,14905446628856040955950),(206,9335065925574481616948),(212,277330607474187983474303238160),(213,277330607695589446404865884176),(215,122113314174702018139258909),(216,154484739457046),(218,15237479030928221741094),(219,1139543211977023664),(221,508958439100555305),(223,170430141087763),(225,96716463925152233394839573),(230,28412966809682178847457300),(234,981897982156275784),(236,33249297390059432817704982),(239,468422195505774599),(240,16980516925),(248,1013423728363831446),(250,1711436584387518493),(252,9298172442926567202940),(254,11363433067675876753413),(255,10330613578271906013204),(259,309519165997544756919495245870),(262,8276094662233603991441753449431069),(268,309518561091926601535249137708),(269,1139516821281816738),(270,1139514621721690274),(271,3210012724991264759828),(272,11806353092076257116189),(273,16980222153),(274,62128715915337),(278,421967749017640908080150569434923424432132),(279,1819512527936544812),(280,1080925489729904665),(282,13208377720714375536681),(286,83569393803297),(290,139103322226907),(297,1860038328989302806),(298,1720443783642538049),(299,15090976935049859096580),(300,210014304952407),(301,14094852756718811095065),(302,1085491218744901768),(303,887298196832829572),(304,896305396087570564),(308,468422194700296217),(309,1459212463857246212),(310,123709353992393),(313,1085497266528706735),(316,954875284611965060),(318,4612077878329515515969),(321,15054263590886797008958),(326,13423403142),(327,13826056326),(330,423374103127572512),(331,756688305986535445),(332,462804790350056340991316879557594156417028),(334,96718677692073663508422681),(337,99135754568056224505602065),(343,15053020595190753755202),(345,923326993851793540),(347,932334193106534532),(348,139100301205556),(349,986377388634980484),(350,1139534415414337742),(353,115465624150921100235685950),(357,11363433064927097757716),(358,14295900365),(360,1085497266528485544),(364,68010194880096954955857972),(365,262469585601320995709004226580),(366,14094897806459651350560),(367,144295842228706910723218198822562061033492),(368,1878069769794920477),(369,1860048774350102601),(371,210474592351280099663320088581),(372,9335047913926496157736),(373,110514073043078),(382,756658066396815385),(383,25388807397082652290990086),(386,1085491218744074273),(388,123709822853153),(392,4169356013961335742481),(393,626465670110144474605088407592),(411,188022797295635),(416,170428664815638),(422,1013427027905642644),(423,10330559516384881221654),(426,436896997510225961),(427,954809304853258265),(429,9335065932723455115348),(431,139104395993301),(432,138549807513624),(435,1010196854899879905402200621122),(436,47833051103255),(438,1139534415614607388),(440,1787976885251268612),(442,262463237855265752723526688774),(444,508963938806251558),(446,10367579129515149434912),(452,69287733488148979809861342941117825030),(460,138553499295956),(461,138553499295951),(462,123708951306400),(471,262472306053458114634320543810),(474,1013431976714690761),(476,563003284097769510),(477,436896996973256726),(480,10330568523584135995417),(484,68725181423645),(486,756683909819277361),(493,1396163716596441095),(494,139102919499972),(495,1013431976714674377),(496,6287809440369762416709180925820934),(497,1013402285940146216),(498,2213847997219260776468),(499,3579060196456140087321),(501,3579082729299831365652),(507,139103322153148),(508,123709822738465),(509,131954817966121),(510,4612181471567513575497),(511,1080973874617458752),(513,132506252337312),(515,1639371844329504812),(516,47833655091225),(519,37783433305411991298637853),(521,1013431976647631008),(524,20771337599837721755763337266649415684),(527,71946615422696261560994911438455848964),(528,16108085422),(529,16040706222),(531,4612194978517433884692),(534,15680795369343004516390),(535,12618969113984703447062),(536,139102449467444),(537,76171218578922891496816712),(538,1639371844329447468),(549,14295834645),(552,1711436584052031547),(554,25636487227),(563,37783433354946639397535773),(565,981901280825409620),(566,1062184593451192374615928389652),(567,47282556968981),(568,1139530566720929996),(571,32039744336098754359009305),(573,62128917241929),(574,176479804309566),(575,188022595969097),(576,107764220493956),(577,4612100396326377136148),(578,1751958533056086060),(579,1842008532686258180),(580,3514711),(581,1085491220154228769),(582,1933475),(583,14647097636781151133702),(584,8855000166912361930802),(585,3547445),(586,14295834787),(587,1335320),(588,14352044320389790793794),(589,1013427027905683616),(592,1679523),(594,3514649),(595,3547417),(596,47834259144711),(597,4611978786491584479254),(598,3416349),(599,11806208975238779346969),(600,14942245541958624911366),(602,309519165997544756919495286842),(603,262463237744553761983627837444),(604,1135006070466060309),(607,29319919527907518755242016),(608,3481897),(610,11806650382432449601584),(611,14942340130748496445506),(613,1391660119116791833),(614,1842030525603495980),(617,2531609),(624,3137847),(627,3547447),(633,3547457),(634,8855121781692070961176),(635,2398355985747843219478),(637,33853944681730844303654916),(642,3481929),(643,131405599809732),(644,126035128804232467466305562),(646,14610298737421724516418),(649,210014909112385),(650,756685010740740136),(652,1080943079768596521),(653,262470492295739760873408970758),(657,37178048044889095121666070),(659,3449175),(663,900800198816596040),(664,954843394345042004),(665,170427658084374),(666,1134975281522974741),(668,1400667318371532822),(669,864771401797632064),(674,3514721),(675,1134987379439861884),(677,32039854985043497655459884),(679,3449191),(680,9335065921727063556148),(681,4612172460519766794272),(685,170428664791087),(686,1080944183911415920),(691,3481959),(694,80273342496854),(695,684627416702812184),(696,1008886589873487968),(697,810728206269186100),(698,138542827675701),(699,139103322153108),(701,15827743311141397766173),(703,15385147560759206117436),(704,1724930340168384534),(708,1396163717603172377),(717,12544348973408069525524),(720,139103322202272),(721,15089819494550180372486),(722,13209264933140643168294),(728,6490967831602395471958193115504700),(733,981897982155882520),(740,10367565622564222451734),(743,237502900961340),(749,98964435640381),(755,563001636306821145),(758,1720443784716361815),(760,132506990280878),(762,139103322153161),(766,1531314039434158162),(770,123314344747336099095494722),(772,10330307299411780313096),(774,1720443784515035223),(775,99136086640987943144554504),(778,169878909001766),(783,27808430103891370167140360),(789,4501514512425909108806),(800,3837215527698396610568),(804,436899197338763296),(810,262463237744553761984097738756),(814,170430141284371),(815,1860038328989499417),(816,170428463259667),(820,1612345847780524073),(821,14020088513049064284205),(825,981897982156210240),(834,1387212592636117012),(839,1540284404713701401),(843,170428463538214),(847,33853944816841031409844268),(851,1540282755446358089),(852,1540284404713799759),(853,210015110283326),(854,1540282755446382614),(855,114860497212369227316109380),(856,14094852755069543628822),(858,1387155418501259289),(859,3383639),(861,3383607),(862,2287567419519688425480),(863,2287634973514098982932),(864,188570606673942),(865,3416445),(866,3121505),(867,37783433354953239219109968),(869,51509734935509093607014656500949893124),(872,16980517084),(873,1085491220154384585),(874,170432557203478),(875,210015110439006),(876,1013432525396541492),(879,3383679),(880,3137917),(881,4612194984565888745552),(882,11363464594523139842073),(884,4295295000),(887,1067469668241768532),(889,37783433305411992103944221),(890,29319919527919614859722784),(891,4501501003276764282912),(892,1544781406935744532),(893,3121461),(894,4612077878328240087065),(895,1616840100485341206),(897,3416405),(898,29319919527918515348176916),(899,117111478861960),(900,15385147574503235821645),(901,1445708813008764960),(903,3449173),(904,14094852763866106617878),(906,10268082216),(907,210014908956737),(908,3137857),(909,1085491218744918152),(910,2629943),(911,292761466791313440),(912,10267983900),(913,1387155418031357977),(917,262470492037476332793191841836),(920,3416373),(922,45943793214225388692480024),(924,25692699239112873404039188),(926,3514709),(927,3383655),(929,12987070831176964505632),(931,1013424278723928224),(932,1612356293946572838),(933,37783433305389451108917273),(934,1391681012522254396),(935,1540278906820042774),(936,14295834772),(938,4612100385331260833830),(939,14027432132),(940,116553870114840),(941,170428664791078),(943,292766964483670048),(944,3121473),(945,4612100385331395133472),(946,11843278096073809510408),(947,14295834788),(950,3210116310531943342105),(951,1724930340168548422),(952,549490835746865190),(953,15385147574503101579341),(954,210564866080828),(955,1711498158918287452),(956,138554572898500),(957,37783433305411993916112928),(958,37783433305410893599178784),(960,169328817643556),(962,12581147876616525348872),(964,170428463489062),(965,15975308257630592942118),(966,810701263603138593),(967,32039854985043498058162180),(968,170428664815654),(972,208915598639164),(974,37783433354950489835978772),(976,563000535318757408),(977,19647332235247982129479712),(978,19647332235247982129446932),(980,1544788004811014176),(981,208915598762076),(982,37783433354935644885319712),(984,3579060210199834181654),(985,3121433),(987,684615869078872088),(988,98961750958101),(989,8187715631),(990,6051095073206538248212),(991,114860497212360430753120276),(993,277331515939624790701357154348),(997,1711436584052219964),(998,169878908977190),(999,1080925488924532757),(1000,105559626096665),(1001,2695449),(1003,1481701871268823048),(1005,756683907134595081),(1008,12544222866021097775172),(1010,257506036793998641153001570312),(1011,11806353092076256960529),(1013,14966907014),(1014,3210102802481169088534),(1016,27808430166941764950343700),(1017,1261030437799796743),(1019,468422195505913918),(1020,117111948648646),(1021,1540284404713824326),(1022,106113677312016),(1023,47283362570293),(1024,170427859386390),(1025,14294949909),(1026,14295531653),(1027,4611978786491584528416),(1029,106113677393948),(1030,14765695177),(1031,92365487071272),(1032,210015110283329),(1034,2398355979149968146454),(1036,16980517028),(1037,1008859097451470873),(1038,309519165886850777280309231657),(1039,37783433282890147018801172),(1040,4612235505416387600413),(1041,1337586683192967176),(1042,89464347903039054343880729),(1043,227806659927573427674333478929),(1044,15237479030928221741097),(1045,12544348967910376710169),(1046,139103322153156),(1047,210014909112414),(1048,15385147554161934704665),(1049,4612194982364583542822),(1050,3468402264857574031380),(1052,4095582550115855319084),(1054,34156213174255431224524838),(1055,14905446628855839596585),(1059,14020088513048594579485),(1060,1139534414541824160),(1061,1085491220154278048),(1062,51509734935509093607023667548965191684),(1063,10330568516986596392967),(1064,1085498367181136048),(1065,16980517052),(1066,131954818023495),(1067,176478999003198),(1070,8855301925678172479529),(1072,210015110414398),(1073,1135017062092513341),(1075,1724914395572043808),(1076,1711436584052072507),(1077,10330559509787811454981),(1078,25636462686),(1079,99135754491495030974652441),(1080,1441220604597854240),(1081,108312969494662),(1082,10920940888539839766533),(1086,114856845130878787506880604),(1088,119860593524822),(1089,257511175503540295367743766536),(1090,1008926177124515936),(1093,1333122667058069512),(1094,2941239),(1095,14610298741271156064322),(1097,262470492037476332790507159556),(1098,15827450544176243048456),(1099,12987070831177568362525),(1100,959366236432547868),(1102,15238406781248693649430),(1103,2398355979150169473046),(1105,14094852772111974023247),(1106,1544796801575141414),(1107,29319919527918515347783700),(1108,15384998935374231478297),(1109,210015110414430),(1110,954809304047886357),(1112,116551789518869),(1113,562997787881807901),(1114,7674638256168252850309),(1115,14020088513050138124341),(1116,12987016787982040137801),(1119,119687567288493311217205314),(1121,210014304976958),(1123,15200585535083281694728),(1124,1085497267669508272),(1126,89464680084053315413131272),(1127,1085491220154228896),(1129,11363577191111095369757),(1130,33249297354027886348582934),(1131,169328817643540),(1136,3210116313278843166745),(1137,210014909087809),(1138,170428463489065),(1140,1010196854899861889354893475906),(1141,123709958095001),(1142,210015110438974),(1143,93096585827832683467022386),(1145,436896998315532313),(1146,9335065932723052249140),(1148,1860038328989302809),(1152,1612349146718060585),(1156,7084112722092349718581),(1157,83568588398613),(1159,1085497266528706759),(1161,98966247743509),(1165,981897982156013608),(1166,756673461237555240),(1167,648554082684076057),(1168,1540278906820042759),(1172,119860593524764),(1174,436896998315532310),(1176,770030744179842629739735072788),(1177,2150175607069896720337864199553028),(1178,228702579736598),(1179,76166901811093623986864150),(1184,71945804071843358302318007261224648710),(1190,4612122918174616723516),(1191,1085491220020043936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2589281,get4 s2589281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2589281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc21284570ef1 0x151a264c0f104be 0x70412f84c90256 0xaa2267c0f10286) (w 0x97c1a580a700b2 0x14540e081d504c2 0xaec15982b7099e 0x10943bc405981e2)) (q (w 0xaec02c847104be 0x16607882b70566 0x129c2a483a7077d 0x15bc44280f903fe) (w 0x20b403d889906d6 0x11c41a583470146 0x220412f84c90a8e 0x3c415982b70576))) (q (q (w 0x16602c857304c3 0x9842b988b31251 0xadc44080010a8e 0x98607882bb0566) (w 0x151c23d882d1109 0xadc440825f0992 0x16407882bb0566 0x19202cc2610a62)) (q (w 0x1de2032c3b30222 0x98615380f18eae 0xace19784cb0d69 0x252052c0a50ea1) (w 0x5f42f84095842e 0x20020aec15d02f2 0x10341e941798276 0x4860d181208577)))) (q (q (q (w 0x362238c20b0f45 0x4aa06cc13b0502 0x13c445412b805a 0x132e1c8894e8993) (w 0x9aa03ec07d035d 0x3ec12441af8582 0x21c3d2426b8422 0x11d2267c1b901ee)) (q (w 0x1b7c20c881105ca 0x13a401080810072 0x11c43d284f7070e 0x6e43af87a10486) (w 0x84411984cf089a 0xe635d88e48043 0x1bda06ec0dd08b9 0x9d41a644718a46))) (q (q (w 0xe4c16c819c84eb 0xc8436c42d98222 0x1e821a6c3cb07a2 0x2bc07d84d58bb6) (w 0x23d42cf86450baa 0xd341b583190656 0x1dd440840fb8222 0x19141cf80af0bb6)) (q (w 0xdac07d819d079e 0x52a057c111069a 0x10c207dc3230636 0x16520cec64505b2) (w 0x23b41bc881d0f16 0x2bc32183ef0346 0x186409d863f0c66 0x18c4119863b03da))))) (q (q (q (q (w 0x1de2057c19d03d6 0x19120cec26d04e2 0xe9c31d42b98572 0x8cc32183ef06f2) (w 0x5ec09d80af0c7a 0x7bc31886190c8a 0x22940a4842e85b3 0x190a1a6c13b07de)) (q (w 0x18f41d3834d02f6 0x191430c86370aa2 0x7ac2db863b016a 0x4ec1bc42d985b2) (w 0x19121bcc3ef0466 0x18dc15c86390bea 0x16dc0b386308573 0x18ec26dc1ed03d2))) (q (q (w 0xae615c863d05b2 0x19140bd847b0c85 0xb6631d84db0572 0x169226dc005014d) (w 0x52a26ec4e70a9e 0xc42276c3190642 0x167c31884f9834e 0xf1c1e580fb049e)) (q (w 0x190c112839f048a 0x10c41c9835f07ee 0x16dc32282b90c76 0xae616c863d015e) (w 0xaea16cc4090c6d 0x233c36c82bb84de 0x6942164431822e 0x1b8c2cf851d0802)))) (q (q (q (w 0xdac17d83270676 0x9841e583cf04c6 0xd3413d8117073e 0xfbc31c8269065e) (w 0x115c2188643033a 0x18dc09d80b50572 0x2bc2db86190812 0x108a218c1e90c76)) (q (w 0x10ba281c437035a 0x16542c784e70a4e 0xca421d84150c1a 0x1274028859f0366) (w 0x4ec1a688f90c86 0xe9c0f486190572 0x10be0f585b7016a 0xd3605a83a70699))) (q (q (w 0x7a430c842f05b1 0x10f216cc1eb0b6e 0x13742c7442f8a06 0x18ea26ec4750b2a) (w 0x160435542d985b2 0x142e1d380b50a07 0xb6616c84310c79 0x6b60d6821b10a5)) (q (w 0x9fe142827f0a35 0x190c2cf84f90c6d 0x52c27680fb062a 0x18c405785b7059e) (w 0x244c40f40fb85b2 0x3ec1c586390bb6 0x18c422680af06d6 0x18f431d82b905b2)))))) (q (q (q (q (q (w 0x1b7c12a82b881f7 0x1e341e1863b0a7a 0x18c407d836b05f6 0x1b7c16140fb85b2) (w 0x1e3a0a5c4170e7e 0x1b5447142858046 0x10c613287e08587 0x3ee1e780fb0795)) (q (w 0xa7a26dc00d09b5 0x1f9a0d7c2a1035e 0x113420742a18466 0x137421f883c881f) (w 0x91a276c233082e 0xd8431742478466 0x47e1d3811e89f3 0x1bca287c46f0b85))) (q (q (w 0x10cc352451181fa 0x1fe414580a48867 0xcf416380d6814b 0x201412f428b867e) (w 0x1642ae42c787b2 0x4c616381310a2b 0xb1e31288cd0d21 0x14762e080010b85)) (q (w 0x147e31180010c49 0x25228cc51910b9 0x12443524523865e 0x28415b44918d0e) (w 0xe4448d409d813a 0x68413540a18716 0x614162872a84d7 0x21a4124824308c2)))) (q (q (q (w 0x21c304417182e2 0x9040b9845a830b 0x62c4554249841e 0x1d843cc418b8d56) (w 0xade11982110482 0xcbc05a853903b9 0xd6e1c9835a8a53 0x13221efc39107bd)) (q (w 0x2d407544c987e2 0x3661f880d881d7 0x5c2173c09705cd 0x23c32241718f56) (w 0x1eac142452b8b9a 0xa16384833b067a 0x1b92296c00b0a29 0x219c4714537842e))) (q (q (w 0x14ca29cc0f70466 0x2d424e85338d76 0x6e429945418372 0x6fa2a1c0b50a67) (w 0x1c8c14581471262 0x10c2a184d10a2e 0x23c2a0884f0192 0x2d4197865b0cf6)) (q (w 0x7ac4698658828f 0x104e1d884128a83 0x5fc19083790d49 0xc861e5811d073e) (w 0x34c06d800700b9 0x7c4032809d01da 0xb3c0bf82f10636 0x104c0fc8321078a))))) (q (q (q (q (w 0x13e40f686170222 0x1e0f58659017a 0x136202ec0f70bd5 0x1be43a74065912a) (w 0x76446a409d865e 0xb0a069c2250466 0x15542b384e70b22 0x69c12340db8466)) (q (w 0x15d427b40ff81fe 0x19140dc81e90cb2 0x1a4c27c80b503ca 0x13e4119805d0c5e) (w 0x69e31781e90cb2 0x766344852b1261 0x23ba0f8c1e70571 0xa0c1a942c389a2))) (q (q (w 0x8cc16186b70dbe 0xec41d9817f057e 0xe7c07080b7090e 0x7c40dc82e70ce2) (w 0x1a9a141c1a7065e 0x4ec1f882810032 0x1b0435642bf865e 0x7c61cf81f10506)) (q (w 0x9d4067800707a1 0x5fc0f886890722 0x1e08883b10766 0x197c24e805d0195) (w 0x1c2e680b5009e 0x1e0d3839f0466 0x173402ec409034d 0x5fc18c86a4819f)))) (q (q (q (w 0xf2c1f48391082e 0x4442b38413079e 0xfc414088e509c6 0x8cc00381a70276) (w 0x1a2406781e70c8a 0x2cc1d580e6800f 0xfc414082bf0fee 0x2dc25c832f0276)) (q (w 0x19140dc80750d42 0x8cc49b81a7065e 0x17340f386450372 0x1502003c00700ba) (w 0x6e40d385eb006e 0x196411981e70c8a 0xe441e8403783d6 0x1a2420981f902fe))) (q (q (w 0xde088839d006e 0x19fc0f580070cb1 0x1a4a01bc693006e 0x10b2003c67f000e) (w 0x4ec0d184ed0802 0x77402ec4e307de 0x17340d380b50276 0x1d63498233006e)) (q (w 0x17340d384090d25 0xe2c0bf40cf806e 0xc9413680a5101a 0x7bc30b80750d4a) (w 0xdc11d80cf0cfe 0x1d6a03ac1a70286 0xfbc26e844300ba 0x69c119813b082e))))))) (q (q (q (q (q (q (w 0xe7c24580ca80bb 0x122415586ad007e 0x14a4272827b094a 0x8cc09d80b503ba) (w 0x17435283250d26 0x1a2401b85cd034e 0xae2003c00700ea 0x19640ed81b903c6)) (q (w 0x1760d3813b000e 0x1a84212819d03b1 0x1a4c067867f0ce2 0x1c32c81e300ba) (w 0x1a2203ac0370b9a 0x29603d852b0ea2 0x1d4413880290901 0x24c433f86890866))) (q (q (w 0x1740f18075014a 0xedc33886a10d26 0xdc2e681a70286 0x33c33f80070cb2) (w 0x1c05a8692800f 0x2032003c0370b9a 0x7c14540378716 0x176160878e803f)) (q (w 0x65201cc2330071 0x25c00181c5031e 0x38401c84d10106 0x1d61d3832f0372) (w 0x13a403a814f0385 0x196201cc2330072 0x14ac01c807583d6 0x1c34d86710d42)))) (q (q (q (w 0xb6c08540398c8a 0x191431786710d42 0x196402f85ea814b 0x1a6c3178039014a) (w 0x79c2e64039800e 0x1c34d88f300bf 0x32e0f18658814b 0x54a01cc039014a)) (q (w 0x130439e81bf003e 0x134426b84d90d76 0x12a409d87390392 0x1a6a00fc32f0372) (w 0x29609d80070f62 0x1964472855b0459 0x12a41c481eb09be 0x2dc0938129065e))) (q (q (w 0x19c416d85cd014a 0x1b2a067c1b90d42 0x6e435088e5046e 0x39e3388129024e) (w 0x122421888bf0d4d 0x39c26f84e50e06 0x29405b8371019e 0x6e425486710d42)) (q (w 0x4a419780070d36 0x1aa430285fc814b 0x137c27287030912 0x29404185a301ce) (w 0x18bc33886a1024a 0x1a6c32281b90952 0x6d2052c32f000e 0x7c13382651266))))) (q (q (q (q (w 0x14d439c81c909a2 0x4ec01c86710d42 0x19140dc84a90c5e 0x29419780070d36) (w 0x20c06c801e819f 0x18bc05280cf016e 0x7e32281b90072 0x1c34d88f30195)) (q (w 0x7e00f805f003e 0x7a01cc47b0cfd 0x7a432c405f86c2 0x23c19782de814b) (w 0x1a6c33886a10206 0x7c052805f000e 0x17c0f282b880bf 0x1c34d401f803e))) (q (q (w 0x1a2400f8692814b 0xcc4199851a8197 0x62a067c343067a 0x40c3a140e7874e) (w 0x49e1d385e68217 0xaba01ac0b50069 0x1e8401a801b070e 0x3cc2ea85db0486)) (q (w 0xe7c1d683ab01f6 0x18fc05a82330bce 0xb6431882b90c66 0xada00dc0af0b6e) (w 0xe143d04035870a 0x6e00d863a815f 0x13a42788545023d 0x17542ed822081f7)))) (q (q (q (w 0x8cc12a859509e6 0x18ec16c86310572 0x19a200dc01b0c7a 0x36422384490dfe) (w 0xdec197833a823f 0x5fe1198220829f 0xe0410881710785 0xef4162845882e3)) (q (w 0x8c06b418b86fe 0x5c607e817081af 0x63e42485a11101 0x6d61c683951101) (w 0x1f0a0e1c0f301dd 0x1f0a0ccc72b0332 0x90445b82e50852 0x13ac2c386ab08ea))) (q (q (w 0x134439884930dbe 0x7c60f1801a83b3 0x14dc34385f5000d 0x76c26f873105b6) (w 0x21c336869d0276 0x17a42e580b50372 0x7a431681eb03e2 0x9820fcc6910cfa)) (q (w 0x9c43a887670256 0x1a3c356827b0d0e 0x76c2728489074e 0x6e431681c10276) (w 0x7a42e58691016a 0x8b61bd83ea8257 0xcf2095c12b0d31 0x7e4095426186f6)))))) (q (q (q (q (q (w 0x4ae0f881eb0cfa 0x1ef20fcc08f0459 0x23c3918125089a 0xca443e422d86f6) (w 0xcf42d484410366 0x129439e85870202 0x189411684d90926 0x23c0f4837b03f2)) (q (w 0xfc03785a8845b 0xd3c06681010156 0x178426c80f9094a 0x934125821b038e) (w 0x6e4303885303f6 0x8b406580010a3e 0x1be0f483b7011e 0xe9c05a813b04a5))) (q (q (w 0x7ec1f385de845b 0x1442d3424b8d02 0x8b4115849d0226 0x1461d380b50a06) (w 0x92c02888530195 0x7a403786230d02 0x1d9c016848080df 0x1bc089c2710ea2)) (q (w 0x7c409581e90382 0x12940ff867680df 0x1774043853709b2 0x134c0c241ff8372) (w 0x1bc0ff41858a6e 0xbbc0ea41ff83e2 0xe3c1cb8439087a 0x19d436881ad0816)))) (q (q (q (w 0x51e31085ff028e 0x4f444741d58cee 0x19fc0f481d4827b 0x7c403781ff03ab) (w 0x1bec335406f8256 0x124c0fe41ff808a 0x166c41a852106e2 0xcbc070837b091e)) (q (w 0xb1420341fd8372 0x8b61bd87050f3a 0x101c38482c50271 0x1c3c14c413986f6) (w 0x41c2c183010616 0x4e42a984590d8e 0x15641168083012e 0x7fc07081fd0966))) (q (q (w 0x254029844d074e 0x3861bd81b9065e 0xcbc06580950b5d 0x6e419c85c30a3a) (w 0x7ac03781f1012b 0x7f608985c08273 0x7a40f881c10272 0x1be0f5806f0b7e)) (q (w 0xb44206839d0b75 0xc941e883630382 0x17142df81e9119e 0x1fac01e825c8273) (w 0xc943fc83250e8e 0x23c41a41ff919e 0x92e1ce846a845b 0xd8c1b5839f045a))))) (q (q (q (q (w 0x2d4467832507a2 0x19429b41ff83fe 0x169c2ef808701ea 0x10f401f81b3045a) (w 0xb4c16b800704ba 0x2d40ff88490722 0xdac467839f0372 0x10ba032c32507a2)) (q (w 0xc941e882b105ae 0x6cc1ce88808367 0xc941e8836300ca 0x11dc3414065919e) (w 0x189c34a81c10226 0x7a403280530d16 0x7c4095806f0272 0x14dc2ee406583d6))) (q (q (w 0x4ec0ed84df0e62 0x2d40a3867f0367 0x1940f486210372 0x4ac0f5806f0272) (w 0x196032867703e2 0x19dc0dc80b50365 0x1be0ea81e90c42 0x188a09cc1c102f5)) (q (w 0x51e313862503f2 0x1cc40bdc5370bc1 0x1ff20d9c1b9093e 0x40604781b30202) (w 0x17840d9c40108cd 0x1134080868b1192 0x202a080c6810372 0x23c19787f1070a)))) (q (q (q (w 0x1a0a0eac0b501e6 0x1420eac1d5022e 0x14608081d503f2 0x32c02883e3028d) (w 0x8ec128824f0226 0x19403781390382 0x161c24988d680a3 0x1460f4805080df)) (q (w 0x3862e380e10b89 0x38446481b30b5d 0x11340dc85b50476 0x1442df81e904a2) (w 0x7040fe81eb00ca 0x7ac02885bf03d2 0x38442985cc81c3 0x7ac0288065049e))) (q (q (w 0x7c40f580510b86 0x13ea032c12b00a3 0x1ee445640e18592 0xf242f041018036) (w 0xf3c1b183d08227 0x51e1bf82188257 0x13320d9c7a906b1 0x42f041d5841e)) (q (w 0x10042d841f98bbe 0x161c3cc88b706d6 0xc94398849309d6 0x1aaa0fec20b089a) (w 0x86614e81ff8e32 0x8b6000859b003d 0x15a126c20b11ad 0x2642cd42518466)))))))) (q (q (q (q (q (q (q (w 0x16341058703125a 0xcbc0298255129a 0x6e40a2409986f6 0x94e10886fc828b) (w 0x95630d891d0c5d 0x99632782110bc1 0x9b600a80110a59 0x9d632680010c9d)) (q (w 0x19843f9886b096d 0x139c25388710326 0x64e119805309e6 0x11d2141c1270d01) (w 0x16142c98459096a 0x1cf422a844d00a6 0xa62145c5170dbe 0x133a03fc07f011a))) (q (q (w 0x1784119808d8412 0xc7413642998c9e 0x188c1598624853b 0xac6032864a8557) (w 0x76427585870491 0xe0c1b987310926 0x113410580530d6a 0x1bc22d41d98466)) (q (w 0xace043821700df 0xade03881e90c95 0xadc15cc1e50035 0x1c400d42b78cfa) (w 0xe140ce864c857f 0x85c2c686c308ba 0x6c15f85d70dae 0x794003844d03d2)))) (q (q (q (w 0xade00382b7073e 0x843cc80e5038d 0x1b0c15c82110372 0x20442ca858d0926) (w 0xadc34e86570bd2 0x396003839f03d2 0x165427385890ced 0x6c325823308f2)) (q (w 0x7b40f281e90b7e 0xade1cf867d082e 0x16a408a83b3031d 0x11e42ca84f301fe) (w 0x1a442e18233082e 0x162207fc39f0c9e 0x170406fc23301be 0x42fa86870c9a))) (q (q (w 0x7940f6801b01fe 0xe7c07282b703d2 0x9bc1d8801081cb 0x156072805504ba) (w 0x58c12f83b10029 0x2144464842305aa 0x1c6c153802b02b2 0x39419280550fd6)) (q (w 0x1c6c0ac88508057 0x39401582f305ee 0x1561af80a48057 0xd0427385951022) (w 0x19dc0f280b50036 0x7b42df839f076e 0x1094032802b0c96 0x179c00340ff81ca))))) (q (q (q (q (w 0x3fc33a86770002 0x19401585bf0c96 0xe7c072842503da 0x6c04685dc8057) (w 0x7a4325823303ca 0x3940f685be81cb 0x39422b819c81cb 0x16ea0acc42501ff)) (q (w 0x9140f683df076a 0xedc0ac80a50726 0x14720acc0e50056 0x1c415c416383da) (w 0x1ba40ac8163000e 0x7b42dc41598286 0x1c1058762831f 0x842d7416382c6))) (q (q (w 0xdac0b18393000e 0x3cc1e3801b0466 0x172c467832503ca 0x5640c781ed0b8e) (w 0x56607281e90056 0x58e105808f04a1 0x1a7446b81d90e99 0x82c226808f02c6)) (q (w 0x4943de416382b2 0x7f41e381cb06d6 0x11341058163064a 0x23c072802b000e) (w 0x2340fc416382b2 0x2360ac81630466 0xe1410b874d0a6d 0x1c22681b90bae)))) (q (q (q (w 0x56404681e904ea 0x82410f408d8572 0x193411981010bbe 0x4060f2801b03d2) (w 0x1a020b1c2330955 0x2360ac808d0202 0x3dc48f40ff81fe 0x8cc3d241018f42)) (q (w 0x3cc26a418f8372 0x1004487871a83b3 0x161c062845f007e 0x14dc26c8493094a) (w 0x19cc0dc8217010e 0x76432785d706d2 0x3cc1b5838b0036 0xc9436981e507be))) (q (q (w 0x50c22680ff119e 0x394046815903d2 0x1b4c13640c58056 0xe4c12283df076a) (w 0xedc04680c5014a 0x482015c0e50056 0x894312408d8276 0x63421040c5873e)) (q (w 0x18e03182f9116a 0x99c26c848502e9 0x1fb404e846d027e 0x17c0478205042a) (w 0x188c28f82ab065e 0x2d40dc86290c3a 0x6ca02fc6250502 0x203c14080b501f2)))))) (q (q (q (q (q (w 0x1440f586250b6a 0x174c3138381084a 0xbbc1748030813b 0x102c0d6843d0872) (w 0xa442f7862f0da2 0xc604e842500a2 0x1094028833900bd 0x78c00d823b0dd2)) (q (w 0x132c201891a80a3 0x188c11d83e30826 0x612018c03100a2 0x174c317859d0fb6) (w 0xf3c05083930636 0x17c0dc80c50796 0x8ec37481e30036 0x14608b80310c5a))) (q (q (w 0x2a42c688310b69 0x3b4115803b11da 0x174c018862d01de 0x140068623065e) (w 0x16d414b8826801b 0x174c00680ab0176 0x209a006c623065e 0x2ac374832f0112)) (q (w 0xd94312800d00ce 0x246c31785d30b3a 0xdac1678313064e 0xe7411d83cb079e) (w 0x188c0288621022e 0x174c17081f0801b 0x147c31786d70b1a 0x18b4311800d073e)))) (q (q (q (w 0x126c48d400d8062 0x18841ce800d0826 0x189a006c11700a2 0x1ba201dc00d05fa) (w 0x1bda01dc03b0476 0x79c00d4051901e 0x174c1c0805080bf 0xec22684170c4e)) (q (w 0xee018862d001a 0x18b423d880d0c41 0x19e22086f680a3 0xe9c05a80f908e1) (w 0x1441b585d30dd2 0xc4316823b082e 0x189428f800d0c4e 0xa12006c03b0c5e))) (q (q (w 0xc619786c30e06 0x186c2e98255015d 0x82c241405188ae 0x113c1b7877a813b) (w 0x34119861a8153 0x2ac0ff82208157 0x174c006861b101e 0x1b5c37081f48157)) (q (w 0x3412a80aa8177 0x161c3df40ab8c5e 0x74c00d40c58a42 0x29e0e080a681cb) (w 0x6a076c1cf0035 0x70411340ef83a2 0x486097801a81ff 0x4ca097c1c103dd))))) (q (q (q (q (w 0x28c00d41338382 0x4fe10e801a8147 0x1da0acc1c102c9 0x27c00d40778382) (w 0x6e098801a813f 0x102098c1c109b5 0xb941d740418162 0x59622684750d56)) (q (w 0xf5a0bac6b503e1 0x7ec0e5812508c6 0xa8c0f981aa830b 0x3a43c481550c1e) (w 0x12b435d84c10a0a 0x33424f849d0946 0x9c433b83f1009e 0x1a2c07c818504c6))) (q (q (w 0x1ad40c086810726 0x181c34681fb0436 0x1784165836b0276 0x7c411d80bd0a1e) (w 0x183a074c1e90c4a 0x18a0aac0f90fae 0xa342d483b302c2 0x187c00280f301ea)) (q (w 0xe4c1c6868104f2 0x1a440aa868b036a 0xa441f8804f10a6 0x98c1b581e90c4a) (w 0x2b41f0400582ee 0x139c25381db0082 0x198c34683430a42 0x1952031c13b0372)))) (q (q (q (w 0x5560dc81db026a 0x5d4391820300c5 0x1433b82710d02 0x143c2f0836b04c6) (w 0x7a431281f1017a 0x4941ec400581d2 0x18e0f881b90392 0x7c405e850f000a)) (q (w 0x3a623781f0800b 0x11a20b0c3430d01 0x1a1426f8731000a 0x6e407484df0e62) (w 0x10c0aa417583e2 0x5560a88153033e 0xf840e584d70982 0x198c34681fb046e))) (q (q (w 0x76c05880ad0f12 0x1a441f7813b02ea 0x7c40dc80e90da2 0x5de23481e90c4a) (w 0x132433b827102c1 0x135c26c84c10e7a 0x189413180e9000a 0x160bb836b03d2)) (q (w 0x14074c23707c1 0x1e240ed80ad0162 0x6e4331868d02ea 0x7a4312813b03e2) (w 0x2f42878062800b 0x552002c1f1000a 0x1304264806507de 0x2c41f0800509ae))))))) (q (q (q (q (q (q (w 0x1e240ed8237015a 0x6e4331868d02ea 0x7a4312813b03e2 0x10c11b884c800b) (w 0x5440a9819f032e 0x1a34264806507de 0x1e2426b84c10cc6 0x134435d81db015a)) (q (w 0x189409d81f10372 0x2b405880e903d2 0x134435d878903b6 0x7c40dc86630d1a) (w 0x5ec0f486250276 0x7c40dc80050d26 0x10e226874a800b 0x6a031c3150539))) (q (q (w 0x27c15382ad007a 0xf610081d48037 0x195a04fc4410a21 0x68432040ad80ca) (w 0x17c0f6813881d3 0x75c223866882a3 0x400f41558e7e 0x58610b8846803f)) (q (w 0x5d60dc820909ed 0xd2c016817d0265 0x1a02016c3d907a6 0x3bc3b341778ea2) (w 0x5de340817701df 0x5ee00281eb0b85 0x18940c0c13b0771 0x6360bd864e830b)))) (q (q (q (w 0x4ec0dc861511a5 0x110c08c8748832f 0x1d2208cc23309ba 0x105c27184dd0ace) (w 0xfbc0cfc2330f22 0x189409d81390d22 0x1dc41b583088357 0x8cc22687550ebe)) (q (w 0x6e40d586930416 0x193c312813b00be 0x4ec11984dc8357 0xfbc0d9c417035b) (w 0x6aa0e7c44d0383 0x1a420d5c1ed02f6 0x189409d819f0272 0x61434941d183da))) (q (q (w 0x6ac34581d1030b 0x4e40c241d183da 0x1a2c0e883ef0d22 0x6160f686250356) (w 0x17a0e8c0fd0f41 0x193a0c2c18d030a 0x7b401641d383e2 0x1d9a051c2710146)) (q (w 0x1d44014805b02ae 0x9c415482a70652 0x1ac21d40298146 0xac016406b879e) (w 0x10da016c2710522 0xbd4016839b0816 0xa4175828f054a 0x4c43a8402984e2))))) (q (q (q (q (w 0x9c41a380a30052 0xa407787508053 0xb605a83e48053 0x1c42077c273027d) (w 0x832098c6b70dbe 0x105c098413f899a 0x1c542da4131874e 0x8cc12181670412)) (q (w 0x55e006861b01fa 0x7562da85390ba5 0x3430d80710e29 0x1134006861b03aa) (w 0x1f4c02541d5882e 0xd24131807b0536 0x16743ed8281068e 0x45417d86210b6a))) (q (q (w 0xf2c1e386d30222 0x75e312800d0c36 0x44408a81010b69 0xdac0508319079e) (w 0x186c0ea862d03ae 0x115c0068255001a 0x167418886208143 0x45403183cd0b6a)) (q (w 0xf2c1e3862d0222 0x1c1c9824503ae 0x1894006861b0142 0x186c0b386248143) (w 0x13cc0ab4101801a 0x203c31288c30b2a 0x186c11980a10c4e 0x4e402f4157801a)))) (q (q (q (w 0x4042da81570c5a 0x174c05086270156 0x189c031801a8143 0xf742da816701be) (w 0x186c2f782710146 0x2841cf8625001a 0xe7c11240df884a 0x189406f86210142)) (q (w 0xbb417b843681bf 0x28420586d105d2 0x186a06fc0df0c5a 0xe7c312800d0bce) (w 0x40606f862f0142 0x504273865d1281 0x6e440887710b2a 0x4e602f82330416))) (q (q (w 0x187422681010b6a 0xe7c312800d0c36 0x28606f862f0142 0x1634361806d0f31) (w 0x95405086230dae 0x189201dc03b08ae 0xec0508623003e 0x113409c86248077)) (q (w 0x18b430e86d10c5e 0x1892036c5b50076 0x18b4368862f0bce 0x1e6201dc06d0076) (w 0x3430d406d84aa 0x23c025403b8076 0x20ac47585b48097 0xe1422e85830e1e)))))) (q (q (q (q (q (w 0x189c22685d304aa 0x147c00f800d0156 0x188c01d839f0c4a 0x22cc00f403b8142) (w 0x284311862500be 0xa04470408f8ba6 0x23c2da80f70c4a 0x174c31080a10c46)) (q (w 0x63a047c00d0c36 0x147c1cc40ab8412 0x37e05083b70076 0xce1a182c10065) (w 0x1b204cc099003d 0xdac417858d0d86 0x113400680010076 0x1b60508623003e))) (q (q (w 0x144a018c031003d 0xec1b580310b1a 0x1134006861b0522 0x1b41d683ab003e) (w 0xc60508623011e 0x161c04181411281 0x7f43cc88d70eaa 0x142036c20b0372)) (q (w 0x179c1cf88cf01e6 0x8cc03687150b6a 0x3430d80310c5a 0x284311861d003e) (w 0x189c047803b06d6 0x7a006c62501be 0x2124136403184a6 0x109408785a1073a)))) (q (q (q (w 0xee14883b700ca 0x88c08b85a10495 0x17d401d80050002 0xe4c08b811c8077) (w 0x1b60f5851d00a3 0x34047c4090ce9 0xec0bd81e90002 0x1b42028c06d00a2)) (q (w 0x170a036c00106b6 0x14403681ab000a 0x22c448585c080db 0x14415a82bc8143) (w 0x11a4127841281bf 0x1b402880df04da 0x7a400640518726 0x19d406fc40900db))) (q (q (w 0x14428e803b0d02 0x147400080048077 0xee0f5803b00a2 0x34a080c0b50399) (w 0x7a069c0b5082e 0x1b7c061413980e6 0x172a061c4170e7e 0x200c22e414188f6)) (q (w 0x1c0c36186ae82af 0x1e6425484188357 0x82c22686c30e12 0x20c04b81b9065e) (w 0xc1c034829a839b 0x12cc286851b0212 0x1c5c1b883ab06a2 0x90c12083411242))))) (q (q (q (q (w 0x137c28085250b1a 0x25c04181cd09d6 0x1134410832f0416 0x10d2034c27d00e6) (w 0x155c19f88b70492 0x126439e84eb0b0e 0xe0c26c87310926 0x27446b805706e6)) (q (w 0x82c226827d00d2 0x11243f84057865e 0x112445484ea80d3 0x7ec3af824303f2) (w 0x12ea039c2330206 0x8cc1f7808d0186 0x2344298690811b 0x8ec097408d824a))) (q (q (w 0x30406d409d8286 0x12ec3a48247058e 0x105c06181ad09d2 0x170c34883ef0346) (w 0x3060a18233030a 0x27418c80ef10a5 0x181c20586d1036a 0x30e01d864f030a)) (q (w 0x129402581050b51 0xae43ff86b509b2 0xac205835f0d02 0xec32780c3001a) (w 0x4ba025c1850b86 0x61404e40c38286 0x3be092881881b7 0x41602788230991)))) (q (q (q (w 0xa40bb80730119 0x6142e186d106d6 0x36c09d804b0d16 0x1f42f040739032) (w 0x130425284ef0fe6 0x19dc26481050986 0x1a3440c812500e6 0x6142e181030cc6)) (q (w 0x32039c04b0d16 0x1ce039807d8242 0x13ac0bf408d8ffe 0x143c2f081cb0e62) (w 0x1a2c0928073011a 0x63440c81850096 0x19e03388a68097 0x5ec327813b0181))) (q (q (w 0x12e15c804b001a 0x8ec0c282990b85 0x14327404b8096 0x160c285c30096) (w 0x7a025c88d0cd1 0x55c46b4073829e 0x1712046c7310d86 0x14ba06dc23d1036)) (q (w 0x1312082c00d0812 0x1054467843b0322 0x16544088475073e 0x77435d84e709d2) (w 0x17dc09d844d0466 0x414148832500ca 0x16428a856d016a 0x151c082c25f001a))))))))) (q (q (q (q (q (q (q (q (w 0x97c24b81e90076 0x41403782b88213 0xd24091844d00f6 0x206424685470802) (w 0x17dc0b788730a2a 0xaca037c25f0212 0x5c11480e5089a 0x12341a285470802)) (q (w 0x21cc28a806f1032 0x4240b7816902be 0xac082401784be 0x7c25082790522) (w 0x15b400b8531092e 0x8cc3d6401784be 0x15b2015c103089a 0x11642c68585003a))) (q (q (w 0xf5420087bd0356 0x113412f8263092e 0x5c2b8853106f6 0x145443988190a8e) (w 0xf54200802a803b 0x17dc09180170ae2 0x151c12f849703d2 0x5e28a88731032)) (q (w 0x5c00684090ad9 0x97c24a852f092e 0xc940314017803a 0xae415801e803b) (w 0x672031c709003d 0xfd434f406f8052 0x3961f8882880f7 0x7a082c3f50f85)))) (q (q (q (w 0xcac035410984fa 0x46e094811a80d7 0x32090c1730331 0xcbc2bd412383da) (w 0x7c22681610b0a 0x4b6096800c8253 0x4ca006c2b90019 0x50c02d412f8286)) (q (w 0x145420583d280b7 0xf62099c547002e 0x5f4097414380fa 0x19320a7c3d307b2) (w 0x50a0abc64b0146 0x53c02f4143802e 0x25320afc123002e 0x1e820b0c0990422))) (q (q (w 0x29c1a541698416 0x15b2053c15f002e 0x29c298820b0eda 0x14ec099815f0ade) (w 0x1fac03540a780da 0x5c0a780a680d7 0xa9c035805a814f 0xc9400682ad0a0e)) (q (w 0x1454053815f002e 0x16e0538142802f 0x102403281270a75 0x15bc099805900b6) (w 0x1024006405982be 0x1642b880170a5e 0x15b4053815f0ade 0x1660c381a8802f))))) (q (q (q (q (w 0x6a017c02f00ed 0x239202dc27101e2 0xfb4419404b8096 0x15e02b801e80d7) (w 0x1dcc04b80830831 0x9343cc88a30952 0x7c197844d0416 0x12242ca80a30d06)) (q (w 0x139427387310d86 0x2f434a875b09be 0x17c0dc81eb0ca2 0x1a6a03bc1230276) (w 0x6e412681c901de 0x1e040a681ae814f 0x26c0ca84fd01c6 0x29c43a8003090e))) (q (q (w 0x159c2748901083a 0x2dc39884c10a0a 0x137c27186bb0172 0x1e4402b869901b2) (w 0x4ec119819f0372 0xa041f886950cce 0x48c03b867900be 0xe05e81eb0ca2)) (q (w 0x66c41f822f0d2d 0xfbc09d819e80af 0x26e014867880ef 0x2c0088015002d) (w 0x4601d864c8017 0x2a00ac07d1031 0x36620980a78766 0x38e208812d07a9)))) (q (q (q (w 0x5a077c0030d15 0x260098009001e 0x1c0c36187cb04c1 0x3bc2e2400f86f6) (w 0x118401180e08027 0xdec361800f0afe 0x5e0dc8044801f 0x1162011c20508a1)) (q (w 0x82c0a2404580f6 0x3c601485be81c3 0x58c10c808b0279 0x40c1058233031e) (w 0x49e23e82428117 0x4b618d83230015 0xd22099c0770bd1 0x1edc2e0402f805e))) (q (q (w 0xccc198827e827b 0x5163a688d68287 0x6a0a6c00902d9 0x2402d401b8012) (w 0x16e3c283428013 0x141419e814310dd 0x16c24f84a30e06 0xa4c334405b809e)) (q (w 0x11141be869d00b6 0x1274381873f067a 0x13c066861f093e 0x33609683ce80b7) (w 0x51404680bf1269 0x6e422681690466 0x3842e741438416 0x5fa070c2330416)))))) (q (q (q (q (q (w 0x1484067414f8412 0x12c21f877082bf 0x1014171854a8097 0x14dc159821f09a2) (w 0x11340438377070e 0x22e20b1c2170372 0x5b61c081f50d8a 0xa041f8813b0095)) (q (w 0x394463404b8372 0xc3c026828107e2 0x5ce3b7847282df 0x4d607384e10269) (w 0x5de07e870b029d 0xc0c04884531125 0x5dc055812701f6 0xe9c07e8209029e))) (q (q (w 0xeec05c80b70466 0xe0404f86f481f7 0xfcc11a409f81fa 0xcec23f851a824f) (w 0xa0419780b30032 0x85c1c0877c8167 0x7141ba81c882f7 0x17a423d85dc82fb)) (q (w 0x4c405a85be82ff 0x5b433b413188f6 0x192a0b6c6910bc2 0x4da0c3c65708f6) (w 0xfb4069418f816a 0x5b4207817e81a7 0x19dc186817a82db 0x1a4c22686910bc2)))) (q (q (q (w 0x5b401c86a482f7 0x3ea01cc17b074e 0x11ec002416d8d3a 0x21540438100832b) (w 0x141d381950b96 0x65407c8140832b 0xf020a0c00502fe 0x16fc07c8131093a)) (q (w 0x140bf81410cfa 0xf0405a85c88263 0xa041f684170283 0x1433c80130d32) (w 0x3dc06f8650832b 0x4c33c85e3032a 0x5ea06fc0050262 0x4c62f085c301f2))) (q (q (w 0x16fa01cc0df0071 0xe407c85cb08f6 0xe606f813102fe 0x85c04381630289) (w 0x178c0528131889a 0x19e433386950d16 0x37c01c80130d32 0xe9c18681768073)) (q (w 0x7ac0c3816d030a 0x6140bf818500a6 0x19f403b812281bf 0x6140f5818701be) (w 0xe601c81850006 0x6142e181b90085 0x4fa021c0050d26 0x62436f854910da))))) (q (q (q (q (w 0x3ac35f849d094e 0x2d41e082030426 0x37e029808707ce 0x53a075c1570b71) (w 0x1ba420b823310ae 0x171c0f5865282c7 0x8dc165813e82db 0x6ec268853d0472)) (q (w 0x95c106413f8306 0x4fc29e81db0122 0x5b40c18149114a 0x4ec1f781b900a6) (w 0x37c1d3816300ee 0x2aa06fc043074e 0x37c05686870896 0x10c00f80390522))) (q (q (w 0x1d603a85cc8157 0xf6c0df811b02f9 0x5242688239046e 0x6e409d81830376) (w 0xe9c37480df87de 0x3e407e80ad02da 0x14c01c82910156 0x28c2e640ab8086)) (q (w 0x4fe05185ca8237 0x2ee05683a70175 0x5262e081eb0c99 0x1e820b1c2910175) (w 0xe40b18381042e 0x2ea0b1c0430156 0xe4148816301fa 0x1b2021c0ab0086)))) (q (q (q (w 0x17a40b385d7069a 0x7c05185de8157 0x175a051c5af0bc2 0x16bc05181eb00e2) (w 0x17a42f080390156 0x5e403640438086 0x194424e80a38d76 0x9ec38340ab816a)) (q (w 0x1a0c03683ef04d2 0x134205dc651003e 0xfc05d85370146 0x6e405a80ab0192) (w 0xb201fc651010e 0x21c01f820901b6 0x4c34c868b0bc6 0xb601c804301de))) (q (q (w 0x7dc1cf81c30281 0x53407f8225082e 0xfdc0ac80e3005e 0x1b432583ff0502) (w 0x7c0088393017a 0xb41db80a5031a 0xbc02880c2805f 0x63400f8011017a)) (q (w 0xbe01683b7014a 0x294017803b0cad 0x4c2017c02d076e 0x14c036864b0ca6) (w 0x235c29984d08073 0xe4406c403b816a 0x21c01d403f87a2 0x10e10b818d0077))))))) (q (q (q (q (q (q (w 0x10c01c806d0cad 0x292017c18d005e 0x195a01cc3b700a2 0x3441e5839f01be) (w 0x15dc37480390b72 0x1400080110726 0x5b402983b7014a 0x10e0c285c28073)) (q (w 0xe7c27a84130199 0xedc06f881d021e 0xa040b686e900a6 0x28e02181eb0b7e) (w 0x6e405185230b81 0xbc01c804303d6 0xeb410340a3805a 0x1b5c12c845508b6))) (q (q (w 0x134424986df0b0e 0x105c0dc87bb038e 0x8dc20f40ab889a 0x1eec2aa80810122) (w 0x113409380ab00d6 0x1ba409d8281042e 0x10c325816d00a6 0x148c326406b805e)) (q (w 0xe4051806a8103 0x172a01cc02d005e 0xe4035c65703d6 0x1c4052402f805e) (w 0x36201cc3b7000a 0x2461e583d1059a 0x3dc05a823302e9 0xe6016802f0072)))) (q (q (q (w 0xe4348818f0cf9 0xfe42154039805e 0x52c274855f0486 0x119420084170466) (w 0x1472051c3ed0726 0x28e14080a30246 0x474166812d0659 0x15dc06885a107a2)) (q (w 0x34404840bb8726 0x8ec1c985770186 0x29403b80a28123 0x28e0218209076e) (w 0x104c096803f079d 0x1c4051403f8222 0x28e01c802f005a 0x7c33a80910245))) (q (q (w 0x16fc03883b7014a 0x10c017802d0146 0x2ec34340918072 0x28e1db80a5003e) (w 0x1464026876504d5 0x4ec11d803f0b5a 0x124409183fb0246 0x28c22b867d0372)) (q (w 0xe402180910b96 0x42017c02d005e 0x29400280010bea 0x5aa01cc02d076e) (w 0x17d428e80f70466 0x1dc10480050246 0xe401683b7014a 0x17d43434039805e))))) (q (q (q (q (w 0x29400280010072 0xe6016802f076e 0x14c10b80870155 0x6e4040833901d6) (w 0xa44056806d0c9e 0x13622b806e807f 0x52201dc2170075 0x634026803b0792)) (q (w 0xe4016802f007e 0xec03880388077 0x3dc09185ca807f 0xe401f869d0042) (w 0x1bc016403f8076 0xbe01c8457005e 0xbc03881970d0d 0xbe01f803b0072))) (q (q (w 0x177201cc05103f1 0x16bc036840900de 0xb6c036403b83d6 0xe401d85df0142) (w 0x17642f081eb0b5e 0x34c2f040398bca 0xec40685dc8077 0xdb42f487210b5e)) (q (w 0x2940fc85e1003e 0xe42eb8133076e 0x17a201dc02f005a 0xe401d85d700e2) (w 0x1a4a016c02f005a 0xc5c005402f800a 0xee08d867e8073 0xfe2df81eb0c95)))) (q (q (q (w 0x6e409d87cd0499 0x146036864e809b 0x40c045837f02d1 0x144017868d0cc6) (w 0x90c184881080df 0x2341b584eb0b1a 0x1bc34582330286 0x144017820b089a)) (q (w 0x132c06c40518d02 0x2f404e818c80df 0x44c017405180a2 0x1b42eb405180a2) (w 0x2d435f4071810e 0x1c43e8810080ef 0x1b432883a70502 0xa4326407180a2))) (q (q (w 0x109403880650c96 0xd7c0084071805a 0x2060168071000e 0x3cc1b5806f0795) (w 0x113410b83e5028a 0x19341b485d7010e 0x144040807100da 0x242400f406f805a)) (q (w 0x1be037806d00a2 0x96c05a81370bc5 0x139424484e70b2a 0x26c03780510b12) (w 0x12242ca825b0d06 0xb42c484e509ce 0xdb2038c05100de 0x1bc01686d1026e)))))) (q (q (q (q (q (w 0x137a040c051016a 0x82c2c4844d011a 0x177a043c06f00a2 0x2040528087026e) (w 0x2d403883b700de 0xd7c016408180a2 0x22c403b4007800e 0x1ac41cf88cf01e6)) (q (w 0x139427384890b2a 0x1c33a85890466 0x2d4038806f005a 0xf92003c08100a2) (w 0x82c02880b51162 0xd5c003808700de 0x1e0378007010e 0x1c00f820b0ed9))) (q (q (w 0x1024003c05100de 0x212c005405180a2 0x2e265841301b2 0x144037c0650185) (w 0x1c05e802d084a 0x106c1438172800f 0xe840544051875a 0x1de00386e880e3)) (q (w 0x6e40e382ff0f01 0x1c09185ae8103 0x14c09185c701f6 0x21e003804300ee) (w 0xf4c0ae8277025d 0x1c03a840b07aa 0x51c0224075805a 0x12c09a818b046e)))) (q (q (q (w 0x1d422683fd002e 0x3942be84d10a7a 0xfc4029802d084a 0x5240038043074e) (w 0x10a00bc087000e 0x5c043800706aa 0x1c09180f0802f 0x170203ac017005a)) (q (w 0x1d600380750246 0x1be016842500dd 0xb4212806502ad 0x53c0f08080810f) (w 0x137c35d873109d2 0xeec3ad8289016e 0x1c02181b901aa 0x21c01680750276))) (q (q (w 0xec00b807500de 0x16e201dc017000e 0x1940ab80070302 0xec0c0802d084a) (w 0x10da01dc075002e 0x1bbc2d384150652 0x13a42ca82a108f2 0x6043ad86bb09ce)) (q (w 0xb421283a70466 0x1c09d81b90086 0x1d401d864d0cea 0xb4212801700ca) (w 0x16bc0108054802f 0x171c2dc800b01e6 0x4c016812300da 0x45c2dc4021800e))))) (q (q (q (q (w 0xb4003800b0222 0xdac18488068077 0x6e411987550096 0x2a025c13b0416) (w 0xec11d80c30222 0x5c0098021005a 0x12c0a44021800e 0x1c2e081230086)) (q (w 0x1dc41cf83c68077 0x8cc070844d06d6 0x19d419280558372 0x54409d80a50076) (w 0x840a485c10246 0x1c01680170026 0x1164073807a802f 0x1dcc2c980230cd6))) (q (q (w 0x113429284890d86 0xcbc01684250ff6 0x1c021801f06f6 0x1c0218281002e) (w 0x48c19787348043 0x10c00b801f00ee 0x1c04a4023800e 0x7ac2eb403b802e)) (q (w 0x7c0dc85230076 0x1b60038043002e 0x4c011801f0096 0x1c02180170042) (w 0x19409485d68043 0xb400184250042 0x5c00380430076 0x7c1e480988047)))) (q (q (q (w 0x8c00b80070086 0x1c021803b0006 0x25c1c184188007 0x13407084a90106) (w 0x14401d81230372 0x7c226806d065e 0x19ec0038043002e 0x4ec02a40218042)) (q (w 0x5c00f8021064a 0xc09180070086 0xe036802d0076 0xe2003c0110d11) (w 0xdfc1b34011863e 0x8601585e2802f 0x17a00ac0030029 0x59c01740238006))) (q (q (w 0x29401185cd005b 0x2433f40398cb2 0x1024032403b8006 0x11ec01d404b884a) (w 0x69c01c804b0d4a 0xbc01185cd014a 0x36001800c8073 0x4c0f883550b71)) (q (w 0xc00680f106be 0x12e1d383788077 0xc2bb80ed07ed 0x1560f885b8809b) (w 0x3401d85cb0096 0x1340098023005e 0x19e201dc0030072 0x7c403c840902ce)))))))) (q (q (q (q (q (q (w 0x12e001804d0052 0x1b60b3834d0159 0x3d40d280490fc9 0x4405a813b0b56) (w 0x9c400d83dd0bc6 0x1b434c867907de 0x12c2048003009a 0xe4017803b001a)) (q (w 0xe610881d08023 0x142201dc6bb02a9 0xb14082404981ba 0xd7409087ac8097) (w 0x220c0de82e5070e 0x1d7c0d687a1052a 0x14c10880f70466 0x172a026c44d0276))) (q (q (w 0x1342f0406f8366 0xa433b804f07e2 0x4ec060868d0022 0xc0e98043001a) (w 0x1d600181f0809b 0x177401cc3810071 0x214074407786aa 0x2c07981150b2e)) (q (w 0x4c02f85bf07e2 0x12ba005c00300ee 0x177443181dd0e3a 0x2c05a84090276) (w 0x44006804d08ae 0x4fa005c0290466 0x441d3807706f2 0x6c01b801c80ef)))) (q (q (q (w 0x1ba00dc00304e2 0x4c00d83fb00be 0x1134006804d00ee 0x76001800b0022) (w 0x23b433e801b0d31 0x4ec0ee84e70b2a 0x4428580b50812 0x134005801d0466)) (q (w 0xa0408f400b801a 0xde35d889c803b 0x11c0a98025053d 0x1492012c4ff0976) (w 0xabc19a847f0092 0xef41df8303020e 0xdc424384b3002e 0x106c2be853d004a))) (q (q (w 0xe9c1fe816f01ca 0xfc409d8281089a 0xfc400e80b70172 0x44014803f001a) (w 0x2c0b6804d00a6 0x115c004803e802f 0x1ac23d80030022 0x26005804d002e)) (q (w 0xa400684090561 0x134004800b084a 0x24204806c8023 0x260068011009a) (w 0x46001805f00a9 0xa4158800d0812 0x6c3284017884a 0x5c20481f10c96))))) (q (q (q (q (w 0x24006804d0022 0x582004c0030016 0x3a005c01f06f6 0x225c25f853f0336) (w 0x4610880fd06f6 0x8b419d809300b9 0x5e00f837b065e 0x1cf4279858502e1)) (q (w 0xdec1e180170a42 0x3f400f821100e2 0x13cc030800e802f 0xe9400b85490a7e) (w 0x7c07e82110022 0xf0c1d1804a801f 0xf52008c2dd077e 0x20e200bc6c30eee))) (q (q (w 0x42c47180590616 0x13ac29f858d048e 0x8041078649002e 0x1f408187a10466) (w 0x116200dc003089a 0x15242c385950022 0x11343d0820f0326 0x1a40d840118206)) (q (w 0xc3ac4029818e 0x11c00f8042808f 0x243ac40478012 0x3c2d740038006) (w 0x8c2e385b90086 0xa440328053001a 0x27c2ef400f8006 0x52433a8281074e)))) (q (q (q (w 0xfa024c1850012 0x124005c1390016 0xfe0c28047001e 0x3c2df81390085) (w 0x3e004803f0b82 0x194004802d0c99 0x7c017402d8522 0xb6007802d005f)) (q (w 0xb401780090219 0xfe0048282805b 0xe600480390bbd 0xfe004803f0c99) (w 0xdec479868d0035 0x6e1488065007e 0xdec479868d0021 0x19401f801b0023))) (q (q (w 0x56c327401b8522 0xa44032803f0036 0x6e0078053005a 0xe4008c0110019) (w 0x1c3c02080ce8073 0x11740628583094e 0x34204864e807f 0xb402980390562)) (q (w 0x6e007801b00ea 0xb6004802f0d0d 0x1a1c14880ad0022 0x1f3c02d40118012) (w 0x4433e800d07f6 0x14c007802d06f6 0x8c400d80090d0e 0x10a007c00f0036)))))) (q (q (q (q (w 0xcdc06b400b8016 0x1dcc293828900e6 0x16342c7862b0e06 0x11342f683a7084e) (w 0xa44021801f065e 0x2e00780030016 0x68c0e084430e3d 0x2c00681030276)) (q (w 0x1d43264011801e 0xca00fc0090037 0xa2c22c86e30f66 0x19c1d483a3040e) (w 0x22407c82370472 0x105c34685e109ba 0xdec09d83ef069a 0x3400f802f089a))) (q (q (w 0x44005800f00a6 0x137c36188688017 0xea007c057107e 0x9c21140118276) (w 0x3cc4288597073a 0xd43d081910342 0xaec2d7813d0422 0x23a200fc009064a)) (q (w 0x9423f80b3090e 0x4400c81df016e 0xfc41408109003a 0x16e4119801f0b7e) (w 0xcbc2e3813b00ea 0x3401185c50b86 0x11c001800b00a6 0xc01185ca8007)))) (q (q (q (w 0x139c02b82408007 0xf40b2859509e6 0x107420d84c7055e 0xe0c1b982330276) (w 0x132409280168023 0x5e26f84e30982 0x1dcc27782490089 0x6625e84c10d86)) (q (w 0x2c34180310bc5 0x1d4328401d8012 0xc005868b003a 0x2400a8688803b) (w 0x64c258815e802b 0x1af40cd800f0162 0x3e02782331106 0xfc00c823f1049))) (q (q (w 0x1d6c05f8449037a 0x66226823303ba 0x6dc1198191113d 0x3dc00a84090cea) (w 0x140fc80b50002 0x1fa000c0090196 0x137c498870300c6 0x2d429481dd0512)) (q (w 0x3cc0c88814800b 0xe7c20a88cf0876 0x139c2ca881110c2 0x1a0409d80b503ba) (w 0xac3250466 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1085491213576445977),(1,917528),(2,170161456337555796945213491061624332927001),(3,1013426472713093184),(4,213),(5,97),(6,40),(7,11419163622715953656752673503818618226661629624345),(8,20771439044077621829192166852184776745),(9,15033171992),(10,4888617851578215586984106937098265),(11,93998594710545582694670361),(12,1900388017010184904535710385207856807000153707841262460953),(13,14227767360),(14,1835120),(16,12544794829221423390745),(17,153),(20,27808429968783381346041876),(21,1531271707766267929),(23,1015893),(24,391859901187727385),(27,1860047126223175702),(40,67076048437327),(41,67),(58,193),(71,7822320255012717273113),(83,123710025187532),(87,4612068860133869092893),(140,60480119382054),(149,123709756670112),(214,549499634658582569),(224,67077793128489),(231,68727060570153),(306,105561505579069),(344,109958679560256),(349,16174915785),(386,1085491218744074273),(516,47833655091225),(1050,3468402264857574031380),(1127,1085491220154228896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2589281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x29a002c13b0009 0xc9407988cf0256 0x99405785e0803f 0x1200fc23b003e) (w 0xcbc01880510bca 0xa442268233003e 0x14c00480150576 0x34001801d0002)) (q (w 0x7e0478680802b 0x4400b8019001d 0xfc40d6841d0836 0x2c029868d0cee) (w 0xc00f813b089a 0x19ec002400f8012 0x3c197840900a2 0xc0298009003e))) (q (q (w 0x3400a844d0466 0x6001801d0002 0xe1401483051069 0x102415885d70112) (w 0xbc05a800d0276 0x1d4004864d0c9e 0x6001801d0002 0x2434380310bd1)) (q (w 0x1403a8656800b 0x600180010d22 0xfbc01b85170041 0x2d4006813b082e) (w 0x24341868b0026 0x1a001c0010016 0x70400d40058232 0x105c1f78005089a)))) (q (q (w 0xba002c0090276 0xc0068005039e 0xac2eb40078002 0x16e405a80370a2e) (w 0x4ec20b83ef0046 0x3400280750c9e 0x380010006 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h63 h64 h78 h79 h92 h114 h123 h124 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u128 := (R u124 (R u123 (R u92 Z3085 92) 123) 124)
  have u116 := (R u124 (R u123 (R u92 Z3087 92) 123) 124)
  have u108 := (R u124 (R u123 (R u92 Z3088 92) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2589281 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1504,Z2753,Z3995⟩,⟨Z465,(R u51 Z1773 51),Z3321,(R Z4114 u107 107)⟩,⟨Z795,Z2020,Z3653,Z795⟩,⟨Z1129,Z2345,Z3875,Z1129⟩⟩,⟨⟨(R u1 Z43 1),Z1539,(R (R Z2854 u115 115) u127 127),Z4022⟩,⟨Z500,(R Z1843 u44 44),Z3434,Z4158⟩,⟨(R u21 (R u1 Z849 1) 21),Z2051,Z3715,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1199,Z2383,Z3903,Z1199⟩⟩,⟨⟨Z149,(R (R Z1628 u28 28) u64 64),(R u57 Z2924 57),Z4045⟩,⟨Z570,(R u37 Z1906 37),Z3512,Z570⟩,⟨(R u51 (R u27 Z956 27) 51),(R Z2142 u58 58),Z3760,(R u51 (R u27 Z956 27) 51)⟩,⟨Z1288,(R (R Z2460 u44 44) u64 64),Z3929,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u101 (R u65 Z1698 65) 101),(R (R Z3184 u58 58) u64 64),Z4082⟩,⟨Z681,(R u37 Z1970 37),Z3575,Z681⟩,⟨(R u85 Z1064 85),Z2299,Z3827,(R u85 Z1064 85)⟩,⟨(R u92 Z1432 92),(R u51 Z2613 51),(R (R Z3951 u78 78) u107 107),(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1512,(R Z2778 u50 50),Z3999⟩,⟨Z472,(R u51 Z1785 51),Z3328,Z4122⟩,⟨(R Z799 u15 15),Z2025,Z3661,(R Z799 u15 15)⟩,⟨(R u21 Z1140 21),Z2353,Z3880,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1550 u78 78),Z2863,Z4028⟩,⟨(R Z510 u78 78),(R (R Z1868 u108 108) u116 116),Z3441,(R Z510 u78 78)⟩,⟨Z897,Z2056,Z3721,Z897⟩,⟨Z1205,(R u63 Z2390 63),(R Z3908 u107 107),Z1205⟩⟩,⟨⟨Z158,(R (R Z1632 u28 28) u64 64),(R u57 Z2928 57),Z4066⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1911 37),Z3521,(R (R Z589 u28 28) u44 44)⟩,⟨Z993,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3764,Z993⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2483 u108 108),Z3935,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z370,(R Z1735 u50 50),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4086⟩,⟨Z694,Z1983,Z3614,Z694⟩,⟨(R u85 Z1069 85),(R (R Z2325 u105 105) u125 125),Z3832,(R u85 Z1069 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R u51 Z2619 51) u59 59),(R Z3957 u78 78),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1516,(R u114 Z2797 114),Z4009⟩,⟨Z476,Z1818,Z3337,(R Z4129 u107 107)⟩,⟨(R u79 Z810 79),Z2030,Z3668,(R u79 Z810 79)⟩,⟨Z1182,Z2366,Z3884,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1558 27),(R Z2883 u64 64),Z4035⟩,⟨(R u27 Z520 27),(R u101 Z1889 101),Z3470,(R u27 Z520 27)⟩,⟨(R u114 Z929 114),(R u57 Z2070 57),Z3737,(R u114 Z929 114)⟩,⟨Z1227,(R u79 Z2412 79),Z3920,Z1227⟩⟩,⟨⟨Z163,(R u92 Z1649 92),(R u57 Z3112 57),Z4070⟩,⟨(R u92 Z603 92),(R u101 Z1934 101),Z3563,(R u92 Z603 92)⟩,⟨(R Z1011 u28 28),Z2188,Z3789,(R Z1011 u28 28)⟩,⟨(R u92 Z1328 92),(R (R Z2487 u108 108) u128 128),(R Z3942 u78 78),(R u92 Z1328 92)⟩⟩,⟨⟨(R u1 Z408 1),(R u114 Z1752 114),(R u63 Z3231 63),Z4099⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),Z3618,(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),Z2333,Z3840,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R u51 Z2657 51),Z3983,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R u63 Z2814 63),Z4017⟩,⟨Z480,(R Z1839 u44 44),Z3403,Z4137⟩,⟨Z822,Z2045,Z3708,Z822⟩,⟨Z1191,(R Z2378 u78 78),(R Z3896 u78 78),Z1191⟩⟩,⟨⟨(R u1 Z102 1),(R u63 (R u27 Z1571 27) 63),(R (R Z2907 u116 116) u128 128),Z4039⟩,⟨(R u27 Z532 27),(R u101 Z1895 101),Z3495,(R u27 Z532 27)⟩,⟨(R u27 Z944 27),Z2117,Z3752,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2439,Z3925,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1672 1) 37),(R (R Z3179 u58 58) u64 64),Z4077⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1959 37),Z3569,(R (R Z642 u5 5) u15 15)⟩,⟨(R u92 Z1032 92),(R (R Z2195 u44 44) u59 59),Z3813,(R u92 Z1032 92)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R Z3947 u78 78),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z1760,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4105⟩,⟨Z790,Z2009,Z3637,Z790⟩,⟨(R u85 Z1103 85),Z2340,Z3866,(R u85 Z1103 85)⟩,⟨(R u85 Z1487 85),(R u37 (R u21 Z2719 21) 37),Z3991,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1506,Z2767,Z3996⟩,⟨Z469,Z1774,Z3322,Z4115⟩,⟨Z796,Z2022,Z3654,Z796⟩,⟨(R u21 Z1130 21),Z2346,Z3876,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1541,(R (R Z2858 u115 115) u127 127),Z4023⟩,⟨Z501,(R Z1844 u44 44),Z3436,Z4159⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3716,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1200,(R u63 Z2385 63),Z3904,Z1200⟩⟩,⟨⟨Z155,(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z4046⟩,⟨Z576,(R u37 Z1907 37),Z3514,Z576⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3761,Z989⟩,⟨Z1305,(R (R Z2461 u44 44) u64 64),(R Z3930 u107 107),Z1305⟩⟩,⟨⟨(R u79 Z335 79),Z1712,Z3204,(R Z4083 u107 107)⟩,⟨Z683,(R u37 Z1971 37),Z3577,Z683⟩,⟨(R u85 Z1065 85),(R u101 Z2304 101),Z3828,(R u85 Z1065 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R (R u51 Z2615 51) u59 59),(R Z3952 u78 78),(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1513,(R u114 Z2790 114),Z4000⟩,⟨Z473,Z1798,Z3331,(R Z4124 u107 107)⟩,⟨(R Z801 u15 15),Z2026,Z3663,(R Z801 u15 15)⟩,⟨(R u21 Z1144 21),Z2356,Z3881,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,(R Z2880 u64 64),Z4029⟩,⟨Z512,(R (R Z1869 u108 108) u116 116),Z3447,Z512⟩,⟨(R Z906 u50 50),Z2057,Z3722,(R Z906 u50 50)⟩,⟨Z1206,(R u63 Z2394 63),Z3909,Z1206⟩⟩,⟨⟨Z159,(R u92 Z1633 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4067⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1913 37),Z3524,(R (R Z590 u28 28) u44 44)⟩,⟨Z995,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3784,Z995⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2484 u108 108) u128 128),Z3936,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z396,(R Z1737 u50 50),(R (R Z3209 u122 122) u125 125),Z4092⟩,⟨(R u79 Z771 79),(R u101 Z1985 101),Z3615,(R u79 Z771 79)⟩,⟨(R u85 Z1073 85),Z2329,Z3833,(R u85 Z1073 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R (R u51 Z2620 51) u59 59),(R Z3959 u78 78),(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1517,Z2803,Z4010⟩,⟨Z477,Z1819,Z3339,(R Z4131 u107 107)⟩,⟨(R u79 Z811 79),Z2031,Z3670,(R u79 Z811 79)⟩,⟨Z1187,Z2367,Z3885,Z1187⟩⟩,⟨⟨(R u1 Z90 1),(R u63 (R u27 Z1560 27) 63),(R Z2884 u64 64),Z4036⟩,⟨Z521,(R u101 Z1890 101),Z3471,Z521⟩,⟨Z930,(R u57 Z2074 57),Z3742,Z930⟩,⟨Z1228,(R u79 Z2417 79),Z3921,Z1228⟩⟩,⟨⟨Z176,(R Z1656 u128 128),(R u63 (R u57 Z3117 57) 63),Z4073⟩,⟨(R Z613 u108 108),(R u101 Z1936 101),Z3564,(R Z613 u108 108)⟩,⟨(R Z1013 u28 28),(R (R Z2191 u44 44) u59 59),Z3791,(R Z1013 u28 28)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R Z3943 u78 78),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R u114 Z1754 114),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4100⟩,⟨Z777,(R u101 Z1995 101),Z3619,Z777⟩,⟨(R u21 Z1080 21),Z2335,Z3841,(R u21 Z1080 21)⟩,⟨(R u21 Z1461 21),Z2666,Z3984,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1530,(R u63 (R u51 Z2823 51) 63),Z4019⟩,⟨Z481,(R Z1840 u44 44),Z3412,Z4139⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,Z3710,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1193,(R Z2379 u78 78),Z3898,Z1193⟩⟩,⟨⟨(R u65 Z115 65),Z1606,(R (R Z2910 u116 116) u128 128),(R Z4040 u107 107)⟩,⟨(R u79 Z543 79),(R u101 Z1898 101),Z3508,(R u79 Z543 79)⟩,⟨(R u51 (R u27 Z945 27) 51),(R (R Z2138 u44 44) u58 58),Z3756,(R u51 (R u27 Z945 27) 51)⟩,⟨(R u57 Z1245 57),Z2450,Z3926,(R u57 Z1245 57)⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1677 1) 37),(R (R Z3180 u58 58) u64 64),Z4079⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1960 37),Z3570,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2196 u59 59),Z3816,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u51 Z2598 51),(R Z3948 u78 78),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z459,Z1765,(R u63 (R Z3237 u59 59) 63),Z4108⟩,⟨Z791,Z2011,Z3639,Z791⟩,⟨(R u85 Z1107 85),Z2341,Z3868,(R u85 Z1107 85)⟩,⟨Z1500,(R u37 (R u21 Z2720 21) 37),Z3992,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1507,Z2768,(R Z3997 u107 107)⟩,⟨Z470,(R u51 Z1775 51),Z3325,Z4119⟩,⟨Z797,Z2023,Z3656,Z797⟩,⟨(R u21 Z1131 21),Z2348,Z3878,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1544,Z2859,(R Z4024 u107 107)⟩,⟨Z505,Z1851,Z3437,Z4163⟩,⟨Z883,Z2054,Z3718,Z883⟩,⟨Z1201,Z2387,Z3906,Z1201⟩⟩,⟨⟨Z156,(R Z1630 u64 64),(R u57 Z2926 57),Z4048⟩,⟨(R Z586 u28 28),(R u37 Z1908 37),Z3517,(R Z586 u28 28)⟩,⟨Z990,Z2161,Z3762,Z990⟩,⟨(R (R Z1310 u28 28) u58 58),Z2463,Z3931,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z344 79),Z1723,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4084 u107 107)⟩,⟨Z684,(R u37 Z1972 37),Z3578,Z684⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3829,(R u85 Z1066 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R u51 Z2616 51) u59 59),(R Z3955 u78 78),(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1514,(R u114 Z2791 114),Z4006⟩,⟨Z474,(R (R Z1815 u107 107) u115 115),Z3333,(R Z4127 u107 107)⟩,⟨(R u79 Z808 79),Z2028,Z3665,(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),Z2358,Z3882,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1554 27),(R Z2881 u64 64),Z4030⟩,⟨(R u27 Z515 27),(R (R Z1870 u108 108) u116 116),Z3452,(R u27 Z515 27)⟩,⟨(R u114 Z922 114),Z2060,Z3724,(R u114 Z922 114)⟩,⟨Z1217,(R u63 Z2399 63),Z3914,Z1217⟩⟩,⟨⟨Z160,(R u92 Z1643 92),(R u63 (R u57 Z3106 57) 63),Z4068⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1932 101),Z3525,(R (R Z591 u28 28) u44 44)⟩,⟨Z1001,(R (R Z2169 u108 108) u122 122),Z3786,Z1001⟩,⟨(R u92 Z1325 92),(R Z2485 u128 128),Z3938,(R u92 Z1325 92)⟩⟩,⟨⟨Z403,Z1749,(R (R Z3210 u122 122) u128 128),Z4095⟩,⟨(R u79 Z772 79),(R u101 Z1986 101),Z3616,(R u79 Z772 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2330,Z3835,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u51 Z2653 51),Z3981,(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1518,Z2806,Z4013⟩,⟨Z478,Z1822,Z3341,Z4135⟩,⟨(R u79 Z812 79),Z2042,Z3680,(R u79 Z812 79)⟩,⟨Z1188,Z2369,Z3886,Z1188⟩⟩,⟨⟨(R u1 Z91 1),(R u63 Z1562 63),(R Z2885 u64 64),Z4037⟩,⟨(R u27 Z522 27),(R u101 Z1891 101),Z3488,(R u27 Z522 27)⟩,⟨(R u27 Z941 27),(R u57 Z2076 57),Z3746,(R u27 Z941 27)⟩,⟨Z1229,(R (R Z2429 u107 107) u127 127),Z3922,Z1229⟩⟩,⟨⟨Z177,Z1659,(R u63 (R u57 Z3118 57) 63),Z4074⟩,⟨Z618,(R u101 Z1937 101),Z3566,Z618⟩,⟨(R Z1014 u28 28),(R (R Z2193 u44 44) u59 59),Z3792,(R Z1014 u28 28)⟩,⟨(R u27 Z1358 27),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R Z3944 u78 78),(R u27 Z1358 27)⟩⟩,⟨⟨Z429,(R u114 Z1755 114),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4103⟩,⟨Z788,(R u101 Z1996 101),Z3620,Z788⟩,⟨(R u21 Z1081 21),Z2336,Z3854,(R u21 Z1081 21)⟩,⟨(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z3987,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,(R u63 (R u51 Z2824 51) 63),Z4020⟩,⟨Z489,Z1841,Z3432,Z4154⟩,⟨(R u21 (R u1 Z842 1) 21),Z2048,Z3712,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1194,(R Z2381 u78 78),Z3900,Z1194⟩⟩,⟨⟨(R u65 Z118 65),Z1609,(R (R Z2911 u116 116) u128 128),Z4041⟩,⟨Z565,(R u101 (R Z1904 u69 69) 101),Z3509,Z565⟩,⟨(R u51 Z946 51),(R (R Z2140 u44 44) u58 58),Z3758,(R u51 Z946 51)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2456 u44 44) u64 64),Z3927,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z190,(R u37 (R u1 Z1678 1) 37),(R (R Z3181 u58 58) u64 64),Z4080⟩,⟨Z674,(R u37 Z1961 37),Z3572,Z674⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3823,(R u85 Z1060 85)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u51 Z2604 51),(R Z3949 u78 78),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z460,Z1770,Z3317,Z4110⟩,⟨Z793,Z2017,Z3641,Z793⟩,⟨(R u85 Z1109 85),Z2342,Z3873,(R u85 Z1109 85)⟩,⟨Z1501,(R u101 (R u85 Z2736 85) 101),Z3993,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1511,(R Z2776 u50 50),(R Z3998 u107 107)⟩,⟨Z471,(R u51 Z1782 51),Z3327,Z4120⟩,⟨(R Z798 u15 15),Z2024,Z3658,(R Z798 u15 15)⟩,⟨(R u21 Z1133 21),Z2349,Z3879,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1547 u78 78),Z2862,Z4025⟩,⟨(R Z506 u78 78),(R (R Z1865 u108 108) u116 116),Z3439,(R Z506 u78 78)⟩,⟨Z894,Z2055,Z3719,Z894⟩,⟨Z1202,(R u63 Z2388 63),Z3907,Z1202⟩⟩,⟨⟨Z157,(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),Z4065⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1910 37),Z3519,(R (R Z588 u28 28) u44 44)⟩,⟨Z992,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3763,Z992⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2482 u108 108) u128 128),Z3934,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z349 u69 69),Z1727,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4085⟩,⟨Z687,(R u37 Z1974 37),Z3579,Z687⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3830,(R u85 Z1068 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R (R u51 Z2618 51) u59 59),(R Z3956 u78 78),(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1515,(R u114 Z2796 114),Z4008⟩,⟨Z475,(R (R Z1817 u107 107) u115 115),Z3335,(R Z4128 u107 107)⟩,⟨(R u79 Z809 79),Z2029,Z3666,(R u79 Z809 79)⟩,⟨(R u85 Z1169 85),Z2361,Z3883,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u63 Z1557 63),Z2882,Z4032⟩,⟨Z516,(R u37 (R Z1888 u5 5) 37),Z3454,Z516⟩,⟨(R u114 Z924 114),(R u57 Z2067 57),Z3735,(R u114 Z924 114)⟩,⟨Z1218,(R Z2404 u15 15),(R Z3918 u78 78),Z1218⟩⟩,⟨⟨Z161,(R u92 Z1644 92),(R u57 Z3111 57),(R Z4069 u107 107)⟩,⟨(R u92 Z594 92),(R u101 Z1933 101),Z3545,(R u92 Z594 92)⟩,⟨Z1002,Z2181,Z3787,Z1002⟩,⟨(R u92 Z1326 92),(R (R Z2486 u108 108) u128 128),(R Z3941 u78 78),(R u92 Z1326 92)⟩⟩,⟨⟨Z404,(R u114 Z1750 114),(R u63 Z3227 63),Z4096⟩,⟨(R u79 Z773 79),(R u101 Z1987 101),Z3617,(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),Z2332,Z3839,(R u21 Z1077 21)⟩,⟨(R u92 (R Z1441 u91 91) 92),(R u51 Z2654 51),Z3982,(R u92 (R Z1441 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1519,(R u63 (R u51 Z2811 51) 63),Z4014⟩,⟨Z479,Z1834,Z3351,Z4136⟩,⟨(R u79 Z813 79),Z2044,Z3707,(R u79 Z813 79)⟩,⟨Z1189,Z2372,Z3895,Z1189⟩⟩,⟨⟨(R u1 Z92 1),(R u63 (R u27 Z1566 27) 63),(R (R Z2906 u116 116) u128 128),Z4038⟩,⟨(R u27 Z528 27),(R u101 Z1894 101),Z3491,(R u27 Z528 27)⟩,⟨(R u51 Z943 51),(R u57 Z2080 57),Z3749,(R u51 Z943 51)⟩,⟨Z1230,Z2435,Z3923,Z1230⟩⟩,⟨⟨Z185,(R u37 (R u1 Z1666 1) 37),Z3158,Z4075⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1939 101),Z3568,(R (R Z639 u5 5) u15 15)⟩,⟨(R u92 Z1029 92),(R (R Z2194 u44 44) u59 59),Z3810,(R u92 Z1029 92)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R u114 (R Z2590 u113 113) 114) u116 116),(R Z3946 u78 78),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u114 Z1758 114),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4104 u107 107)⟩,⟨Z789,(R u101 Z1998 101),Z3632,Z789⟩,⟨(R u21 Z1085 21),Z2339,Z3861,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),Z3988,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,Z2842,Z4021⟩,⟨Z495,(R Z1842 u44 44),Z3433,Z4155⟩,⟨(R u21 (R u1 Z847 1) 21),Z2050,Z3713,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1195,Z2382,Z3901,Z1195⟩⟩,⟨⟨Z141,Z1620,(R u57 Z2923 57),Z4044⟩,⟨Z566,Z1905,Z3510,Z566⟩,⟨(R u51 (R u27 Z954 27) 51),(R (R Z2141 u44 44) u58 58),Z3759,(R u51 (R u27 Z954 27) 51)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2458 u44 44) u64 64),Z3928,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),(R Z3183 u58 58),Z4081⟩,⟨Z677,(R u37 Z1969 37),Z3574,Z677⟩,⟨(R u85 Z1061 85),(R u37 Z2287 37),Z3826,(R u85 Z1061 85)⟩,⟨(R (R u27 Z1367 27) u59 59),(R u51 Z2607 51),(R Z3950 u78 78),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨Z463,(R u51 Z1771 51),Z3318,Z4112⟩,⟨Z794,Z2019,Z3652,Z794⟩,⟨(R u85 Z1111 85),Z2343,Z3874,(R u85 Z1111 85)⟩,⟨Z1503,(R u101 (R u85 Z2742 85) 101),Z3994,Z1503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
