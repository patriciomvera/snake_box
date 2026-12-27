import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2579618 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782919) (lf 13758963909) (lf 57731273269289)) (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 14027432077) (lf 1728691)) (node (node (lf 702645114753925252) (lf 15772155968) (lf 702645114753925252) (lf 702645114753925252)) (lf 846777897163571348) (lf 14967038163) (lf 3457287)) (node (lf 6375858209) (lf 103915996946589) (lf 53332690001999) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 127008023109831) (lf 1941709)) (node (node (lf 113811198713999) (lf 1335380) (lf 113811198713999) (lf 113811198713999)) (lf 16040452239) (lf 14966972615) (lf 17114833147)) (node (node (lf 712727) (lf 2031683) (lf 712727) (lf 712727)) (lf 136901614280873) (lf 123159665246360) (lf 3244315)) (node (lf 6509830161) (lf 69823350956079) (lf 140202833862863) (lf 3342667))) (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 828755251310133384) (lf 12101424440460528091144) (lf 16040911055)) (node (node (lf 5570224147) (lf 105564391079976) (lf 5570224147) (lf 5570224147)) (lf 11879702673) (lf 123709085573265) (lf 139105000063164)) (node (node (lf 10805780629) (lf 15435874388) (lf 10805780629) (lf 10805780629)) (lf 12819325083) (lf 1810525) (lf 3506473)) (node (lf 123705863938193) (lf 35738356260913) (lf 15101321425) (lf 3178845))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (lf 3288702989) (lf 1695939) (lf 15839396016)) (node (node (lf 46730922074117) (lf 12080283700) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 14698602707) (lf 1148553160883421374)) (node (node (lf 33537319477269) (lf 16644833376) (lf 33537319477269) (lf 33537319477269)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 29140078370853) (lf 869299194036617376) (lf 61029942616103) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 6912598055) (lf 1630279) (lf 909419)) (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 15906611405) (lf 16712130775)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 4228276263) (lf 9076798001593970114710) (lf 3326223)) (node (lf 10551960982613844508694) (lf 7084401006900703232156) (lf 6510338127) (lf 3293509))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 8486430125394151096454) (lf 15906480301)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 26941189333009) (lf 1712209) (lf 17114816699)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 6376104027) (lf 3359007)) (node (lf 53328528777241) (lf 8523341883) (lf 1144037465621479630) (lf 3375445))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 114912455614661) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 11274977320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 14027432081) (lf 2089087)) (node (node (lf 12416393353) (lf 16912449620) (lf 12416393353) (lf 12416393353)) (lf 1548349) (lf 68725718605909) (lf 3244331)) (node (lf 1008894837687255184) (lf 1441187619047702576) (lf 1013431976714698912) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 138548666662936) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 1679437) (lf 811091)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 51132995510293) (lf 3227907)) (node (node (lf 85837127663780156267462668) (lf 16644882534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115557187765) (lf 139103322218701) (lf 3424567)) (node (lf 99517413531813) (lf 581699) (lf 13208364209916567371846) (lf 3228009)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 47833655336967) (lf 1958123)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 6376005711) (lf 16712130745)) (node (node (lf 1677910023) (lf 14362001475) (lf 1677910023) (lf 1677910023)) (lf 170428463464470) (lf 16711868617) (lf 3178773)) (node (lf 1318945) (lf 1564735) (lf 69825364418639) (lf 3408201))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 40136939708425) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 1335403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 53331750395977) (lf 1711436586065690716)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116998273120665752) (lf 14967087323) (lf 3227941)) (node (lf 35736342700049) (lf 8523341871) (lf 53332689952801) (lf 3490133))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 14027399365) (lf 140203773255855)) (node (node (lf 46730922074131) (lf 11275165736) (lf 46730922074131) (lf 46730922074131)) (lf 11879653521) (lf 15101206673) (lf 1720444884831944766)) (node (node (lf 3959660571) (lf 14362173526) (lf 3959660571) (lf 3959660571)) (lf 68723570860085) (lf 53332555767837) (lf 3178801)) (node (lf 319523) (lf 106115691421881) (lf 15839543492) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 6241755205) (lf 2056439)) (node (node (lf 83418980840616371454885892) (lf 12885450816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 2031851) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021045) (lf 1135030266232520908) (lf 3178813)) (node (lf 11342749829) (lf 1630403) (lf 13208364209366475784230) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 98531217785703672605851654) (lf 68726792233005)) (node (node (lf 918828892453707908) (lf 1335363) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 7449862223) (lf 8389615707)) (node (node (lf 5838659603) (lf 15435874371) (lf 5838659603) (lf 5838659603)) (lf 106115288703145) (lf 15101141145) (lf 3424537)) (node (lf 6509830173) (lf 4362592303) (lf 123710025195735) (lf 3195211))) (node (node (node (lf 1006706695) (lf 109960827043856) (lf 1006706695) (lf 1006706695)) (lf 101716705222821) (lf 44535120437257) (lf 69826438094895)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 12396644407632502292496) (lf 1711436585126035516)) (node (node (lf 1261025489527685128) (lf 138551887888456) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819341499) (lf 14967070931) (lf 3375401)) (node (lf 88521223381137) (lf 139650863194298) (lf 12986944728738600452128) (lf 3424599))) (node (node (node (lf 22541666164743) (lf 109961363914776) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 1695949) (lf 15973843120)) (node (node (lf 15944596496389) (lf 105565196386356) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 6107603027) (lf 1148555360443678942)) (node (node (lf 120407060603027) (lf 139652339056726) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 68725718556749) (lf 3375413)) (node (lf 1368227) (lf 106115557171361) (lf 15839297700) (lf 3342691))) (node (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 100344827939109294114897932) (lf 2056403)) (node (node (lf 86321931657349) (lf 117660629778496) (lf 86321931657349) (lf 86321931657349)) (lf 103916265447589) (lf 1540282755446358086) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 17047576702) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 1826911) (lf 3408193)) (node (lf 6641602578041397330052) (lf 46734412161093) (lf 1108016365720846502) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 6912548903) (lf 13490495621) (lf 197919140266024)) (node (node (lf 110512261177481) (lf 10469859356) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 14832738501) (lf 1126035161941164210)) (node (node (lf 1237015) (lf 16644571200) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 14430134471) (lf 3178761)) (node (lf 4228079639) (lf 139100905971885) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 57727649128487) (lf 127007486173319) (lf 1941677)) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 16040714439) (lf 16980599003)) (node (node (lf 5838659591) (lf 2031811) (lf 5838659591) (lf 5838659591)) (lf 136901614280857) (lf 136354475983000) (lf 3326235)) (node (lf 6510092321) (lf 8523358271) (lf 140202699612375) (lf 3391821))) (node (node (node (lf 4764852231) (lf 16644177936) (lf 4764852231) (lf 4764852231)) (lf 828759099802173576) (lf 12101532526851584983048) (lf 16040911023)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 14027448465) (lf 139104999932092)) (node (node (lf 10268876937) (lf 876628) (lf 10268876937) (lf 10268876937)) (lf 16845889723) (lf 53332555817045) (lf 3522857)) (node (lf 123708011454621) (lf 35738356260897) (lf 15101305041) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 10201423896) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 1794255) (lf 1007715)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 14430134419) (lf 3162371)) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (lf 68723570810909) (lf 139103322218715) (lf 3522869)) (node (lf 29139809902597) (lf 869298094524989600) (lf 57731273252903) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 6912532487) (lf 47834058006599) (lf 876643)) (node (node (lf 15944059559941) (lf 11274616867) (lf 15944059559941) (lf 15944059559941)) (lf 7449468967) (lf 15906480269) (lf 17114783975)) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (lf 3422871575) (lf 15101255881) (lf 3457297)) (node (lf 10551960982613844508686) (lf 9298023808194401697964) (lf 8523620447) (lf 3227975))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 1646665) (lf 16980484301)) (node (node (lf 82209907356971112272592904) (lf 15435874339) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622097) (lf 53331750412361) (lf 16846119099)) (node (node (lf 18143619768341) (lf 17047249022) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 6241869851) (lf 3490079)) (node (lf 35736342732817) (lf 516143) (lf 1843297) (lf 3391829))) (node (node (node (lf 79187223900077411688054791) (lf 10200834072) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 876591) (lf 13490512069) (lf 140203773452495)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 15101206729) (lf 69827243532351)) (node (node (lf 6789122479188201341064) (lf 17046683732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026805) (lf 51133398294557) (lf 3260715)) (node (lf 1008911880453030032) (lf 1441187619047702560) (lf 1859683) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 7315234829) (lf 5436448837) (lf 811059)) (node (node (lf 46732801122309) (lf 16644472884) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 1531274456545771588) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 123709890863261) (lf 3473719)) (node (lf 11611218085) (lf 680003) (lf 13208364209916567371814) (lf 3309929)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 56629748359175) (lf 1925347)) (node (node (lf 95118293082253) (lf 12885426211) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 7449747535) (lf 16712122552)) (node (node (lf 47830433718279) (lf 14362894422) (lf 47830433718279) (lf 47830433718279)) (lf 170427658059798) (lf 14430052505) (lf 3277077)) (node (lf 2214830105) (lf 4362592315) (lf 6376054863) (lf 3424585))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 57729796874311) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 2031651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 53331750395921) (lf 1711436586065690684)) (node (node (lf 10330320810210796666888) (lf 126457259802696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228358203) (lf 14832853203) (lf 3309861)) (node (lf 53328528744465) (lf 140200686117051) (lf 1585320401457348688) (lf 3539285))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 14027399305) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 16644374568) (lf 29139004465171) (lf 29139004465171)) (lf 12953460881) (lf 8265082710607389065360) (lf 1720444884026638398)) (node (node (lf 6107144219) (lf 15772336214) (lf 6107144219) (lf 6107144219)) (lf 35738221977645) (lf 68725987057741) (lf 3211569)) (node (lf 417827) (lf 106115691389105) (lf 15839543460) (lf 3195235))) (node (node (node (lf 84122371432583) (lf 98966515908636) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 7315497029) (lf 2023651)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 16912449643) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 1008927827197264028) (lf 3277117)) (node (lf 12148121765) (lf 1728707) (lf 127008828350631) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 127007486189767) (lf 1639378441399517228)) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 14027448519) (lf 8389615675)) (node (node (lf 5838659603) (lf 15436636262) (lf 5838659603) (lf 5838659603)) (lf 106115288703129) (lf 16711950489) (lf 3473689)) (node (lf 2214797329) (lf 532543) (lf 140202833862875) (lf 3244363))) (node (node (node (lf 1543577607) (lf 9664364560) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 57729259970569) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 17046683683) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 123709085573321) (lf 139105067049149)) (node (node (lf 1261025489527668744) (lf 139651399532616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12685107355) (lf 14967070875) (lf 3408169)) (node (lf 106113677893785) (lf 139650863194286) (lf 1585320401457250336) (lf 3473751))) (node (node (node (lf 40133852209159) (lf 10201235480) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 1679555) (lf 130857723101360)) (node (node (lf 29139004497941) (lf 12080144436) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 5704933395) (lf 1148555360443678910)) (node (node (lf 119859250946194) (lf 126458870415456) (lf 119859250946194) (lf 119859250946194)) (lf 68723839311917) (lf 51132995575837) (lf 3391797)) (node (lf 1466531) (lf 869299194305118384) (lf 1892455) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 10469670940) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14027432133) (lf 2056371)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 101716973625493) (lf 1540282755446358038) (lf 3514795)) (node (node (lf 2214813719) (lf 16913465468) (lf 2214813719) (lf 2214813719)) (lf 106115557073053) (lf 53332690034775) (lf 3440961)) (node (lf 1368103) (lf 46734143692805) (lf 1071983720075411622) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 13758931077) (lf 1621353597059530792)) (node (node (lf 110512261243017) (lf 16644276252) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 15906480325) (lf 17114800375)) (node (node (lf 1677910035) (lf 138551351017536) (lf 1677910035) (lf 1677910035)) (lf 846776247694688404) (lf 14967038151) (lf 3211529)) (node (lf 6375858199) (lf 139100905971869) (lf 6510338135) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (lf 57727649128485) (lf 127008023044231) (lf 16980484301)) (node (node (lf 26939175854089) (lf 14362632278) (lf 26939175854089) (lf 26939175854089)) (lf 1450033) (lf 13893165199) (lf 16980598971)) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (lf 106115288604825) (lf 136353804779672) (lf 3490077)) (node (lf 18143888220177) (lf 516155) (lf 140202699579599) (lf 3178833))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (lf 828759099802157192) (lf 12101532530700077023240) (lf 17114718415)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 14027432137) (lf 1139548160517701820)) (node (node (lf 12416393365) (lf 1925204) (lf 12416393365) (lf 12416393365)) (lf 12550824091) (lf 68725987057755) (lf 3162411)) (node (lf 106113677861009) (lf 35738221944865) (lf 15101304993) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 15771828248) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 1794243) (lf 1007699)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 14698569875) (lf 3187075)) (node (node (lf 33537050976269) (lf 139653010145376) (lf 33537050976269) (lf 33537050976269)) (lf 95507501207548606221221916) (lf 123709890977949) (lf 3359031)) (node (lf 10773096719422698307588) (lf 1597507) (lf 61029808365607) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 1007723)) (node (node (lf 24740957921293) (lf 11275624488) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 1695823) (lf 17114783959)) (node (node (lf 204823) (lf 688195) (lf 204823) (lf 204823)) (lf 4228177943) (lf 16711950551) (lf 3391763)) (node (lf 10551960982613844475918) (lf 9298023808194401632412) (lf 69825364451415) (lf 3342663))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 44535120453701) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 15436374118) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 44535523123217) (lf 9372081034554964132026)) (node (node (lf 13745439023113) (lf 13422461000) (lf 13745439023113) (lf 13745439023113)) (lf 864792845361676440) (lf 6376087635) (lf 3522847)) (node (lf 53328528777233) (lf 8523341871) (lf 53332690051153) (lf 3424597))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 14027399367) (lf 140203773452463)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 123709085524113) (lf 1720444884832075870)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 53332555767885) (lf 3309867)) (node (lf 1335331) (lf 1441187619047604256) (lf 13060772241828601151522) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 10469269532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 6241787981) (lf 679987)) (node (node (lf 83417800140907063963435012) (lf 138550545711156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125476) (lf 12544200348022960848916) (lf 3260675)) (node (node (lf 121506840682645) (lf 139653412798566) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472891) (lf 139103322218653) (lf 3506487)) (node (lf 99517145063557) (lf 811075) (lf 13208337187768711561254) (lf 3342697)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 56630687948871) (lf 2056427)) (node (node (lf 112710479126669) (lf 12886237248) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 6375989319) (lf 2056315)) (node (node (lf 5838675991) (lf 15033172035) (lf 5838675991) (lf 5838675991)) (lf 170428463366166) (lf 16711868569) (lf 3375385)) (node (lf 2214830097) (lf 4362592315) (lf 8523604055) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222823) (lf 44535120453641) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 2031779) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215841098488869093392) (lf 53331750363153) (lf 1711436586065559612)) (node (node (lf 1261025489527685140) (lf 13422649416) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124059) (lf 16846135515) (lf 3211559)) (node (lf 53330676293657) (lf 140200686117039) (lf 12986944728738600452128) (lf 3359063))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 936859236700815496) (lf 16040960177)) (node (node (lf 46731190509587) (lf 138549740404776) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 1728595) (lf 14093884496544365527102)) (node (node (lf 10404369013426366930962) (lf 16644751446) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977629) (lf 53332555702301) (lf 3244337)) (node (lf 811043) (lf 106115691389089) (lf 15168209060) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 5167947789) (lf 2023603)) (node (node (lf 99516071190675) (lf 109964048269376) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 1761367) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 16913358972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 1135030266232520860) (lf 3350935)) (node (lf 11611185285) (lf 1859779) (lf 131407143297191) (lf 3342701)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 127008023060679) (lf 1639370194860736556)) (node (node (lf 5301739535) (lf 13423108168) (lf 5301739535) (lf 5301739535)) (lf 12819226767) (lf 14966989007) (lf 8523833435)) (node (node (lf 188423) (lf 876611) (lf 188423) (lf 188423)) (lf 136902151184565) (lf 16711753881) (lf 3490073)) (node (lf 4362346521) (lf 8523358271) (lf 123710025162959) (lf 3260747))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 828759099802173604) (lf 57729796874249) (lf 13503584176538449985582)) (node (node (lf 5570207763) (lf 17046986878) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 14027448521) (lf 139104127525053)) (node (node (lf 10268893321) (lf 14362001492) (lf 10268893321) (lf 10268893321)) (lf 16845873339) (lf 14698569883) (lf 3424553)) (node (lf 123705863938201) (lf 139650796044462) (lf 1585320401323032608) (lf 3490135))) (node (node (node (lf 40134925950983) (lf 117657945423896) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 1794253) (lf 130857723101360)) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (lf 483379) (lf 6107619411) (lf 1148555360443547838)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 68725718556701) (lf 3424565)) (node (lf 1859747) (lf 869299194305118368) (lf 57731273482279) (lf 3408231))) (node (node (node (lf 92919001325701) (lf 117658213859356) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 14832771277) (lf 1859795)) (node (node (lf 99516071190661) (lf 126456722931776) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 1540278906820018198) (lf 3547567)) (node (node (lf 4228128795) (lf 17047683198) (lf 4228128795) (lf 4228128795)) (lf 139101174472877) (lf 69825498701915) (lf 3473729)) (node (lf 3154452519) (lf 46734412128261) (lf 1108012517094375590) (lf 3309935))))) (node (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 3154436103) (lf 918844288368394372) (lf 893035)) (node (node (lf 7379454317793297612932) (lf 138548935098396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449485359) (lf 13758931085) (lf 16712130791)) (node (node (lf 1677910035) (lf 139650862661696) (lf 1677910035) (lf 1677910035)) (lf 846777897163456660) (lf 14430036119) (lf 3244301)) (node (lf 10551816850932691550222) (lf 139100905906333) (lf 69825498701903) (lf 3260741))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (lf 57727112224777) (lf 7896134315035445444742) (lf 16980484269)) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (lf 35737416622121) (lf 16040845519) (lf 17114816731)) (node (node (lf 118207768879239) (lf 16913031292) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184553) (lf 136354475868312) (lf 3522845)) (node (lf 35736342732825) (lf 8523341883) (lf 1008928926708973774) (lf 3342673))) (node (node (node (lf 4764917767) (lf 139647641436176) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 12101532530700077006856) (lf 17114718383)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 15101206733) (lf 139104060407996)) (node (node (lf 12416458905) (lf 2031700) (lf 12416458905) (lf 12416458905)) (lf 16845856923) (lf 53332555816989) (lf 3195179)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 15101206689) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 16644243480) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 46731190509573) (lf 126455917625396) (lf 46731190509573) (lf 46731190509573)) (lf 837768498751226002) (lf 981902380672499858) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 15435915366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714830349899919622172) (lf 139103053766813) (lf 3408183)) (node (lf 10773132750418740527108) (lf 565315) (lf 61029808136231) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 56630687899719) (lf 1941739)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468943) (lf 5436465223) (lf 16577781975)) (node (node (lf 5838675991) (lf 1597524) (lf 5838675991) (lf 5838675991)) (lf 170428463464486) (lf 15101255833) (lf 3522835)) (node (lf 10551960982613441822734) (lf 9298010295745849426076) (lf 6376087639) (lf 3375433))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 57729259987013) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 53331750412305) (lf 2072701)) (node (node (lf 18143619751945) (lf 117661166649416) (lf 18143619751945) (lf 18143619751945)) (lf 1116994424494424216) (lf 6376087579) (lf 3178789)) (node (lf 53330676293661) (lf 1040447) (lf 53332690051105) (lf 3473749))) (node (node (node (lf 13355786375) (lf 92369177608216) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 13490512009) (lf 131407143362735)) (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 14027399313) (lf 1720444884832075838)) (node (node (lf 1946378259) (lf 126458199326806) (lf 1946378259) (lf 1946378259)) (lf 68723839311931) (lf 68725987057749) (lf 3326251)) (node (lf 303139) (lf 1441187618913386528) (lf 1892579) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 10940022812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 7315529805) (lf 1666398938913718322)) (node (node (lf 83418980732527781374738436) (lf 139650057355316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125460) (lf 1531274456545771540) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 2031723) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 139103053652125) (lf 3522871)) (node (lf 12148088997) (lf 1614019) (lf 13208364209916567142438) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 1035923583015338118) (lf 56630687883271) (lf 1941613)) (node (node (lf 918828891648401540) (lf 548899) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 7449731143) (lf 8523849851)) (node (node (lf 188435) (lf 15033983072) (lf 188435) (lf 188435)) (lf 1396149972701069334) (lf 16711950537) (lf 3408153)) (node (lf 4362346525) (lf 69823350956091) (lf 8523604047) (lf 3162443))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 57729796874309) (lf 69826438291503)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 12396576851988690042896) (lf 14020088513050138345532)) (node (node (lf 1261021641035644936) (lf 16644636744) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8254890043) (lf 14832853147) (lf 3309863)) (node (lf 53330676293649) (lf 105565935583406) (lf 1585320401457348640) (lf 3408215))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (lf 1925295) (lf 12175328519692063703106) (lf 15973843152)) (node (node (lf 46732801122323) (lf 139649252048936) (lf 46732801122323) (lf 46732801122323)) (lf 434227) (lf 5839167571) (lf 140203773386943)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 68725987057693) (lf 3309873)) (node (lf 1351843) (lf 106115557171377) (lf 129757540286628) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 7315628109) (lf 2056419)) (node (node (lf 99516339626131) (lf 12885590080) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740197) (lf 52232641372183) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 17046683755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 1135030266232406172) (lf 3375425)) (node (lf 12148056197) (lf 1613893) (lf 1108016365720846534) (lf 3211631)))) (node (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 57727112241189) (lf 127007083520135) (lf 2072813)) (node (node (lf 9961593105863934074886) (lf 688163) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 16040730831) (lf 8523833403)) (node (node (lf 5838659591) (lf 1597547) (lf 5838659591) (lf 5838659591)) (lf 101716973658265) (lf 136354475983048) (lf 3522841)) (node (lf 6509830169) (lf 4362592303) (lf 140202833862871) (lf 3293515))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 792726454291169416) (lf 12101532530700077023300) (lf 17114718439)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 15101206735) (lf 139105000063196)) (node (node (lf 12416393367) (lf 15033172052) (lf 12416393367) (lf 12416393367)) (lf 12819325107) (lf 16846119067) (lf 3457321)) (node (lf 106113677893777) (lf 1581121) (lf 15101321437) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 123155503644696) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 1925325) (lf 15973613744)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 417811) (lf 5839151123) (lf 1148555359906676926)) (node (node (lf 51129237069845) (lf 15772418144) (lf 51129237069845) (lf 51129237069845)) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 1351717) (lf 869299194305052832) (lf 61029942616135) (lf 3424615))) (node (node (node (lf 110512261111941) (lf 123155772080156) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 15906513101) (lf 1859763)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 4228128791) (lf 139654889193596) (lf 4228128791) (lf 4228128791)) (lf 139101174472861) (lf 6510338139) (lf 3506497)) (node (lf 56628003282983) (lf 11953832472922519257092) (lf 1108016365720617126) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26060cb839b0795 0x13e24c1c40f09f1 0x1f2a4c2c4150b02 0x262638c89879016) (w 0x7b4183498b8b6e 0x1a5c36841ed81fe 0x13ea4c7c3af131b 0x1994275499189ae)) (q (w 0xed412c49938d62 0x199436849958766 0x1bfc3da84fe932f 0x266e09c89998e2a) (w 0x161427f499d8b0a 0x268607182ee933f 0xc6c18049a385ae 0x207c3da49a586ee))) (q (q (w 0xc4a3c7c78f134f 0x1f843b685ed0cd6 0x1eec3de86f90df6 0x103c300820309fe) (w 0x26a640f87648df3 0x26b618889ab8e2a 0x38c4d7c2d7026a 0x26ce2c5898e9363)) (q (w 0x1f244dac8151025 0x26e62db86b1136f 0x9341d681fd061d 0x1bac397874903ca) (w 0x437186e90dca 0x19d433f85f89377 0x26fe08a8134937b 0x1c524e0c61f0d7d)))) (q (q (q (w 0x4e427d89c3934e 0x199c18849c580ce 0x208c3b689c78da2 0x1ee43de86f70df6) (w 0x210c15988d29393 0x13ea4e5c07300ee 0xb5c18849cd8cda 0x1a8435f49cf8242)) (q (w 0x274e26b84ee93a3 0x20444eac81f1039 0x165435a86d113af 0x48427e49d98d2e) (w 0x272427d49db89ae 0x277626b81210b2a 0xd544efc0db05dd 0x43c4cf49e18cda))) (q (q (w 0x278e14b8216933f 0x2796481832b1181 0x279e47689d111dd 0x25224f4c61f11d9) (w 0x19c435f49eb8c3e 0x27be28e892c93db 0x24c24f8c85b128e 0x24da4f9c51d0a36)) (q (w 0x27cc4b089f58a32 0x27e628b885e93ef 0x27ee4fb886710b2 0x1ea24fec6a10d85) (w 0x1de24ffc7b5103e 0xca44f24a01902a 0x1e6640787989407 0x2794501832511a5))))) (q (q (q (q (w 0x280e1bc89fc93cb 0x2074502c81f0f8d 0x13c2504c5bb140f 0x200c3374a0b93fe) (w 0xc8c46948038dfe 0x202c3ae4a0d863e 0x1f8440087ba941f 0x284e4d487589423)) (q (w 0x1f2450ac8150f55 0x286630f85d0942f 0x16d4502ca050f69 0x287650284f89437) (w 0x1dfc50fc7cf0f99 0x1d6a511c5bb1443 0x289e1e38a259402 0x28a637a875b05e1))) (q (q (w 0x213c429832710cd 0x202c3d64a2b93ca 0x28be33286cc945b 0x16d2518c8190d69) (w 0xcac4754a33942e 0x13b251aca0d117e 0x1a8436044ed89ae 0x28e61ce86d0946f)) (q (w 0x1dda51dc81f0eed 0x14ac2da4a3d9352 0x19d4180452b8a5e 0x28fe16182588a5f) (w 0x290646f851d11d5 0x22844a289951295 0x291616783e29487 0xbc2523c765061d)))) (q (q (q (w 0x1a244ac4a4985ae 0x187c3634a4b8d0a 0x293e33d86c0949b 0x912392c6fb0e49) (w 0x1f143cf4a5183de 0x294e12684570e9a 0xf6a52ac2e30601 0x191c32c4a57859e)) (q (w 0xde43614a598c3e 0x15041a486c294b7 0x934379874e94bb 0x297e4cb84f88e9f) (w 0x962530c3850d85 0x3ec4704a638d4a 0x9b412c4a6590f6 0x29a640a875a94cf))) (q (q (w 0x248e45a89230029 0x29ae2b786250d8d 0x1ec4536c7cf0ec1 0x29c627882f114df) (w 0x29ce289851d12a9 0x29cc49b8515125d 0x29de50b85bc94eb 0x13ca51dca3b1039)) (q (w 0x1f3c3d84a7794ee 0x29ee342869294f3 0x1a4a53ec54f10d1 0x71c46c4a7f8642) (w 0xb3c1224a8191ca 0x6f40dd88fa9507 0x75c0ec8240837b 0x1f6e40f87da950b)))))) (q (q (q (q (q (w 0x195a543c69d0da1 0x187c32c4a898c3e 0x2a362b384669517 0x932547c66d09e1) (w 0x15b4530474d8e9a 0x2a4e4cb84fa9523 0x90a54ac55702d5 0xdfc1f14a97859e)) (q (w 0x9541734a998376 0x764193831d042a 0x2a7651e83ca9537 0xbbc507ca0f102d) (w 0x36c2ab83630d6a 0x2a862ab86b4953f 0x1aca551c6170ba5 0x26a44084aa593ae))) (q (q (w 0x1a5c1ce86b5061e 0x11ec23f85d0954f 0x216c19188e09553 0x2ab61ce830e9557) (w 0xc3a557c7770795 0x204a558c39d153a 0x2ace1e58a019402 0x2ad639e880b0ef5)) (q (w 0x206a355c6ab0d05 0x19b41774ab78dfa 0x2aee0d185b69573 0x18ec22b87990fed) (w 0x208c3de8a5e8f33 0x1da43b686f70df6 0x1fde1ce8583061e 0x208c52fc80b0f71)))) (q (q (q (w 0x28e455fc4f9157b 0x160c3fb86670cda 0x2b061d183cc8fef 0x202c3c94ac38346) (w 0x16ec22287cb0f27 0x1dbc55b86b2958b 0x2b1e35086d8956f 0x208c3b4c80b0ed1)) (q (w 0x2b2e368830f1593 0x197a566c1210625 0x26ca567c2150522 0x20a2568c6ff103a) (w 0x20243744ad380d2 0x2b5e000874915ab 0x2b660ec82190429 0x1cf256dc38304b1))) (q (q (w 0xdc456d4add9016 0x2b7e1d1898c95b7 0x115c0008ad50f35 0x2b8630b86b295ab) (w 0x2b8e37f88110d61 0x2b9637a88130d69 0x16f4573c9b70d69 0x1bfc3b2831295d3)) (q (w 0x2bb616b82ec95d7 0x1742577c58309f1 0x20543c84af18c2e 0x1bfc5234af38f56) (w 0x2bd62c585ba948f 0x2bde1fb862b0ba1 0xc3a57cc62b0ba5 0xe1c12c4afb85ae))))) (q (q (q (q (w 0x15bc5464afd86e6 0x2bfe50386d0951b 0x68c580c58b0b76 0xe8c5804b038746) (w 0x1bc637986f09603 0x2042379c2e30191 0x2c163588ad195a2 0x852583c27304b1)) (q (w 0x2c2e0298b0983b2 0x16ca586c1a30799 0x26cc2c58825143e 0x1bd43e485b6961f) (w 0x2c4e4d388109623 0x1db458ac7cf0f79 0x1b943c283fe962f 0x2c6622b87970f0b))) (q (q (w 0x263252ac0f714a9 0x208c2db86b50786 0x1bfc37b87c71022 0x135c27c87b50f72) (w 0x2bea3dcc54f0d2e 0x3a42774b1b873a 0x18c412c4b1d8aa2 0x1b0c35186a508ce)) (q (w 0x18c65468afd0d8e 0x7ec16b83af061d 0x2c7e57886b0951b 0x1ef437d876d1519) (w 0x135c204858309f2 0x1fdc4294a8d90b6 0x2a344288693063a 0x2a360fd86870812)))) (q (q (q (w 0x1a5c58286170cb1 0x2c8642d854f160b 0xb54591c58b1595 0x2c8a592c6a30d06) (w 0x162c3684b23873a 0x13ac3d486ff103a 0x119c57b8b230cda 0x2bde1ce8865164a)) (q (w 0x2c8e27583f70ba9 0x1d9417b86ff0f52 0x199c34a830f0d06 0x2bde1ce8af70cca) (w 0x1b1c351862b08cd 0x1544424838514c2 0x21941f88af70a82 0x8541488b2110d2))) (q (q (w 0x214418e832110a6 0x17d402981fb03b2 0x140c210885b0be6 0x1a1c3498a8d10ba) (w 0x21a4318884895ef 0x2c86432835706aa 0x18c4434854f154d 0x2c8455881af1092)) (q (w 0x7641df832d0422 0xb5c174886503f6 0x2c8634b86b48c63 0x1a5c2c583af1595) (w 0x7ec593c869164b 0xa4454582d710d6 0x18c44298327042a 0x17d402981d907e2))))))) (q (q (q (q (q (q (w 0x1a4c546885d0842 0x216c4358af70d0e 0x26de4db85bc8c63 0x1bfc1ab88110d69) (w 0xc843b28a2b10a2 0xa5c10a830f0432 0x1a4c28286e10722 0x199433684d710ba)) (q (w 0x153c02981fb03b2 0x1bdc3d68b22951b 0x1b6434a86b5102e 0x112c2ea4af78a0a) (w 0x21441ab8af70a42 0x86419082331456 0x2a342a785f30b56 0x1a4c2fa885b0c62))) (q (q (w 0x2bc45714af78d0e 0x217422584f90f6a 0x12842828695084e 0xa5c37086db0af2) (w 0x76420483f1042a 0x153c2f98af700a6 0x17d442d8631151a 0x1db457d4a8d8d0e)) (q (w 0xe4427c87bd0df6 0x16dc51083ca95c7 0x2b8c190885095ef 0xa5c42e821509ae) (w 0x1b6436d85050af2 0x76420486a10d26 0x21a2571c05303f6 0x216c3188ae3151a)))) (q (q (q (w 0x16da318c5f50d0e 0x6d426b8a1d943a 0xc8419388d911c6 0x153c20486930a0a) (w 0x19b42754a8d8af2 0x8543438a8c95c7 0x2c8e02981d9052e 0x1bfc3b2839115f5)) (q (w 0x113c1224b298f52 0x23e44ca83270586 0x268c178835703be 0xc3c3b286ff0eb2) (w 0x13bc33684d712a6 0x153c1f884271652 0x141407183910942 0x76414b82151646))) (q (q (w 0x2c42591c05303f6 0xbc441e875b0366 0x38c2a7866d09ae 0x1bdc40b86b09623) (w 0x2c44594c4ef0f5a 0x85414c8291015e 0x77c11986170916 0x153c0ec85d50ba2)) (q (w 0xd241ef4b1181c6 0x16dc35a81911657 0x1ed437f87c71022 0xc7447184d709f2) (w 0x2cc4194b2d8a9e 0x1f1c2db81910366 0x135c27c87b50dfe 0x13e2597c54f11f2))))) (q (q (q (q (w 0x204c58f4b3189ae 0x6d42db87c90dea 0xa641488b2d165e 0x11345888a8d042a) (w 0x1414290844f0896 0x1a5435384670d26 0x128459186db0c2a 0x1a1c20483f10af2)) (q (w 0x17d402981d90b56 0xa662a786310be6 0xf2a227cab30d69 0x2a361778a25944a) (w 0x196424d862908cd 0x8d4588c3f10cbe 0xa5c349821504b2 0x1b8430a86a70d52))) (q (q (w 0x76434382990db2 0x16da14cc5f500a6 0x9c432b4ae795ce 0x28142db4b1f8cbe) (w 0x2cb628286e09647 0xedc1a185050db1 0x2cb414b8215064e 0x14c0ec893d0d26)) (q (w 0x2a8e55186b2965f 0xf2c3bc86f51026 0x24c0574b3386ae 0x19c1ae883110e6) (w 0x1c543bb81390796 0x45418a87650dfe 0x13fa599cb3311be 0x1a9c2d34b35962e)))) (q (q (q (w 0x1b8436d84a1166f 0x128429c85a69673 0xd0c19f86d90d06 0xa5c10a8327076e) (w 0x2cbc27a86931672 0x14c0ec85ab0d0e 0x197a1a1c5f30bea 0x8d410a4539889a)) (q (w 0xa641a14b2f8522 0xd0e35482588533 0x2ac2500ca010d65 0x2ce616b81b506ae) (w 0x13fc59dcb170625 0x197a59ec11505ae 0x2d062138b3f8936 0x26760cf810f1339))) (q (q (w 0xc9c4708b3911ed 0x2c0259cc1fb0642 0x854148865f0952 0x1c7a580c69703b2) (w 0x2d0e09d871f8dfa 0x17d402981b51601 0xb5c5924b019672 0x23dc18e88e11673)) (q (w 0x18c40fd894b1602 0x1a1c3494b018532 0x21ca580cb01168b 0x12a42de4b4781ba) (w 0x204c37a865f0f92 0x174c0da86170d62 0xc9c119823511b2 0x1a1c47786970d26)))))) (q (q (q (q (q (w 0x2d262a785f30bea 0x13cc5a5ca2d102d 0x175430b83f70d62 0x17cc34b8b4d8ba6) (w 0x13ba5a7c0e30a9e 0x2d4e35a8b518cca 0x1bdc37d88170f62 0x268c5aac75d0ec2)) (q (w 0x153c5a7890706ae 0xc9c53f8b4901c6 0x2d2634386930466 0x1ba637586e90001) (w 0x199c375c1df1699 0xd5c5aa82ef05ea 0x1eb42774b4f8a9e 0xbbc40b866d0dee))) (q (q (w 0x17423d6cb550d6a 0x1ac4279861707ee 0x1bdc37d88170f62 0x1bac178875d0ec2) (w 0x1a0a5abc0e305ae 0x148400285031536 0x1a4c2258485080e 0xbc40ef85d30baa)) (q (w 0x13bc3d886fb0ec2 0xfc433286670d2a 0x2d3c4838b5700a6 0x153c2f985ab0d0e) (w 0x2c0431880e30532 0x185c0ef85d8800b 0x1d7437582f09537 0x2bc435888170dee)))) (q (q (q (w 0x2bba37bc6970a9e 0x1d7626b84ef13fe 0x1ec427983f70ded 0x1bac17887610df6) (w 0x153c34b85f305ae 0x2c0431880e3000a 0xa5c14883de800b 0x1bde4c5813a8dd7)) (q (w 0x54356853f0191 0xbdc17d81f70d06 0x2c3a12bc25704aa 0xa44582453f8952) (w 0x14c356c1d9042a 0x185c1fb89928df7 0x85412b85d30baa 0x1eac40986ad11de))) (q (q (w 0x95e2a786af03b2 0x16f43d8c4a90cbd 0x8544838291036a 0x262e0ec88ef063a) (w 0x262a578c58b0b6d 0x1bd43e4854f0df6 0x1484281850704ae 0x2d24002842b0b56)) (q (w 0x17cc14c8b010c62 0xfc434380530bea 0x1ad2002c6870d26 0x19409c42578692) (w 0x24ec2268ace8df7 0x1ab42fa805303b2 0x2c042a78b49000a 0x18c42fa80530532))))) (q (q (q (q (w 0xcc23d8406800b 0x1ab627086aa8533 0x262e07183570f59 0x1872567c4730d61) (w 0x115c3cb86e50fde 0x2c1606584f29603 0x1d0a39ec9870e79 0x1bf43b747438dfa)) (q (w 0x261e10882588edf 0x1d8a524c0e31491 0x2b5c12646fd8dfa 0x2b5e06e813a8ec7) (w 0xd24568cad10d69 0x2d3e30b86b09693 0x199c5abcb5505dd 0x262c1ab80e316b3))) (q (q (w 0x1d263a4824c96b7 0x1ac25aec66b061d 0x1ea440884ef0cca 0x1e6e3cd845696bf) (w 0x9625b0c36904b1 0x1ad25b1c38106de 0x204c2758b658cca 0x197a409c6f50f56)) (q (w 0x174a5b3c1d9165e 0x8cc23382590c5e 0x1b6410a86a70d52 0x1a4c5968505052e) (w 0x18be02981d907e2 0x17d4343897512fe 0x29da4bac4210be6 0x187c2e94a778aa2)))) (q (q (q (w 0x1d6c40a871696d3 0x187c14c85d096d7 0x25d43498b6916ce 0x17d4029868707e2) (w 0xbc214cc41d0be6 0x1bd43ad87ab151e 0x25d606e88788eb7 0x26c25b6c0e305e1)) (q (w 0x2a2a5b7c10d075e 0x1a1c2fa8693046a 0x1e56400879496e3 0xb9a5a3c0e3168d) (w 0x199c51c40c5818a 0x1d9440e8aad16e7 0x6d42dd87c70dfe 0x2dd60cf8b6e903b))) (q (q (w 0x13ca40ec58b1039 0x1b125bbc6f50f56 0x1dec1e64b798c5a 0x2bd60cf8af496f7) (w 0x2df60358067105d 0x2dfe09d89890b79 0x13c25c0c62d0ba5 0xc525c1c5d507ee)) (q (w 0x1bfc3b28b85821a 0x6d40d48874970f 0xa442fa8a8a9713 0x2dc402981d9042a) (w 0x2e2e33386d096e3 0x2e3618a89ab0271 0x13aa5c7ca150e2d 0x1b8c0004b918a9a)))))))) (q (q (q (q (q (q (q (w 0x12a440e46e58dca 0x1ddc1e682a50cbe 0xe745c3839d036a 0x207614c85f503f6) (w 0x1a4c18e8b7511d9 0x207448282990d0e 0x20761d78b848533 0x18c40028b710531)) (q (w 0x1bd43d584ee8533 0x1bd64d387588c63 0x1c6c39fc8010e7d 0x43c286e28f57) (w 0x1e164e184fc8dc7 0x2dc626b8115137e 0x16da5c3c409133d 0x6a42db4b938aa2))) (q (q (w 0x2e5e59d84fc972b 0x1ee25ccc11505ae 0x18541a147b98b06 0x2e6e5c781348687) (w 0x2e3c2774b9d89de 0x73c0e98b6c973f 0x2ce659c89589743 0x1d945d1c10d0625)) (q (w 0x44409c4ba58dfe 0x1c664058718974f 0xe6c18a4ba98ef6 0x160c5918aee9757) (w 0x2eb60ef82289647 0x2cba5d7c6a10db5 0x135c5774b2f83b2 0x2ece1c883149763)))) (q (q (q (w 0x1484226805316cd 0x1a1c34985f50b56 0x6a45b742998532 0x2d9e5b582f0889b) (w 0x19625dac2d70625 0x1a1c3498b2f13d6 0x1abc14c85f500a6 0x2ee64e18138976f)) (q (w 0x25625ddc3a30795 0x1f1c2db4bbd8b0a 0x13f43368312977f 0x2f0e1d789d89783) (w 0x2f025e2c66d09f9 0x4e23dac7650f6a 0x2f1e1e78bc19752 0x2f2634b839d089d))) (q (q (w 0xf325e5c10d0271 0x144a44bcd8736 0x37c09d4005976e 0x1614c8004976f) (w 0x16ea14cca9d15f5 0x199c35a4bcf8b0a 0xa661ab829897a3 0x1d945e9c10d1755)) (q (w 0x29b417746ff8dfe 0x28142dd4a6d8e3a 0x288651085bc97ab 0x2f5e07485510eb9) (w 0x1d963b2881f0e71 0x27725ecc0810165 0xe6c57d4bdb875e 0x2f7e0908b9697bb))))) (q (q (q (q (w 0x2d5e1b180e916ad 0xbb25f0c0550889 0x14742134a25944a 0xd1c1a2868297c7) (w 0x12d43e685bc868f 0x1d9c5ee47cd8f9e 0xcee19d838a97bb 0x13f21c5c2b3079d)) (q (w 0x2f9e18b8be5962e 0x2f625b0c37516c1 0xcac3494bd985a2 0x7645f5c21517d3) (w 0x2fb600280530d0e 0x2cb437084a117c5 0x14745a04be387e2 0xa4402983f10a2a))) (q (q (w 0x162fa800517da 0x2faa5f6c51b12c9 0x7645f68be3052e 0x14e42134be380a6) (w 0xa5c59686e10942 0x2cbc1f881d9042a 0x2044551453980a6 0x4541ab87b5103e)) (q (w 0x217c4a688e511f6 0x2a8e26b8b988f6b 0x150441d898b1061 0x6440d885c90166) (w 0x2adc57d4b339666 0x2ade599885106ae 0xa642a081910b91 0x217449e88e31316)))) (q (q (q (w 0x2a8c46c498b956e 0x2ade42988f911ee 0x2adc2e986171315 0x126c25286e10722) (w 0x1ed428b84270942 0x2522252c3f10812 0x23b44ab8b9909ae 0x1a841a184a510d2)) (q (w 0x10240ec81fb0d2a 0x284c17744a580a6 0xf3451e83148f6b 0x128428b84269317) (w 0x8dc11984a50db2 0x14e453f8211064e 0x1a1c2f98005165e 0x2ade02983f10bea))) (q (q (w 0x217c4a68b3d11c9 0x129436c8579156e 0x14c597840903f6 0x8dc193821114fe) (w 0x17d400285390466 0x4d211bc6870be6 0x67407183151356 0x239447d893f021a)) (q (w 0x185431744a58b3e 0xe440fd84a50db2 0x143442f44a5965a 0x8dc21084a50c2b) (w 0x1a1c29c8a7f064e 0x1a4c00285f50be6 0x2a8c4a542378d0e 0x1296204850d12b2)))))) (q (q (q (q (q (w 0x854148850d1681 0x76425288ef14fe 0x21ac4b2851707e2 0x2f8c11b81fb00a6) (w 0x85634385f5000a 0x8de2ea84850ba5 0x129606e81a716e1 0xf3a29cc19d0271)) (q (w 0x2d5a2f9c35d034e 0x165451c45f58aba 0x2a8e5a586b48c5f 0x2ade1d7812117cd) (w 0x11fe32f847f0cb1 0xe74596c10d1719 0x2d063d5813a9667 0x1b525abc06b045d))) (q (q (w 0x13fa5ccc5e90cc6 0x2d825f1c40f0b2a 0x2fae1f083dd057a 0x3745f7c55d13a5) (w 0xf74316899497e3 0x2fce35083790d82 0xf741f182c71329 0x19ec13682fe858f)) (q (w 0x13ba5fac2710d82 0x15742774aa39546 0x1a1c2e785fc97ef 0x2fee579844697f3) (w 0x13ba5fec59512f9 0x20e25ffc99113fe 0x962600c06b00ca 0x4ca601c36b06f6)))) (q (q (q (w 0x70c1f14b9f973e 0x18d431b8a52980b 0x302633485ec980f 0x13f2605c78f0885) (w 0x135c20789d313fe 0x303e2ca898e981b 0x17b2608c2bf07c1 0x1ef433587cf0fc6)) (q (w 0x1ada3dec4fd17ce 0x20043f04c139696 0x305637a82f28fc3 0xf8260bc0fb060d) (w 0x10242fe4c198522 0x302427e4c1b83f6 0x3076265865e9813 0xc1a60fcabd1321))) (q (q (w 0x175a013c025004e 0x187c3604c218c2e 0x250426b894e9847 0x299e1498a66984b) (w 0x4842ca8c1f181d 0x3ec5fb8884983f 0xb845334c278196 0x30a61f18301060e)) (q (w 0xbfa615c6770db5 0x19fc1814c2d8cfe 0x30c614a86da985f 0x17e2378c6f10001) (w 0x1a3c2fe4c338d16 0x1a42234c358b9e 0xd241c883dc986f 0x30ee20787bc9873))))) (q (q (q (q (w 0x252c4ac893b09ae 0x27661d189d8987b 0x1e0261fca3b0da5 0x134405a47818f06) (w 0x310e2e086d89883 0x16543178abd09f5 0x1b6a623c697188b 0x202c3ef4c498686)) (q (w 0xdf41b682588fbf 0x312e0748bf69017 0x31361278255071d 0x2ffa627c5cf0bed) (w 0x1e0c3964bff89ae 0x2a96552898c8e5b 0x18ba628c6970d9d 0x191c1a14c538d2e))) (q (q (w 0x1b7262ac6e10dba 0x199c34a83110722 0xdd416483e298af 0x316e33b85d698b3) (w 0x183c3604c5d8d7e 0xf741808c290cf6 0x19c43704c2986f2 0x76c17346df8dbe)) (q (w 0x194e308865285cf 0x109a214c3f10851 0xfcc273442787e2 0x101e1f7840689cf) (w 0x7e210bc1d9042d 0x7644f141f983ae 0x3161a280c48dc3 0x26921a2c1d714cd)))) (q (q (q (w 0x181c30e49a581f6 0x186e303861a8c3b 0xffa106c1d10419 0xfa420c43ff87ce) (w 0x18f6304863c8833 0x173231dc6090c75 0x73c0f245cd8c16 0x79e0e781e683cb)) (q (w 0x2eaa4f1c10f17c5 0xe0c5fa4a678242 0x94e1298b1097c7 0x301a588c19d1665) (w 0x73c4dd4b338c12 0x1bbe37780009377 0x2373c6e70001 0x1c0402540018dda))) (q (q (w 0x1bb638680c28097 0x932061c70f0185 0x1d1c12647018e8a 0x9363a5824c8e1b) (w 0x115a387c79708ad 0x1e7c22b47458f3a 0x115e3d084568e8f 0x173223cc7a308f1)) (q (w 0x1f642e6474b8faa 0x1e763e985cc8f2f 0x19ba2e6c7d70b99 0x201c337479f900a) (w 0x1ca640f87288cdf 0x11e2376c8150dd9 0x20543cf4479902a 0x1c2e400870a8f3f))))))) (q (q (q (q (q (q (w 0x1c72025c8010095 0x1f3c395471d8f9e 0x1c9e3c187268e57 0x1c02061c7830185) (w 0x20343874701901a 0x1b9e40786e68e1f 0x1e72386c80f0e19 0x20243984783901e)) (q (w 0x1e2e404878a8e63 0x1d2a3cec8090fd1 0x1fec3c3474b9012 0x63fd80008f0f) (w 0x1d12126c7fb0499 0x1f143c447458ff6 0x1bbe3e286ee8f13 0x1c223a3c7c50e8d))) (q (q (w 0x1dd439147098eea 0x118623080148e47 0x521f9c3f30029 0x247c00a43ef87de) (w 0xf961f280148eeb 0x521f8c3f10029 0x116c00a43f587ea 0x1196232801488b7)) (q (w 0x523d0c8c50029 0x243c00a47a39216 0x1f3e47980148f8b 0x523e9c9270029) (w 0x244c00a47d59256 0x1f6648d80148faf 0x523f4c8570029 0x237400a47fb922e)))) (q (q (q (w 0x5641b80149003 0x119a009c01308cd 0x3c23340098012 0x3160ed80c4801f) (w 0xf92233c8b10ee9 0x7741fa43e59132 0x1dd60ea879687eb 0x1e0a2e6c1d50b99)) (q (w 0x7543a5478383aa 0x1e5e44687a08e97 0x1f123d0c89d0f45 0x22543e747a39142) (w 0x1f3e45c87d28f8b 0x1f5a3e9c8bd0fa9 0x22b43ec47d5914a 0x1f6642687e88faf))) (q (q (w 0x20023f4c8a90ff5 0x20b400a47fb9122 0x3c0098922802b 0xc42400c9710012) (w 0xc42402c39b0242 0x202641388078ede 0x174c17086230719 0x7bc61783070606)) (q (w 0x18842638656901b 0x166c2d0800e901f 0x7bc1718302902b 0x237c20788e6903f) (w 0x1b7414f83b6905b 0x1ba241bc6a1158e 0x13ec27f84df0822 0x164c2c7874690af))))) (q (q (q (q (w 0x22c616b88049133 0x273a462c63f1379 0x23761cd82d70f6a 0xf82479c9c91321) (w 0x2ad4115490b876a 0x244e31986ce921f 0x2b6149829d0159 0x245e26d84d915a9)) (q (w 0x4ec48dcb8f09e5 0x249e2a880dd123f 0x29a450a8a8f05dd 0x1b0c1388a629257) (w 0x2d643d642718d8e 0x7fc10287628f5b 0x26f635086dc92e3 0x2a1a531c1070dd1))) (q (q (w 0x36409d4a878afa 0x2a3e2bf85b681b3 0x8aa56ac0310201 0x115a5acc1d1039e) (w 0x281c2db4bf58a86 0x150c2be8a87180f 0x41c16f831098bf 0x318e2be85b698c3)) (q (w 0x1a344de4c658a86 0x31a601184f298cf 0x4d2547c543151d 0x31b60688c6b820a) (w 0x28544ea899709dd 0x31be2db87c90f8e 0x129c638c5a31001 0x31ce3468baf18ce)))) (q (q (q (w 0x13bc63ac66d0621 0x1c5c38a8a151352 0x1c4a63bc10d026a 0x151c63140018002) (w 0x1c4e10185ec8a8f 0x2400780130f89 0x31e6333830e98c7 0x1f4a63dc2010625)) (q (w 0x31f64bc8009001e 0x298a5d3c059174d 0x1ac09c4a638222 0x3206086831098ff) (w 0x1f1c3b789d5138d 0x153c2de49c78fa2 0x183435989729907 0x1dc41b24c858c0e))) (q (q (w 0x321e30686b086cb 0x1b3a644c69b0d69 0x13aa645c283050e 0x1b4a646c3eb07ce) (w 0x322a647c283050e 0x31e6141828118f2 0xadc648c7010ea1 0x12dc38787a49927)) (q (w 0xb741d3830e896f 0xade13f82b68f4b 0x764308829b15b5 0x325e33585ec992b) (w 0x326614182810629 0x8b2643c607190d 0x1ae264dc1d1039e 0xd3c6444c9d84be)))))) (q (q (q (q (q (w 0x600080f0993f 0x4ea078c0470bd9 0x17a2650c05f01c2 0x329624a8ca38932) (w 0x329e1bc8377110d 0x1d52078c04501e1 0xe441874ca98dd2 0x32b631f865e9957)) (q (w 0x8b2657c1550315 0x3342b04cb180d6 0x1d1437487c301a2 0x182436640cd8f36) (w 0x10742fb4cb38c1a 0x133c22a441d8c7e 0x32de0358444996b 0x161c2dd84930d99))) (q (q (w 0x32ee1cb83ca9973 0x4ea65ec03307dd 0xe541e54cbf80d6 0xa146574cc1869e) (w 0x330e25a8446995f 0x8b2662c0cb0609 0x3042774cc7803e 0x187435840c181a2)) (q (w 0x32761318c9c9993 0x8c2665c21d0625 0x32e2118c13b0f56 0x75c65e4ccd8cc6) (w 0x318e4808c62997b 0x1b42667c7f90c75 0xb4c4234cd18b0e 0x33561cf83cc99a7)))) (q (q (q (w 0x2b1a66bc69f0d9d 0x189c51b4cd98c8a 0x264a1c1c38319b7 0x18ea66ec46b08de) (w 0x185c3304cdf8ffe 0xd3c65d4ce18d62 0xa9c156874c9977 0x2400787d499c7)) (q (w 0x8ba4a9c9530026 0x2c8255ac3cd156a 0x1e041e54ce58692 0x33a610285ec99cf) (w 0xf2a675c4d909d5 0x4ea676c7190ef6 0x27543694cef9752 0x30fe61f83cc99e3))) (q (q (w 0x33ce2b785671001 0x63267ac6a50d89 0x2dcc1884cf78e56 0x31525b9c9a913aa) (w 0x26546244cf9932a 0x1b42624c2c9057e 0x80c1164cfb93aa 0x312431f847e99fb)) (q (w 0x18cc3664cff8c7e 0x340e05080b29a03 0x341609c89ab1039 0x17f42fb829b04b1) (w 0x1b0c31386770d4a 0x12a42da4d078d8e 0x34160868d049a13 0xd24685c39107b5))))) (q (q (q (q (w 0x12f426288009a1b 0x344656489b29a1f 0x2acc5904d13903a 0x345635286c09567) (w 0x1b02603cc071319 0x345e12c8adb0c4e 0x2e9c6368ca10dd1 0x346e34b8ae69a33)) (q (w 0x17e268ec00f1979 0x347e31f86d90cee 0x1436c86770bed 0x1f9268fcd1f0c7e) (w 0xd742274d218ede 0x28041e5444f8aae 0x161c2be87469403 0x161c2be879a9a47))) (q (q (w 0x349e2a0891e9a4b 0x34a62a880dd18dd 0x25e64bc801318f9 0x1ea263eccf10f8d) (w 0x209c3694cf19006 0x2cb61cd8b2c9a57 0x4c2696c38514d5 0x4e2098c76d0e3a)) (q (w 0x16da3d5c22f0f56 0x12cc2de4d2f8a9e 0xb2415f82589a63 0x76c0eb82fe9a67) (w 0x2e965d287149a6b 0x14221c1c3831329 0xf8a69bc1030812 0x26a41884d3985a6)))) (q (q (q (w 0xe745b94d3b8eee 0x17dc14d8b0896e7 0x1c645bd4b098bfa 0x1cf639e822e96f7) (w 0x13ba69ec3490d71 0x34fe2db8a17942e 0x1b326a0c0dd0c61 0x1b32503c5b7140e)) (q (w 0x16bc3584d438d2e 0x351e04a81789a8b 0x30fa6a4c6470db5 0x330a6a5c58b0746) (w 0x3745fb4cc380ce 0x4d41a48cc49a9b 0x10d409c4cc58796 0x328e2068ca29a9f))) (q (q (w 0xc426a8cc8d1219 0x35560868d538736 0x1fca652cca50b75 0x355e30e83ff0f12) (w 0x3566086839b0319 0x8fa648cc910569 0x8241874d5b8dc2 0x82c1894d5d8732)) (q (w 0x1d243778a631abf 0x123c2f44d618e9a 0xf3a652cca50926 0x16242dd4d638562) (w 0x1076346841c9acb 0x17e26b3c6330bd5 0x1b2410ac5f7042a 0xd5c3594d698d0a))))))))) (q (q (q (q (q (q (q (q (w 0x15dc22e85749ad7 0x6cc25a85ba8aeb 0x2e4e0d78b928aef 0x2ca6b6c79f1041) (w 0x9541dd4d6f8136 0x15e427c43b98772 0x35c633286b68777 0x35ce58a88250d9d)) (q (w 0x35d6345863f1891 0x13ea6bbc6210cc1 0x281427d4d798cca 0x2b944104d7b8b6e) (w 0xd8c6bec98d0d2e 0x102c3cd4d7f8aae 0x360e2c28d7a9b03 0xde46c2c61f146d))) (q (q (w 0x31644ca83dc9b0f 0x362e09089909b13 0x363657386651af5 0x11526c7cc2f0ba9) (w 0x26dc35c4d918952 0x364e33985d4936f 0x365631181f30ba5 0x2ffa6cbc12117fd)) (q (w 0x142fc4d9981d2 0x68c5e740058bee 0x366e2e785d2979f 0x1ee26cec9a709f5) (w 0x173c2e84d9f881e 0xfdc6d1c6171b43 0x26d440986b91b4b 0x1f1c3328d9c9b4f)))) (q (q (q (w 0x16da6cec5bb1606 0x173c0024aff95fe 0x45427d4da98d0e 0x36b650885e89b57) (w 0x27b630f89ed0d25 0x26f26d7ca110bd9 0xa5436f4db18d0a 0x36d626586609b67)) (q (w 0x35ea6dbc5791321 0x36e62a2857b09ba 0xd6c64ecc9d079d 0x14a429684ee9b77) (w 0x7440e9830e8a5b 0x36fe08a84fc9b7b 0x1a0a6e0c3191489 0xb5c1774dc38b9e))) (q (q (w 0x249e0d489269b8b 0x13aa48dc91b0269 0x1c7c09a4dc7942a 0x32362a78c8c9b93) (w 0x4d26e5c0db0269 0x1ac4614dcd836a 0x2dc26e7c3210272 0x15442794dd181ba)) (q (w 0xe744e44dd381ba 0xfa46df4dd58b06 0x160c5c94dd787d6 0x376653782ee9727) (w 0x35ea6edc6470dbd 0x4846eec5850332 0x37860868dca9bbf 0x172212bc2570609))))) (q (q (q (q (w 0x7dc1824de389a2 0x106e20d85f69bcb 0xc1a6f3c68b0c96 0x37ae18f8de983de) (w 0x37b6345863f0db1 0x1b7a6f7c6a11381 0x37ce3228df18b42 0x7e26fac0e905dd)) (q (w 0xdfc3634df784ee 0x2a626fdc61f1bf3 0xfa43894dfd859e 0xdfc3614dff87da) (w 0x7bc18c83069c03 0x1a841be86c09c07 0x1a845484e058c5a 0x201e40387be9c0f))) (q (q (w 0x3792704c54113f9 0x2ec26f2c38501fe 0x13ac48887a9134e 0xf9c1f583e90a2a) (w 0x38363b788049c17 0xfb41f586951005 0x267c4e181349c1f 0x271c2db4e1181b6)) (q (w 0x384e0da839b021a 0xbba70ac3230601 0xc0270bc8030eb2 0xb5c6404e19863a) (w 0x386e3b789ce9903 0x38763bc8a151ba5 0x236c1c284a510ed 0x375c3df86fd1346)))) (q (q (q (w 0x37fa252c34907d2 0x34ec1e54dff8c02 0x16da70fc3571a77 0xacc1e64e21833e) (w 0x38965f488c29c47 0x2b7a713c7950885 0xf826b6c6971ada 0xb5c3cf4e298722)) (q (w 0x32061d78c809c57 0x19ba716c1c30b91 0x1a5c1f683eb05ae 0x2c361cd8b0c9c5f) (w 0x23c4718c3571345 0x1a4c53f832711b6 0x37fc46187b30dfa 0x38ce64687a90fb6))) (q (q (w 0x62471ac72b0ed9 0x38de0868d550736 0x236a71cc2d1047d 0x101c2ea4e3b94fe) (w 0x1e3c6df4e3d95f2 0x13c271fc4430f1f 0x39061f383eb01c6 0xc746e7819d11e1)) (q (w 0x36fc3df871f022a 0x145c48483e907d6 0x36a26e7c6870d26 0x146c48a8e438c7e) (w 0x391e0f783029c8b 0x32c724c6930cea 0xc841f383eb09e2 0x1eec3f08dff1186)))))) (q (q (q (q (q (w 0x1edc50a8e4111b6 0x146c42a890d1bae 0x174a725c5171212 0x393e3608e4d85f2) (w 0x2ab2728c0670271 0x80c3fb4e538ede 0x395e168865e9cab 0xbba72cc58315bd)) (q (w 0x19541ef4e5b86c6 0x397e32286de9cbb 0x39860c48e350621 0xf2a72dc2d71cb5) (w 0x39961cd8e63833a 0x399e30f85410d7d 0x77c707875905d9 0x187c1a485d30d7e))) (q (q (w 0x3722707c2d7149a 0xa5c1f04dc9821a 0x3452734c2bb047a 0xa4c32e4d158c3e) (w 0x39b62e785d49cd7 0x13c2737c10d0269 0xf9c1f58e719bb2 0x127424f86de9ce7)) (q (w 0x39de1d783109ceb 0x246273cc3551519 0xe741884e7b9bfe 0x39fe08a8e7d85ae) (w 0x24626e1c6871b85 0x390446d8e4b1b9e 0xfac6df87b7142a 0x2154286891107d2)))) (q (q (q (w 0x373e490890d0a36 0x375a725c35705d9 0x243442a8c8d13fe 0x34ae3b78d2a93ff) (w 0x344a740ca090da5 0x160c6b64e838406 0x373c48a83ed07d6 0x14744ff4d6d85ae)) (q (w 0x14444888dcf122a 0x19d4348830093ff 0x37546c289289d0b 0x243408a8dd7094a) (w 0x27fc492851d10aa 0x14444888dcf122a 0x243472088da894b 0x12944788693063a))) (q (q (w 0x24446eb87b7142a 0x32c2764e878a22 0x296c1bb8e190a82 0x39046e988db10ee) (w 0x3a1c3388675121a 0x1edc50a89ff124a 0x373c48a83e71bae 0x129447885111222)) (q (w 0x129428e8854894b 0x39143ed8e7a894b 0x35b464689290f52 0x244448684a51212) (w 0x23c46e789150a2a 0x13b619188db0652 0x37fc4948e451231 0xfa44d387db15de))))) (q (q (q (q (w 0x2444252890907d6 0x27fe6e789150a2a 0x150435f86771c1d 0x187c4ff87a91aa2) (w 0xc8c46d84ed124a 0x382a276ce250d26 0x323449289ed0a82 0x24a457787b7142a)) (q (w 0x243427686850d22 0xfac1f485151222 0x2d2276cdcf122a 0x1482348c4c9012a) (w 0x129427689ff89ea 0x2e3c09b4d519b9e 0x1a4a6b6c0e31c82 0x308c4924dd7863a))) (q (q (w 0xd244018e2f0d2a 0x390473987a914f2 0xfb41f582d701c6 0x383e1c28a4c9c17) (w 0x38962a0854f124a 0xd241c28ab31249 0x27544898da89567 0x1a5c71987a91232)) (q (w 0x24242768855191a 0x1a246e78915094a 0x101a489cd511222 0x19dc33d85d11bca) (w 0x249430f8d2d1846 0x6d47128ab31226 0x236c6eb88f1073a 0x249c43b86891c16)))) (q (q (q (w 0xf9c6a88911121a 0x21540358dcf122a 0x244e252890909da 0x2ace35083851845) (w 0x1f6c6ff8e431231 0x2acc4928c8d0f52 0x24541f3892710ee 0x13b442a806b1b9e)) (q (w 0x35b248cc4a51212 0x24a448c88db021a 0x2424035890d1226 0x244e2768855094a) (w 0xf8a48cce411c75 0x6440da88f1064e 0x268c07183490276 0xb443d986fd0e3e))) (q (q (w 0x1e5422084b5106a 0x1a2448689190f5e 0x13b442a8d511222 0x129448483e907ce) (w 0x244c4618dcf122a 0x1a2448988c31c76 0x2942494cd511222 0x20d416880550642)) (q (w 0x2f4c4784a5180ce 0x91411f832703f6 0x294446d8a4903be 0x154033883505a2) (w 0x1ecc3b786fd1252 0x244c461890d1232 0x21546a889110d12 0x1296252890909da))))))) (q (q (q (q (q (q (w 0x197a276c3491845 0x127c32c4835897a 0x225c64848558cc2 0x192432c4897923a) (w 0x244e0d783ca921b 0x16da48cc6450cbd 0x3ec701491d8b0a 0x1294490492986ee)) (q (w 0x29460d183ca894b 0x32362ea8df70ba1 0xc0a648c59509f1 0x33626a8c1ef01ea) (w 0x9d40fc4cd98b42 0x10762e7841c84eb 0x26fa6b6c1151455 0x27341894dcf81c6))) (q (q (w 0x2400987a29bcb 0x5c24a2c945001e 0x1d8a6fbc56b012a 0x357418983930172) (w 0xb8417f4763861e 0xae451f4dff83de 0x84415d8242947f 0x382e34585f69c07)) (q (w 0x389623b852908ad 0x38be31f868b0bfd 0x1afc52686a5160d 0xa6c01984070906) (w 0x187c2fb85d10ba6 0x1a1c28b85cf17f2 0x153c34b89b8960f 0x38ce01981f89373)))) (q (q (q (w 0x38ee2e985d104e6 0x187c52686bf0cee 0x39161c288749c83 0x39ce12282910481) (w 0x281e2a78697140d 0x39ee12c8afd19e9 0x3a1e06b80eb0de1 0x1f62744c54f1025)) (q (w 0x2194004800f0026 0x4544e6831090cb 0x962745c9a71352 0x1b0c35f82790672) (w 0x372e0c98dca9d1b 0x9601780250475 0x2a8634b83631541 0x1ae2747c3610d69))) (q (q (w 0x29a41b082ed04ce 0x160c5494267936a 0x103c3fb4e91873a 0x1a1434388bb1156) (w 0x135c6df47f783a2 0x1db4425889f162a 0x229c556840f0a36 0x1a1c3fb88bb1156)) (q (w 0x3a4e0e981d10d0a 0x392e0e781d31c95 0x1db474acb151321 0x3a664e781211d2f) (w 0x135c2c18e950cdd 0x35ea74ac1d503a6 0x16140d184d70a9e 0x155c1ae8ae69d37))))) (q (q (q (q (w 0x33b667681349d3b 0x3a7e035840f1339 0x744750c40f0bd9 0x7446584ea383aa) (w 0x67c09a4cb1839e 0x28be51784fa9d4b 0x28da753c0650275 0x187c6cd4ea98c4a)) (q (w 0x1dac3f085ea9d57 0x3abe28d88b29d5b 0x135c1c8840f17cd 0x45444f83dd1136) (w 0x228c45585c50a2e 0x19c4344868714b6 0x7441bc8dd7063a 0x22cc757884b03a6))) (q (q (w 0x3a4e749889a9d63 0x143434988a30a2e 0x15a40fb84069d67 0x293430f85d30ba2) (w 0x226c30088ab0b9e 0x224c75983211116 0x308a75ac8b31d62 0x145c75a4eb78ce2)) (q (w 0x145c4594eb59166 0x180475588aa9d73 0x3ad417c8eb91136 0x224c75983211116) (w 0x2b5a75ac8b31d62 0x2a44436889f034e 0x1c7455688bb0d42 0x8b439c87411352)))) (q (q (q (w 0x3ad40e781d303a2 0x212c75983211116 0x22cc75888931d5e 0x1ac28b889a95af) (w 0x3acc190888b15ae 0x3abc4258eb11126 0x4541894ad79166 0x3ac659d84fa9d5f)) (q (w 0x2da259dcb3b1321 0x3ace53f867303de 0x1f8c58a8bb1113d 0x1f8e300840f1d46) (w 0x212c44f81151675 0x160c3f1889b0a3a 0x1a1c45d88a31156 0x74434986850d12))) (q (q (w 0x16144c847e383a6 0x3ad60f98b809677 0x144444d806b1659 0x224c0da81d11146) (w 0x1f8c191884b063a 0x2b5c4538eb31116 0x2c5459d889e9d73 0x3ae408a83130eda)) (q (w 0x7443f183231096 0x222c56b88a703a6 0xde461147e39d66 0x3ae63458bae95af) (w 0x1f8c4594ebb8c7e 0x3af61c88dbc8fc7 0x22ec31985790dbd 0x2ab42f58d2f0722)))))) (q (q (q (q (q (w 0x26a43ed8a1f1b7a 0x1ac64d87390e82 0x744288889b113e 0xc8444581d503a6) (w 0x229c0da87e3116e 0x212c18e88930a1a 0x144444d47418646 0xc8444587410c02)) (q (w 0x326e56486ce8e83 0x74434b8aad073a 0x3afe3f188b703a6 0x18cc75f863f1175) (w 0x229c3a088ab1b52 0x1d0618e88930a1a 0x1a4a75fc485080d 0x1d063a08ec18d12))) (q (q (w 0x2d32761c7db0bd5 0x1edc6df4ec58196 0x1a5c26b879f1d8f 0x212c34288bb113e) (w 0x7540e9851b0d26 0x226c20787e3116e 0x228c5a288ab0a2e 0x71c1f04ec98e82)) (q (w 0x74c26b879e9d97 0x1a5c44f8ecd83aa 0xc4c3b387e3116e 0x228c191884b022a) (w 0x74c0e88ec90e82 0x1b6431f88aa9d9f 0x15e46df8695081e 0x264444d84d71d9a)))) (q (q (q (w 0x22ec3428517113e 0x1db458a87671d9e 0xc8c42581150626 0x74476487411146) (w 0x7445664ec983a6 0x7447574ecf83a6 0x160c3664eaf83a6 0x1546c84ed18d2e)) (q (w 0x13ac09c85bd07ee 0x285438e8a1f0812 0x6d43b3876d172e 0x74c0e881151d5e) (w 0x212c44f854f09ae 0x228c3f188b70a3a 0x364676488a70e82 0x212c34b81151d29))) (q (q (w 0x1a1428e889f1176 0x3644449831d0d26 0x1d0445187e3116e 0x14826c8cec9114e) (w 0x1edc5984e958252 0x160c207889f1d9a 0x1a1c45d88ab0d2e 0x22dc18e86930d0a)) (q (w 0x229c6c8889b0fc6 0x3b4e3a088a31d92 0x1a1c45d8d9f1155 0x1d0445186930d0a) (w 0x3b4c4498d911136 0x1f8c45b8ec9114e 0x222a3f1c323113e 0x1c7409c806b14fe))))) (q (q (q (q (w 0x3abc0da876d0fee 0x224c3f1884b022a 0x229c6c8889b1da6 0x1d063a088a31d92) (w 0x1b723f1c54f13a5 0x1d0445947f78d16 0x364625a85bc8e83 0x37fa6cfc1030a11)) (q (w 0x3042764c31906d2 0x362462c8b61132a 0x316625184269823 0xc9c3494d898bf2) (w 0x24760cf891c9da7 0x35a241ac6451069 0xca43494ed58c7e 0x223c72588931daf))) (q (q (w 0x1a143b38a690e82 0x3b3445986971176 0x392e44f8ecf0ece 0x73c5248a131d5d) (w 0x227c757c741111e 0xf72725ce4b1096 0x103c55b4ecd8376 0x22ac28e889b1d9f)) (q (w 0x1a4c34286871176 0x22cc26b81d303a2 0x212c1948eaf1096 0xbb276cc8b31d5e) (w 0x1bf46de8b590782 0x3a8c3f2876f0e86 0x223c0e781d30c02 0x3aec45d4b598e82)))) (q (q (q (w 0x7446de8b1b0722 0xbb26dec741111e 0x36f43b38a6909da 0x1d0444781cf03a6) (w 0x22ec3b38b1a9b7b 0x74434a86a10f3e 0x1d0444781d503a6 0x2d646de88aa83a7)) (q (w 0x135c76c889303a6 0x226a0e9ce4b116e 0x212c45981d30a3a 0x22cc195888b1d5e) (w 0x3a4a0e9ceaf1096 0x212c0e986930a3a 0x3b6444988b31d5e 0x7562b686c283a7))) (q (q (w 0x202a0e9c1d3113d 0x1a743cf48b78c8e 0x158623685609177 0x13ba5acc3f71b41) (w 0x1bfc3ac4dbd94de 0x74428a884b1742 0x74c4518741111e 0x1a2476946ff913e)) (q (w 0x224c0e988a31743 0x3b044514e4b8dfe 0x3af41ef4e9383a6 0x21b46d486431806) (w 0x6440d482a51156 0x32c409d82290c02 0x1444453889b00d6 0x22bc0e681d10a1a)))))))) (q (q (q (q (q (q (q (w 0x392c44581d31146 0x1cfc3ac89a901c6 0x29243b0871d0ebe 0x224c194884b039e) (w 0x3a4c3a0888f0dfe 0x1de473241cd913e 0x7462a787ac839f 0x1964330849f0ca5)) (q (w 0x1bfe019840683a7 0x1b1c2e985d10ade 0x189426386608e83 0x212e1c88c668ebf) (w 0x29aa436c37f1845 0x734459488b86fe 0x17361f685cc839b 0x1dd23a5c3ed0e95))) (q (q (w 0xfb43c1477587da 0x1e0e3428dd687db 0x347a447c68b0d25 0x1a1c00248938d16) (w 0x226e34286dc800b 0x389244fc1c11bed 0xc7c6a848a38c0e 0x22ae0ce8d58914f)) (q (w 0x33fa227c1af089d 0x68c6a548af8d16 0x32c60ce8e369167 0x367267fc1a91a51) (w 0x19cc2ff4d1f8b06 0xb8c45345fb8bf6 0x229e22f88ae8bff 0x210a457c55919b9)))) (q (q (q (w 0x248a66ec8d30106 0x5d2694c8d300f2 0x13aa6a5c483090e 0x17448b8e8717ea) (w 0x10fc22184b10956 0x115a5fac1cd01d6 0x383a6a8c5430a9a 0x4c68e4d598ada)) (q (w 0x300456988589a3b 0x36763ba880295a7 0x1b8a6fbcbfb09d5 0x29bc17a46e3839a) (w 0x1b042a0834909de 0x4545ff4a6f8d7e 0x20ca71bc8531c4b 0x19240d9865f0582))) (q (q (w 0x189c25e8259026a 0x1a8c35286c718c6 0x21d45308d2d070a 0x225471b85410aa2) (w 0x26443df871f1202 0x45428b88fb0b0a 0x144447c851d10a6 0x19040024e4b91ee)) (q (w 0x80c2b388fd18c6 0x19ec33f831314c2 0x2982749cd2d05aa 0x38da751c6a30ace) (w 0x23e406580fb0b0a 0xe1434986891d0a 0x308c33b85d29c6f 0xe1417d8e858c3e))))) (q (q (q (q (w 0x15b447d88f71c6e 0x1d02757ce0f0a82 0x187c61186770a22 0x195a75ec38511f2) (w 0x1d043248ed988a2 0x7cc33b82590ba2 0xe1430f8d151846 0x1efc3b78e93060a)) (q (w 0x3af42c281151322 0xe1448088951d5e 0xc8c42983211182 0x23ec47b85411c6e) (w 0x34b46318e0f0ada 0x121436347419d46 0x26a44d38de49c6f 0x4dc4e18dbe9bcb))) (q (q (w 0x3abe0358e93881e 0x392c47a4ebd822a 0x1d0443a80dd1d7a 0x23dc26b8eb31182) (w 0x10245834edb90a6 0x4dc38a89a71b7e 0x392c29088f500d6 0x135c08a8edb11fa)) (q (w 0x374480889509ea 0x214c3a0887511ee 0x308a480ceb31182 0x17442ec867705f2) (w 0x187c035892707ee 0x1a4c47d8e4b11ea 0x240447c86890a1a 0x23dc06e8eb31182)))) (q (q (q (w 0x1d063a0887510a6 0x174c480c4830dfd 0x187c4f685d1160f 0x19cc759c51d1c97) (w 0x1d041918edb8d26 0x172426585248e83 0x4d44e189909dbb 0x3b7e08a8c0c9387)) (q (w 0x19b435a8b4b17ed 0x225c6544b4b8cce 0x17aa44bc1cd056a 0x103c2f44b5d96ba) (w 0x32a608a81368bd3 0x13f2770c10909f5 0x13842844ee3881e 0x15242754ee58d1a))) (q (q (w 0x73437886e308ae 0x46c16f83129dcf 0x156456784ea9dd3 0x3b2775c9b5142a) (w 0x3b60e686e50e22 0x2ef20f3c25d03cd 0x12d45874bbd8b16 0x3bbe32685fa9ddb)) (q (w 0x20aa502ca0509fd 0x3b2778c1990342 0x3bce08a811b0246 0x3bd6263856b0b91) (w 0x358a77bc35b0d69 0x48418a4d638362 0x163c27d4ef9875e 0x1e3420c4efb821e)))))) (q (q (q (q (q (w 0x3bf616c89a08f1b 0x16da77fc10f0a71 0x2cca780c5bb08da 0x7344b84b33839a) (w 0x1b960e686e492e3 0x245a373c1cd0dcd 0x7343784917839a 0x1ba60e686e88de3)) (q (w 0x1d32377c1cd0ddd 0x7343a7474d839a 0x1d260e687488e9f 0x1c32380c1cd0e01) (w 0x734126470d839a 0x215e0e68856849b 0x338a529c1cd14a5 0x7346494ce3839a))) (q (q (w 0x34660e68d189927 0x2066c1cd0199 0x7345314001839a 0x35860e68d6094c7) (w 0x3a1a3b1c1cd0ec5 0x14c42d341cd839a 0x3c0e25486609d0f 0x398a782c4ab14a5)) (q (w 0x145442d4e638746 0x3e44914f07927a 0x68c54640f381e6 0x3c261d1858b1716) (w 0x1cde37787370419 0x3c2e2b087450f85 0x6240c580410de1 0x34e072815f01a6)))) (q (q (q (w 0x5540c480410315 0x34c2b080d7039a 0x115c38787230f82 0x16dc2dd8f010926) (w 0x287c3bb87290c12 0x1bbc3a640418efe 0x12dc1588a5281a7 0xf2c252804081cb)) (q (w 0x2a1c368869f1e12 0xe8c36981a3131a 0x38c54640418b16 0x24e425a884482bf) (w 0x124e33585f08563 0x13c42b0c1cd08ad 0x339e67388268be3 0x1060d183a30082))) (q (q (w 0x3c2613b826d0cb5 0x1c4786c6e50e05 0x3c4637787329e1f 0x1c846574f1383ca) (w 0x32be37786e90e9a 0x25b278ac685158d 0x270a78bc6850d0e 0x3c6e06e8f19822a)) (q (w 0x4c004800f0fd1 0x131432b495f92be 0x1bc422b4f1d8c4a 0x15bc2b388649e3f) (w 0xf3c1c98ce29e43 0xb8c3ec4f238796 0x3012792c2ff004e 0x6fc1ef4c059806))))) (q (q (q (q (w 0xeb464d8afa9e4f 0x198264dc2090c6e 0x120c71b4f298c3e 0x1b1c35185729c6f) (w 0x22dc5d74f2b8d82 0x308633f8c20916f 0x21ea796c67b0d7d 0x5e2797c0e301b6)) (q (w 0x261a798c27b04f2 0x3cce2fd898783b2 0xbb4177801f1e25 0x3cd60ce8f189e27) (w 0x3cde12782550711 0x1e6a79cc0b901d9 0x18ea79dc5810af6 0x28f44c04287850e))) (q (q (w 0x37d61aa8df49e7b 0x2aea79fc3f91e3d 0x4541884f418a9e 0x16546d54f4385ae) (w 0x174437f85d29b57 0x117e309860f08be 0x17da7a2c04f084d 0x10627a3c5f900a6)) (q (w 0x1ef220cc79b0f16 0x1504606478b8242 0x3d2e1018afa9e93 0x66c09d4f4d8ede) (w 0x2e161018b849e9f 0x117a7a8c2031719 0x18442e8865708a2 0x4e222fc6130c1e)))) (q (q (q (w 0x38c09b460f8336 0x184e38f81368c23 0x1b6a2f4c66b0bd1 0x28444c14f538d0a) (w 0x3d5e38e8dca9eab 0x37927acc68b0db5 0x45427f4f5b822a 0x1e36378878c9ebb)) (q (w 0x36fa7afc031080d 0x17427b0c3130cda 0x13ea7b1c5d31c66 0xd241824f658236) (w 0x13ac0108ef29ecf 0x160c6ea84fe9ed3 0x3db663a8dbe9ed7 0x3cd27b7c2e305fd))) (q (q (w 0xd4c3a74f7181c6 0xb6c4b84f738696 0x153c5ad4f7585b2 0x3de63748d249eef) (w 0x3dee0da806b1569 0x3022786cf0d00dd 0xf32604c4170246 0x15243584f7d836a)) (q (w 0x1ac77f4f7f8d32 0x3e0e101830e9f03 0x266a64bcc97061d 0x3d0a7c2c19d021e) (w 0x20243694a9d953a 0x4541ce8dd5139a 0xd5c0204f878b06 0x27342f38aca9f13))))))) (q (q (q (q (q (q (w 0x3e1c2c18dd51ed6 0x281a565c115073a 0x38c4954f878b16 0x3e3616a830e9f17) (w 0x3e3e1e68ba91dfd 0x2724404c9cd1011 0xe7408a8adf1f23 0x3e561c88b849f27)) (q (w 0x3d727cbca630e91 0xb741874f5d8b06 0x161c31a86cc9f33 0x3e7638087ee9f37) (w 0x338a4b8c9710bd9 0x338c1e74f9f8dde 0x16c37387529f43 0x1d3a7d1c2b500c2))) (q (q (w 0x34643a44fa58516 0xcbe174832e9f4f 0x3ea63a482010dd1 0x42608481130de1) (w 0x3eae34d83510d65 0x2e527d6c54d14a5 0x15342de4b958aae 0xfc01e8f609f5f)) (q (w 0x13342924f61822a 0x1c3439a4fb18b92 0x124424a843e9f67 0x3ece7d9820c9f6b) (w 0x3ede1d083970e99 0x8327dcc4d71dd5 0x7ec750420d8e6a 0x37e62b68df88e6b)))) (q (q (q (w 0x19725d5c2031755 0x198c2f54ea189a2 0x4844e688049f77 0x154c6984fbd8b0a) (w 0x3ef64d38fbc9a63 0x37927dfc1230dd1 0x82c6044fc18242 0x29463c08a509813)) (q (w 0xf2457d821b05d9 0x3f0e3c0876f0dfa 0x2fd427484390b65 0x388e0db8e2297eb) (w 0x28546fa866d1639 0x3ac3744fc58dfa 0x16408981369f8f 0x25ac703896c9f93))) (q (q (w 0x157a703c95b1102 0x3223a2c7450f86 0xde47224fcb81ee 0x3f3602c81369c8b) (w 0x1b147e7c6950d99 0x1a6e34d86b29fa3 0x22227e9c39d0d9d 0x29344e083850d42)) (q (w 0xf2c19a81869fab 0xa9c671809f072a 0x8b40f3822e813f 0x6c2188b189faf) (w 0x14b427e8137092a 0x13bc27884711322 0x3f66087843189ae 0x9361b3824d0ee5))))) (q (q (q (q (w 0x115a3b9c0130ff5 0x16342c886971f72 0x133400480969fb7 0x18ac35185250976) (w 0x1b0c2e4817904f6 0x70c2b68df906fe 0x3c3b9409788be 0xc2c40144bb8012)) (q (w 0x23b46f788ee8617 0x1a6e1a7869a899b 0x1dce1fd840b1e3d 0x200a7eec37907c5) (w 0x361c4354fdf866e 0x38026c3c85110d2 0x646634e018d42 0x18343058802998f))) (q (q (w 0x3f8e15487489fc3 0x3f7618d81c71fb9 0x3f960f0835305e9 0x26ea7f3c69d08ad) (w 0x1dd27f4c2d703c2 0x97c1154feb8de2 0x3fb61ce830d06ce 0x3fbe31f85cf1c15)) (q (w 0x1c3c3c3840b07fd 0x11c42af87c10f86 0x15642a4879a8abf 0xabe1578fe28e1f) (w 0x1d223c3c61f0bb1 0x1b8a3e0c395073e 0x1f0e27784f108e2 0x2134434880b13f9)))) (q (q (q (w 0x11ac2d94fe388be 0x21b44394ff18dc6 0x3fd618d83069fe7 0x1dce1fc84110ee5) (w 0x115c27e811f0399 0x35c26b83f90ee6 0x3fe62c289629fef 0x13f213ac02b04e9)) (q (w 0xd7c17a4ffb823e 0x1b2c6ce4ffd83c2 0x367618983110406 0x17e27ffc63f1eb1) (w 0x400634585cf0c7e 0x3fea2f7c2030bdd 0x336425d4ffb8822 0x23bc26685630ad2))) (q (q (w 0x174225dc45f11ca 0x18cc2f744cd8cee 0x1a2c3268ac699b3 0x23bc80088e6a007) (w 0x80c800896aa00b 0x32ac36f500783f6 0x17bc2f686330cd6 0x27a46d04cab8406)) (q (w 0x117c4ca500991ce 0x96622f8258932b 0x2d8a57ec45f15f9 0x117c5b04b6388be) (w 0x300e22f8c0296c3 0xd125f9c45f17e5 0x117c405434588be 0x2b6e22f8ada9017)))))) (q (q (q (q (q (w 0x225f5c45f17d5 0x117c163400988be 0x9c622f8270858f 0x4a007c45f001d) (w 0x117c40a401388be 0x341e22f8d06902b 0x345a624c45f1891 0x117c67c4d1788be)) (q (w 0x34ce22f8d3299f3 0xe0a608c45f1821 0x117c6ba438388be 0x3a3622f8e8c9aeb) (w 0x39ea51fc45f147d 0x117c68e4e7b88be 0x301622f8c049a3b 0x261a799c45f1e65))) (q (q (w 0x117c45b498788be 0x8843d282ae88bf 0x88625286e91e1a 0x3f7a157c1ad0b79) (w 0x71c43f47a585ba 0x243fd48b78376 0x3f7e1cc874c9e1b 0x294a1b2c70106c9)) (q (w 0x3c3eb500b874a 0x30a806c0090026 0x102427e500f829e 0x404e1ba8994a023) (w 0xf7280ac3e107c6 0xae41618b61132a 0x308435c5015a02a 0x363a610c3490606)))) (q (q (q (w 0x188c4ca4d8f83de 0x4c0078f0ca02f 0xf8c1618994a033 0x188c2e9501b87ba) (w 0x3a445b501d83d6 0x188c2ec48b79502 0x2d8280fc1eb1503 0xc1a810c1ef1cd2)) (q (w 0x34f41824c219842 0x17542ec867f0c2e 0x101c03e82449a7b 0x295e1c18a56a047) (w 0x1e5e00480130f2d 0x40964ca8a3f07c1 0x409e80d837d06da 0x295e1bc8d3514ad))) (q (q (w 0x20da814c56d13f9 0x391e723867505c2 0x1ae201ac0910069 0x354378502b86ae) (w 0x40b633382ec81ab 0xbb4789825d0791 0xd2c1a9874ca05f 0x40ce1ae8870a063)) (q (w 0x40d642f80e311c9 0x2192816d02d0d69 0x19343258e8d0ad2 0x21343458ac7137a) (w 0xfdc3c350378d42 0x76c0eb8302a073 0x40ee2548be083b7 0x2d1c42480e910a1))))) (q (q (q (q (w 0x39944e78850a07b 0x40fe4fe83490736 0x4052820cafd13f9 0xb4412150438386) (w 0x411e0f78e6ca08b 0x406c1b5837b2049 0x15e02b8138a04b 0x412615d82c504b1)) (q (w 0x11c429485930e89 0x41360e684f0a097 0x214a6f4c3851bd1 0x129c2d34d879b0e) (w 0x318a2d3c9bd175e 0x8c3e1504f8ace 0x4146323865e8f87 0x1b04330829515b5))) (q (q (w 0x3c7631284c51e3a 0x1b1a3fdc00f0ff5 0x3fc3ec505384e6 0x403a82ac84901ee) (w 0x1f0c178500f85b6 0x18ac79647c389e2 0x415e80190409e5b 0x416631f82c50cb1)) (q (w 0x1e5a82bc56d20ad 0x15444444797801e 0x4242478456a0b7 0x3842dd8c651e02) (w 0x4261f485830256 0x2b862e9834915c1 0x7bc7648a3f0489 0x417e3528258a0bb)))) (q (q (q (w 0x1f3a830c5411499 0x418e03b807d0bfe 0x1bc279fc3fb1e7d 0x2b82832c0d101c2) (w 0x8ea570c307185e 0x902833cadb0526 0x1dd445d50698426 0x41ae374870e9177)) (q (w 0x13c427580d701d6 0x103c60584f8a0db 0x133630f84cca0df 0x37f443c50719382) (w 0x1e82839c8f51272 0x12f4329507580ee 0x41e613281e4a0ef 0xfec79f86f11175))) (q (q (w 0x15741b18c129177 0x36242fe4c139896 0x221406e88669b13 0x28465088ee2a0f7) (w 0x41f644480dd10d5 0x41fe43f80dd10bd 0x287c4c8810909f1 0xd92084c4d7162a)) (q (w 0xccc146908184d2 0x26346a186b50d62 0x1d12841c6970a9e 0x154450b508588e2) (w 0x419a50bc4d71726 0x3cfc27842fd85fa 0x419e26b8c469727 0x2d325c9ca151725)))))))))) (q (q (q (q (q (q (w 0x2472843c6630b96 0x42262778a150f92 0x7ac5c0508b8a9e 0x423e0419044a11b) (w 0x1ad456f81612105 0x1edc58a89b5104a 0x153c5ff89911af6 0x58634b84d70b06)) (q (w 0x2002841c6430bf1 0x269c80850918aca 0x424e5c789bea023 0x16f284ac4d709e2) (w 0x4540da8dbf1a9e 0x36460db8d909a9f 0x2cea84bc2cd1085 0x36bc6df50998242))) (q (q (w 0x16140d18d7a9b5f 0x2fda84ec1212137 0x427e0d38b9b9736 0x219c5fb81a72125) (w 0x424e44284d720f6 0x221483d81a71739 0x37544c850a190ce 0x298444250a38b06)) (q (w 0x33b2852c5410aa2 0x219c1a4838520f6 0x42a60cf8d7aa14f 0x408a855c86709ae) (w 0x2d8c2e984850576 0x3ec1838c2f1b1e 0x24da811c1ef0a32 0x1ef40d8840f19ba)))) (q (q (q (w 0x25a41cd8055171a 0x91411e81fb130e 0x2d8c1b783810576 0x248a856c8b50432) (w 0x3dc122823d009a 0x37fc18381ed2092 0x22d48118867215a 0x307c4be50ad83de)) (q (w 0x42c658a8430a15f 0x1d9c3b68a150e3a 0x15748568884a167 0x27d2856c96109ae) (w 0x41a427e8969081e 0x248c3d48077134e 0x408c40680fd184e 0x1abc0f788b509ae))) (q (q (w 0xfb410649f58bfe 0x27d61df89f4841b 0x26d440983f71841 0x399467687790196) (w 0x7bc1a4839b033a 0x6745ce4c2190ce 0x30841838c278196 0x135c85689f510ce)) (q (w 0x27d6090896103de 0x3a6a610c4d72135 0x27d64fa8e9b8242 0x22d40e39015215d) (w 0x24a46ee8884a047 0x135c81189610a9e 0x864694905c9253 0xc1c07b81ed116a))))) (q (q (q (q (w 0x42ba694c1ef06ee 0x2b52811c8b52086 0x30b417f85d705c6 0x1ad430b8349060e) (w 0x15482e4ad59652 0x25f480a8191173e 0x29e440c8ad50d2e 0x221483d855d17ee)) (q (w 0x7bc45a84d72046 0x16148554b2990ce 0x24a459489610a9e 0x24a609089f51206) (w 0x240c1ce90b30621 0x19ec4be886714b6 0x27f406580fb05aa 0x15b41c2830705fe))) (q (q (w 0xc0c33d89c093eb 0x13c2594c1ef0a82 0x26443db8a152072 0x135c59480cb0b2a) (w 0x2da2594c97b03de 0x2ffa811c1ef185e 0x2ca481180cb0b2a 0x15a47964b2992f6)) (q (w 0x391c2d0859b1002 0x36ca723c1ef0606 0x83c40a823b05fa 0x27f435f8adb0c56) (w 0x27da17ec6a103de 0x25a417e8541181a 0x3f4491807720d2 0x2ca44be8e470196)))) (q (q (q (w 0x25ec0f788b5077e 0x3f7217ec5ff0b56 0xbf44818ec9147e 0xbfa17ec97b116a) (w 0x429c1888b2985aa 0x22140d390b30736 0x9626d9d07b10ce 0x4043168025052e)) (q (w 0xf6c33d82e30d82 0x3b2451f830705fe 0xbf46d9890306f2 0x7bc45a84a513ea) (w 0xe1460b402592f6 0x27d6316825885fb 0xbf444285511bb9 0x428260bc1ef09ae))) (q (q (w 0x25f455988850aa2 0x36ce4bd84d72146 0x15dc11d80751085 0x96449b8923041e) (w 0x22143168d2903da 0x15042a887c70d8a 0x219c4c890ab134e 0x19ec76488b5147e)) (q (w 0x7bc1bc82ff05c6 0x305c6d989030b0a 0x964bd802512c2 0x9203acb8104b1) (w 0x1d2012c9290242 0xa4456d8dff185a 0x21403ac241048a 0x46c79f492983de)))))) (q (q (q (w 0x69c1ce8cec982f 0x115c60486f09a53 0x1dc3e74db3930a 0x3afc2e94ddd80fa) (w 0x391e53d89649bff 0x41a4120873512d9 0x29ec49d87d300ee 0x13bc3d487db210e)) (q (w 0x146c60f8e470a9e 0x392406580f501fa 0x1cd60f7802509ae 0x3cb607d8b63060d) (w 0x1d74811ca7b12fd 0x103c28d89630aa2 0x3f43e7906912d6 0x3cb44438e490196))) (w 0x377412282410522 0x22e449c81ef0bfe 0x9428e80250e6a 0xe6b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,1121527164602957921),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(18,614073876751733410592981704789),(19,846777897163235461),(26,59243416400319521383055493),(32,572010483352567861),(37,128450951049373550557331463),(43,10330320810210796642311),(58,76471347307688872708948104),(75,5132063715993626837443056325820564),(79,36906484851164954936885587133878942957799458603014),(86,7047444454062500708488),(96,12544200348019135275027),(97,130869245464505973024653331),(98,12081062043),(102,168797668150216573936684183442075429158916),(105,262463237744553761983627837444),(106,123615801299341883471872004),(108,10330320812410021150725),(114,144294679032498808326202026140991415001134),(118,163423802254450952530827460612),(120,13208337187768711176199),(121,1116979029519540358),(132,8701468188776658409987367395074069),(152,11474018942780788867080),(175,210469454010749894714980565017),(176,314474552821496187610827489302),(222,725165861937872960),(230,15089819494550180372486),(231,228702781145113),(232,4612122914324513988628),(233,1144044063160664238),(234,1139548159779242141),(237,101167217795220),(242,1315075283132653572),(243,1315079681783144452),(246,6936804533563372576901),(252,810742502202318980),(262,3763581672691310321670),(266,9187586565073077551230),(267,126455515504774),(272,421971238626510476397655052240007481835524),(280,257506036793989633953746812936),(283,15168282788),(294,307041168638452088749129302044),(297,1071976571437711533),(299,940889140318006132845229064284),(300,102266259734690),(307,15385147558008279416877),(312,9335043396581027332258),(314,98967322140813),(323,1648378493358686257),(332,4611978786491584528416),(343,12986944727638283100177),(344,9298059812248247607377),(347,11216408561937858002960),(355,77076142290422957662797969),(371,102266662445202),(382,9334881263145278742681),(389,15237560097920201842711),(407,1116994423688986677),(413,9298023808193998979227),(417,1148555905367113890),(418,105015844151461),(419,1108009767241474203),(434,262462633392378466706752110620),(449,9408978994413287415970),(453,11806208974137992675345),(476,17047224511),(477,1540353673946349638),(498,80273342496835),(502,26374619235),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(511,1459208065542299652),(515,112163609419908),(524,2150187984958800258232302042628102),(525,9076870067985174880457),(526,140203236450505),(531,963883583378350214),(532,1035941177416278150),(536,56831393532348856878730946588411346964),(550,4685909890618882236441),(551,4612235510912603635741),(555,15053020595190753755202),(557,923326993851793540),(559,77078356160925530878091426),(560,932334193106534532),(562,986377388634980484),(563,80273342496875),(572,126034501605920164077404172),(575,15973589168),(585,13208364209364596580390),(594,67),(603,262470492148165809933201719312),(605,76473634699426770881085492),(614,16980598980),(627,119861130453138),(630,16980590653),(661,12986944727088527310875),(662,1531276106215890964),(663,1112492474403037332),(668,1261043631469543432),(671,941322149498200156),(675,12987079838376621506589),(687,168797668211071234015058216751266124759044),(688,2150158272886700134584118252052486),(698,138553499295900),(699,12986944728737324933137),(723,77078356160942575187574974),(742,27112816739),(756,108202919607636519171989555),(759,13208364209916567142441),(760,462801633109047799366691630839095225655302),(761,11806479192864883712025),(762,562996686222671901),(765,130857387475110),(767,99517144965267),(775,1261021641035620360),(776,10330559516384411435016),(777,1950072384023330824),(778,1121514514916573208),(781,200119438647340),(782,200118431744044),(791,1720444884831887425),(792,1878051627853299732),(797,1648378493358686254),(798,1648386740299874350),(809,1144045712428351662),(823,1927607717301207090),(840,7563957791726800871560),(845,1711436585125814331),(853,9076816018191502762162),(854,9076816018191838306482),(879,140203706269886),(880,126456656355462),(881,22972247214609227875139588),(882,1751936540138848260),(883,1769950938648330244),(884,1787965337157812228),(885,869298093920936096),(886,126033542186047456325828627),(887,1823994134176776196),(888,1842008532686258180),(889,7748447747163028619411),(890,2810165),(891,29319919527889374464344072),(892,3800452665382795550742),(893,10330361346455935041553),(894,3547445),(895,112163609419941),(896,1751958533056086060),(900,3350799),(901,3481873),(902,1769972931565568044),(903,119688268305299409180672066),(905,13208337187768711561257),(908,3449113),(910,3514649),(911,3547417),(913,3350811),(914,3514653),(915,3547421),(916,3383583),(917,3514655),(918,3547423),(920,3252517),(922,5111622836764806992943778269683797),(923,252559716987521837668862312452),(926,13023869716791220813832),(927,3481897),(928,1139547607808778304),(929,3547433),(930,2515281263158786803703400460992540),(931,14942340130748496445506),(932,1783483730447679532),(933,26643054691),(934,1819512527466643500),(935,1842030525603495980),(941,15384967400829044949012),(942,38386973855493776128655380),(943,139103322087600),(945,421967749342159461738097653846165642330116),(946,2548009),(948,3449143),(951,3547447),(953,2150158273491421285300415744196626),(954,27381252195),(960,3547457),(961,140204444229813),(962,1265559329550417942),(963,16980148388),(964,3318085),(965,31435871731117794966093862),(966,252563344724350999821138575364),(967,1481732111664201753),(969,3449161),(970,3481929),(971,981897982156013608),(972,274854729019115366590001463342),(973,14610298737421724516418),(974,3252585),(975,1878068121400131634),(976,900800198816596040),(977,80273342496852),(978,1860040527677202491),(981,257506036793998641153001570312),(982,4612100396326377136148),(984,15973351505),(986,1400652473018236948),(988,38388006895679902000398401),(990,257522661221316976362240917526),(992,1783483730917580844),(993,462835196014521889811231013078949565710342),(994,864771401797632064),(998,15827743314989084311569),(999,1134987379439861884),(1001,1143994578694602878),(1002,963850593599782998),(1003,1035908187637710950),(1004,684627416702812184),(1005,3383655),(1007,3449191),(1008,3481959),(1009,12544348973408069525524),(1012,1008886589873487968),(1019,1148555359436914878),(1021,65894058146388948185808948),(1024,136354073264332),(1025,1860053722890649650),(1026,170430141308978),(1027,188570405322774),(1028,14131746243216962732054),(1029,1139516821281816738),(1030,76169411014207791055470740),(1031,15973753037),(1033,15385147558010427047996),(1034,1148541615004549255),(1038,170432825442329),(1039,828761848581095571),(1046,8486403092793753395252),(1050,140201625723056),(1051,9408979023552426016954),(1061,1148557008100319295),(1066,15839387824),(1067,983027757818548728225922727940),(1074,981897982155882520),(1078,139104999710877),(1093,139101979811997),(1095,140204444541112),(1097,1148554809681100897),(1099,1176501089039917271056484411686916),(1100,14942340133497879494722),(1101,1148555360644874430),(1103,8301958157414907936913),(1105,15053034108739421585474),(1107,1148544912331382946),(1109,1288081174836748302),(1111,14021056788617746849869),(1112,170430141308981),(1113,572017632325673008),(1115,477899262766580139683649945621),(1117,38091802664553436955885051710210602767118512570374),(1122,140203236155558),(1134,391848905736101908),(1145,4685896380921659506710),(1152,121509458256037),(1157,9408708773486836179104),(1158,129756265054383),(1159,11843278096073809510436),(1161,11806353092076257116189),(1163,262468981064678267941168398340),(1164,140201692881072),(1165,27808430103891370167156756),(1166,1585320401323089945),(1167,27808430103891370167140360),(1169,136349240836228),(1171,3579051193653321211912),(1172,76471974510504775121125529),(1173,15384967400829514850324),(1186,119860593524820),(1193,981902380337037398),(1199,1008926177124515936),(1208,3991977687542609296293890848450006720660520964),(1210,7379400237759766667285),(1212,1144034165945630846),(1216,175926223011869),(1217,12618036868861838114889),(1218,12618036870511105556559),(1219,1040433780048076967),(1220,2892057),(1221,2398355979149968146454),(1222,1720444885033271358),(1223,210015244755038),(1224,1540282755446382614),(1225,114860497212369227316109380),(1226,1148524020670759074),(1227,1720444882952806462),(1228,1265563178176659478),(1229,28412966809682178847457288),(1230,436896997308571656),(1231,1540284404713701401),(1232,11363577188362316300313),(1233,1387155418501259289),(1234,869294245831483545),(1235,3383639),(1236,3383607),(1237,2547993),(1238,154485544861718),(1239,2287634973514098982932),(1240,3136225744846726570006),(1241,210015244755041),(1242,3416445),(1243,37782916796576829731733536),(1244,38388006945224996063715360),(1245,421971238626495623837598853285389619216388),(1246,1148557009710989502),(1247,1261055726567235604),(1248,16980590812),(1249,28412966877236173258014740),(1250,232759024547822918320613670929),(1251,1589840493758890006),(1252,1544804497485185046),(1253,9150274186628532019249),(1254,1540282755446104086),(1255,170430141284405),(1256,140204713017564),(1257,1531274456680013844),(1258,3383679),(1259,3137917),(1260,4686035995259021303868),(1261,188022327517254),(1262,69824827531326),(1263,11363464594523139842073),(1264,11363568183911840456729),(1265,12618144960200697258009),(1266,101715093749800),(1267,8707854093673433104436),(1268,130304208502836),(1269,15905816660),(1270,139104932823224),(1271,136899466002504),(1272,5637734424),(1273,136899466100808),(1274,1139541010336301218),(1275,10268442696),(1276,1121506818335178776),(1277,6443040792),(1278,140204712886460),(1279,123158725328983),(1280,37783433354935644885319712),(1281,1148557007965921461),(1282,1589822351347335190),(1283,38388006954232195318456352),(1284,1724931989905735712),(1285,1544781406935744532),(1286,101716973527080),(1287,3121461),(1288,13245226163519336554518),(1289,2548021),(1290,3416405),(1291,38386973832974677137661972),(1292,16980394180),(1293,12654903335411828523040),(1294,29319919527919614859722784),(1295,3514721),(1296,1445708812874547232),(1297,1445708813008764960),(1298,19647332235247982129479712),(1299,11400380605617169367072),(1300,1878030185027371028),(1301,101709120864280),(1302,3449173),(1303,115465033918161135642271766),(1304,1927609368179343420),(1305,12581116359116990316576),(1306,101715093651496),(1307,140204713017532),(1308,1720444884831944769),(1309,3137857),(1310,2629943),(1311,869296994543542434),(1312,98966314745908),(1313,869299742986715220),(1314,869298094524932256),(1315,227053312294950),(1316,1387155418031357977),(1317,136905774579798),(1318,16980345020),(1319,139104060145843),(1320,1950111969327956028),(1321,262470492037476332793191841836),(1322,846777897163399315),(1323,9408978994412817653929),(1324,140204712525999),(1325,1139548159443738805),(1326,139104998891581),(1327,3449175),(1328,1139548159443640477),(1329,1787965337627713540),(1330,689132662241525788),(1331,170430141308966),(1332,3416373),(1333,139101979771037),(1334,1265544484197122068),(1335,626473226449374387265144651796),(1336,25692699239112873404039188),(1337,13490135126),(1338,10268360776),(1339,29319587432472643843104788),(1340,3514709),(1341,17114800312),(1342,9297843613625530097688),(1343,136905707921577),(1344,13154754724),(1345,869295894495002760),(1346,101166412488840),(1347,1720444883154198590),(1348,16980492496),(1349,16980492464),(1350,19647332235247982129446932),(1351,1585320401255964704),(1352,1139548159779184797),(1353,115465033918152339079282710),(1354,703187724824897537175839735820),(1355,869295894495019144),(1356,9334921797191997825177),(1357,13154230309),(1358,26296534932603932594405401),(1359,37783433305389451108917273),(1360,14020097521897922011165),(1361,37783433282889047305846804),(1362,38388007008281438160666684),(1363,38388006873149807557754918),(1364,15168315597),(1365,1121498017678393368),(1366,1396185707835703334),(1367,1855518784765788192),(1368,4685765761686709780512),(1369,140204712566941),(1370,257511175503540295367743766536),(1371,4685864852974482112550),(1372,1387154318989631508),(1373,1585320401457348673),(1374,3137879),(1375,1724930340168548422),(1376,1441221704109391904),(1377,1441221706257014832),(1378,257520848090832965900962103304),(1379,1148557009711120606),(1380,3137847),(1381,38387896242242555199627289),(1382,170430141186086),(1383,14020088513049064480837),(1384,4686036011752367030332),(1385,900803498021822473),(1386,4237392065619982313692852064331930397926113300),(1387,139104999710901),(1388,95668719894569),(1389,1139514621721690274),(1390,3449129),(1391,1720444885033271361),(1392,114854742080450599152754810),(1393,1531274456545656883),(1394,1878069772278267964),(1395,37783433305411993916112928),(1396,37783433305410893599178784),(1397,227052506890262),(1398,169328817643556),(1399,12618144956902162448454),(1400,1585336894333091872),(1401,2793801),(1402,1585336894332993561),(1403,29319919527907518889558048),(1404,139103389196452),(1405,170428463489062),(1406,1139514621251829917),(1407,38387896215219308503482400),(1408,32947139699609123953328172),(1409,572024229395562561),(1410,1531305793096949828),(1411,1062973771706073285),(1412,9076838540037124849798),(1413,109413085282471),(1414,175928370536496),(1415,572025878663102544),(1416,571992889354297352),(1417,3121495),(1418,3514711),(1419,2810167),(1420,262470492037476336092465086468),(1421,1396185707835727910),(1422,12544222866021097578525),(1423,15973613741),(1424,1711437685778513980),(1425,38386973855493775927328800),(1426,572025878662758438),(1427,76167935017930528055935000),(1428,846777897163456563),(1429,869299193499615293),(1430,292754868647698440),(1431,101716705206406),(1432,1540282755446382662),(1433,314470321470415540720478142508),(1434,1400671166997774358),(1435,9408970004258610659534),(1436,76774685314995785788989478),(1437,1540284404713824278),(1438,3468379737511440990233),(1439,130855776870576),(1440,1337586683192967176),(1441,1950076232515354632),(1442,16711999672),(1443,810733700538114069),(1444,6973441285742551375964),(1445,37782326446705681365180436),(1446,68310359903299754909147156),(1447,1711498158918287452),(1448,1531291499445788692),(1449,114860497212360430753120276),(1450,11400650838089163833364),(1451,89464347903039054343880729),(1452,15839584325),(1453,4612100396326712680473),(1454,108210298332288151586324518),(1455,15200680126069894455316),(1456,869298644079460514),(1457,851279847053607069),(1458,1711436584052219964),(1459,1265540635704983572),(1460,16980394148),(1461,2531609),(1462,11363577184513824161817),(1463,572003885477265433),(1464,3210116313278843133972),(1465,1860056471401144342),(1466,572010484694687769),(1467,1878051627853185044),(1468,1139548159443697837),(1469,1265547233580154912),(1470,756683907134595081),(1471,29319845686869884097691656),(1472,139103388934308),(1473,12544803873803939233812),(1474,1396172513494769689),(1475,1540340480477945881),(1476,864776896871931929),(1477,1720444882952634419),(1478,2287567419519688425480),(1479,2793753),(1480,12544222866021097775172),(1481,567608602120696846113410996416178353750022),(1482,12987070831177568067609),(1483,3210102802481169088534),(1484,7748766872050519959116362566647870),(1485,309510702520422038815782387732),(1486,27808430166941764950343700),(1487,227806659927586938473215590408),(1488,136903627645097),(1489,170427658059801),(1490,154484739457049),(1491,1261030437799796743),(1492,2629913),(1493,1396172513696096278),(1494,10921215611965601529864),(1495,1148557009711120574),(1496,12618144956902162473030),(1497,170437120409622),(1498,170427859386390),(1499,10330415389651463372805),(1500,1544752266052026376),(1501,1441221704109490208),(1502,139652338819167),(1503,1855536379099578400),(1504,1445673074249875464),(1505,572025878327517244),(1506,1540278906014556182),(1507,19647258394216945212899336),(1508,4686035995257544867872),(1509,153933775577096),(1510,175926222913568),(1511,1585320400987488321),(1512,1711436584052031539),(1513,170428664692761),(1514,1544788004810915872),(1515,38386973832974677473402909),(1516,7674606730971398152334),(1517,8523538517),(1518,228702781087782),(1519,391858252256002086),(1520,12101681162682389569606),(1521,1139511872942645421),(1522,1400667318371532822),(1523,26297162157932335048474646),(1524,136905707823257),(1525,58337681387915715420618897),(1526,1144051204818452576),(1527,12544348967910376710164),(1528,12544348967910376710169),(1529,77078355922229802220929184),(1530,2158008169706163722501168893201622565972877908890966204425),(1531,12544348966810663755796),(1532,136904701427878),(1533,12581147876616525348872),(1534,139654620504151),(1535,3468402264857574031380),(1536,900799093062967305),(1537,869298643609600157),(1538,68009198625294443101831325),(1539,38388006895683750760792096),(1540,13209409045030117236743),(1541,12654934849062871531528),(1542,31133234447846165530722324),(1543,210015244755031),(1544,9408708773487171616928),(1545,37783433354946641343717405),(1546,12654736679682808512532),(1547,17614096576441723353657453712809058310),(1548,7121298997547902492832),(1549,1108012517093335079),(1550,130856984846512),(1551,69827377684565),(1552,3579082729299831693334),(1553,16980590780),(1554,126458199326803),(1555,45035881364405551980814358),(1556,76471679362599595298521236),(1557,1148553160883462334),(1558,1022420481855627428),(1559,1022418282630906004),(1560,9408965512751396298927),(1561,1148548762367180966),(1562,127008023036070),(1563,99135754491495030840434705),(1564,869295893890195517),(1565,257522661221316978011508359190),(1566,5152261938115278459109282450554902),(1567,38387453479834795660148768),(1568,8301827554674377588872),(1569,9408965512754617917649),(1570,4686022481711024578582),(1571,4686035992509906690070),(1572,9408947493955041632418),(1573,12544348966810663952413),(1574,1135011022027219100),(1575,135255904018630),(1576,1720444885033402430),(1577,1720444885033214017),(1578,9408947485158747242658),(1579,11438129878859730870294),(1580,1076477972109123718),(1581,138004548583588),(1582,1139540462862368932),(1583,4685909893919564873760),(1584,170428463259667),(1585,981897982156210240),(1586,12987079838376621940768),(1587,1148557008100319422),(1588,12544200348019940556805),(1589,1261025489527668755),(1590,1261054627055607827),(1591,314466089898014508338383159316),(1592,9408956492909435797708),(1593,9408979024651467980990),(1594,170429872848918),(1595,3394583749617892139028),(1596,1720545490481061935),(1597,1396143375027191815),(1598,1589840494832894014),(1599,10330505466592283009046),(1600,170432825565209),(1601,12987070831176964505632),(1602,208924121587772),(1603,208915598762076),(1604,1711436584052031547),(1605,1720444884831576111),(1606,1017921280006226052),(1607,1720444882952527919),(1608,1540300897388216390),(1609,32038895664264827462058000),(1610,1139542110049312935),(1611,108210298305266001851695142),(1612,170427591024662),(1613,572024229797994543),(1614,940931148534558564588571697184),(1615,1711436584052072507),(1616,10330559509787811454981),(1617,108202698242201286787850313),(1618,886471457437845056170932953120),(1619,869298644079050780),(1620,1261055726097432584),(1621,886458769288191744479477678121),(1622,140203236393136),(1623,214020291254243630300654520572190951057104303491694596),(1624,423374102456385561),(1625,210015244607582),(1626,905332389907144840),(1627,99135754491495030974652441),(1628,115465402853049207104331808),(1629,11806488233050628382752),(1630,108312969494662),(1631,10330505466592283009044),(1632,1441220604597854240),(1633,99135754568056224505602065),(1634,53174799354273754854976322392851423254),(1635,10920940888539839766533),(1636,114861382656092461955907628),(1637,11437206528223762104329),(1638,115465402853036562720612384),(1639,1783486482179801134),(1640,14093884496543492988990),(1641,1144020420103487504),(1642,1441187618108071968),(1643,1720444884026376251),(1644,13208945174268497936425),(1645,140204712624301),(1646,1117003217700716560),(1647,1837529677708247086),(1648,14020462341507165143132),(1649,14905446628855839596585),(1650,1711471770773463132),(1651,1724914395572043808),(1652,108202698242201285109817351),(1653,1531274456948449348),(1654,19647332235236435579551764),(1655,1445673074249859080),(1656,1535794549719973938),(1657,1139547059999326365),(1658,1139540462862303419),(1659,15827729787694776238094),(1660,9408947485158948569250),(1661,1860056473280430142),(1662,10920940922624901677064),(1663,38386973864499874327928857),(1664,1720506457818873950),(1665,62871780364736985262334088),(1666,571978045544669192),(1667,76473634929162033890295970),(1668,12987449133546267705376),(1669,869298094524989503),(1670,869295894963937341),(1671,136354073288905),(1672,170982581968993),(1673,572025878662660121),(1674,16980082875),(1675,9335178503470605254818),(1676,119996218156275477900427289),(1677,38388006895683750760775712),(1678,981897982156251301),(1679,38386973832971928358617110),(1680,2941239),(1681,122408425186410819356295234),(1682,119688342092277903713206338),(1683,66796287786463161051414536),(1684,38385793119725980777365524),(1685,1400689310483333182),(1686,139101979713693),(1687,12987070831177568526368),(1688,12987070831176427241489),(1689,106115355779234),(1690,103366442524835),(1691,9076798001593969074199),(1692,869298094524858513),(1693,2398355985747843219478),(1694,114855184802308368181993564),(1695,29319919527918515347783700),(1696,15384998935374231478297),(1697,1720444885033402462),(1698,114852565098906733662429217),(1699,66498484090639526938181777),(1700,1148555360443285679),(1701,7564052382712339865754),(1702,12544348966810663755801),(1703,58492969091896489124583877128286117913),(1704,123314344747336099095494722),(1705,170428664791062),(1706,170428664791065),(1707,4021732521227411881988),(1708,139103321890973),(1709,69520282076803788751044742),(1710,1396172513696170031),(1711,1396172512689307655),(1712,421967749342159459622477478531062644752388),(1713,11806208974138261053457),(1714,1585320400517718048),(1715,13208945174268498165798),(1716,1148554810150936802),(1717,14020088513050138124341),(1718,833213764114645015),(1719,7674638256168252801039),(1720,14020088505352483135548),(1721,1544804499364626494),(1722,1148544911525945506),(1723,13960323248),(1724,1540298698834763798),(1725,29319919527919614859411478),(1726,4686035996358868451388),(1727,38388006895683748747452445),(1728,980480550969046753614878007362),(1729,3579082729299630096406),(1730,17114833084),(1731,5608377720134768689176),(1732,74357461319992925010313350),(1733,188022797295701),(1734,309514329740872988338164072470),(1735,882806694182461588),(1736,12986944727637813633041),(1737,16577495204),(1738,15168086189),(1739,423388948346871828),(1740,28413151353713248545513494),(1741,15839584420),(1742,8377645419076633676410063665045526),(1743,9076798001593970114583),(1744,15839584452),(1745,15503753325),(1746,15503040581),(1747,15385624957713340080188),(1748,136905171460193),(1749,1540300897388216345),(1750,12654961887705280823366),(1751,257522661627167870579594543129),(1752,1148557009912316094),(1753,32704912707004907159116139902454500052306900434948),(1754,129757473218736),(1755,1540353673946374166),(1756,4612122917624860639254),(1757,114859759342597481028755488),(1758,1391662868097286164),(1759,1540278906820018201),(1760,869298094323605664),(1761,1126036811544150194),(1762,169328817643540),(1763,1878051627853299780),(1764,238046415101972),(1765,1261037034668236822),(1766,10330613566177009647636),(1767,10330568541177731350553),(1768,3210116313278843166745),(1769,12544222866020157857817),(1770,12655038445049581412374),(1771,136905708019893),(1772,1535760461839351828),(1773,140202632265903),(1774,9297920205609078169724),(1775,436899747228958749),(1776,1261037034869596185),(1777,1013431976714305681),(1778,1860038328989302806),(1779,1148544913740783817),(1780,9334881263145614286996),(1781,846776247090618516),(1782,140204511650014),(1783,17114833116),(1784,1148548761964372158),(1785,140202833731774),(1786,11363577191111095369757),(1787,257519336601526065335468851208),(1788,1139540463197888669),(1789,139102986444957),(1790,9334921797191528063129),(1791,1017923480170299524),(1792,1148557007965921437),(1793,1040432680737775752),(1794,140204712665261),(1795,69519912916717590018785308),(1796,140204712624221),(1797,1148548762367180998),(1798,238050106417202),(1799,139102986346653),(1800,240186664340723270208700227606),(1801,4685909895569302102041),(1802,9187325324955051303060),(1803,36875853429412795251048468),(1804,9187347846801680384148),(1805,238050106392629),(1806,11843246591219194896409),(1807,37781330218939061262090262),(1808,1585320401457348633),(1809,11806353092076256960529),(1810,3468402264857574055956),(1811,15680200877151237996552),(1812,869295894964731967),(1813,1878068121400131637),(1814,8302034753246813757597),(1815,140203236311206),(1816,11363757346092111798297),(1817,887308094182588581),(1818,2547999),(1819,139101979844796),(1820,761199607497760904),(1821,1062973769558425768),(1822,1139534963961790596),(1823,257517825333530544712202788872),(1824,139102986338472),(1825,140204444541025),(1826,1139514621720789020),(1827,1121519464866627680),(1828,1121497474433097876),(1829,1139547610090635448),(1830,1062973769558466741),(1831,9335178530961415938229),(1832,10330505461644010897425),(1833,1950128462002274342),(1834,38387195238940657773453353),(1835,130855843733649),(1836,14093884498192760496193),(1837,1387177408263856148),(1838,8818611126460476784800),(1839,140202632405182),(1840,3468267136524231065622),(1841,1441221704109490201),(1842,175926223011865),(1843,16980590685),(1844,7121271971001933267104),(1845,1071986467646464175),(1846,15503753380),(1847,153933775577108),(1848,25692699239116721896177684),(1849,828758550046343304),(1850,140201759989950),(1851,170432825540630),(1852,19647332203721134262427668),(1853,76473265944715673285705885),(1854,1396185707835727894),(1855,11437553330685716373529),(1856,38387453493361538668937248),(1857,4686036001307006148633),(1858,16980082852),(1859,1008928926910300366),(1860,15385147560759206117436),(1861,1860038328989499417),(1862,9335178522162974015650),(1863,14020088513049064284205),(1864,115465033918153988346748950),(1865,255041945254959759420305866760),(1866,123159665246233),(1867,1400671166997897238),(1868,423386199433396277),(1869,563003285574426689),(1870,37783433305411992103944221),(1871,3800466176181677662233),(1872,1071986468787191953),(1873,139102919237789),(1874,1261061223655587860),(1875,10330361346455935025169),(1876,140204712763580),(1877,16980435108),(1878,11474370266987869519910),(1879,255041945254959768216600231956),(1880,3468379744108309430294),(1881,1139547610090504345),(1882,139103388999853),(1883,16980566204),(1884,1148557009174192318),(1885,140204712976574),(1886,31133049957880831081127956),(1887,130305551278212),(1888,16711868600),(1889,15237506058024618049574),(1890,68310360011387797246804053),(1891,1873545279245434905),(1892,106115422920873),(1893,8301904132363334844569),(1894,7121298999747529646233),(1895,38387195193901912921882662),(1896,14093884498193632993367),(1897,136905708019881),(1898,140204444541154),(1899,136905708019865),(1900,130857723044037),(1901,139104932528281),(1902,74961702850860256047923352),(1903,31133234447846165530746900),(1904,12617996332616565071891),(1905,12618036865013211799574),(1906,9408839397120100843670),(1907,3791296842547661555304992802129661419673665540),(1908,170430141087763),(1909,15385147574503101579341),(1910,4686035998008135983121),(1911,1148544911861473446),(1912,85771571437601),(1913,26296571781038489540403204),(1914,1013431975707672733),(1915,14020088513049064382509),(1916,170432825843750),(1917,1540281106178916377),(1918,11363577188362718978073),(1919,1261055728781828104),(1920,1585320401457225760),(1921,15839133777),(1922,17614238560735380151456110419145769004),(1923,136894969708568),(1924,130855843766437),(1925,20605184100368234344513846969725632540),(1926,65894058146388948185825332),(1927,178283314408939000453610389508),(1928,1319590975911280644),(1929,6247145584145743035067464222392326),(1930,1148557009912447198),(1931,136905774579814),(1932,3468379745756368805908),(1933,3468379745756368838681),(1934,9335178513917307953314),(1935,262470492037476332790507159556),(1936,9335047910074916995096),(1937,122113314174702019414401056),(1938,465521072037465284897932361752),(1939,7121298999746992775313),(1940,16980246704),(1941,9335115473968086614172),(1942,55617266207344130883035289),(1943,85765463941141),(1944,8744747577974843482260),(1945,8781690619463803961513),(1946,3468379745758583398420),(1947,864795044384989340),(1948,163423802254450953630540414980),(1949,119687567288493311217205314),(1950,170978420686877),(1951,2150158272886700121074969509773318),(1952,12987070831177568526401),(1953,1396163717401845785),(1954,963883583378350217),(1955,1108016365720846471),(1956,66796951954847347794690068),(1957,1396172513494868009),(1958,1950115267661439017),(1959,1261021640901402632),(1960,31132127436007019819221000),(1961,1148555360645005502),(1962,13245226167367962869833),(1963,1932073379146440726),(1964,1148555359906750654),(1965,1860038328989302809),(1966,12618144956902162350105),(1967,112163609419925),(1968,12618969110132251762695),(1969,1062973768954380456),(1970,1540282755446358035),(1971,815249400095998013),(1972,56494056017969720086977076164397555733),(1973,4685909891719535009814),(1974,103374594950228149008539670),(1975,846777897163456659),(1976,3468379745758583627801),(1977,15089914069593136472110),(1978,2150190453584401461496005454520324),(1979,4612122914324849532953),(1980,2576128492272046993798198600974340),(1981,2109610781212689651809977171755033),(1982,11806353092076257017881),(1983,1711436585126027349),(1984,10330568534581466963993),(1985,1396172513494843433),(1986,3468379737512246190088),(1987,4686036005155297206304),(1988,572025878662881333),(1989,15384967400829514850329),(1990,170436315299878),(1991,26296534932597334115295240),(1992,14130777969297078075414),(1993,4686035996358532931609),(1994,1396220894757855257),(1995,262463237744553761984097738756),(1996,170428463538214),(1997,14093884496543895789647),(1998,1643872141999194156),(1999,2150098845719447346883892655210500),(2000,1000352269719158943043914375200),(2001,12130544221903226470881691335905116169),(2002,15089936610131060293671),(2003,46525129998359798723265975957856714777),(2004,2150098843603384418182525842767876),(2005,1711436585125765173),(2006,17614238568165740802326436309092384812),(2007,12986944723789992796192),(2008,614086269754247217544588099729),(2009,262474118076930293647676858374),(2010,12101532538946816909380),(2011,14905541226988472623148),(2012,15385147574503235821645),(2013,13208422760010325221414),(2014,1860157076916592705),(2015,14647106643978392584196),(2016,227055460081702),(2017,130868618329269356206637097),(2018,130881604994736979389620253),(2019,119989023840511190087385094),(2020,10330568516986596392967),(2021,63475284052849770200481939),(2022,10330361342607443001351),(2023,1720513054888542302),(2024,945862663279975253389777682526),(2025,1720444884832075841),(2026,1139531664151527452),(2027,732948758678933967724783665156),(2028,6937425968304303818204461253468180),(2029,8458775002182810373307018299220034),(2030,9335065917328211706009),(2031,14905446628856175214636),(2032,227056332455986),(2033,77077138437115437885915160),(2034,11363487112520941248532),(2035,123315119627687931564097602),(2036,421971238626495623837709520239032994414596),(2037,3763581683684949934084),(2038,3523920656794282556890347415876182774493970455),(2039,17114652870),(2040,58487999441028387955943192961319223300),(2041,9335178507318827843612),(2042,7121289988698641997972),(2043,465523892044420259741250120420371722575893),(2044,1135030259721953367),(2045,1540278906820042759),(2046,11363433064927097757716),(2047,140204511649982),(2048,17114652838),(2049,1148557008704356527),(2050,810739200848347188),(2051,1148556451766411303),(2052,882804491333451828),(2053,262470492037476332793527386156),(2054,1035947774888738918),(2055,130869245478018421174206483),(2056,1860096053350121494),(2057,9408708777335999340706),(2058,77076142272406910355652768),(2059,1148548210060943522),(2060,981897982156111924),(2061,77076142290422958132576416),(2062,15168020649),(2063,13154754729),(2064,58337644494427568471294112),(2065,1135044007644086396),(2066,77076142272400312816107677),(2067,77078355922229801415622816),(2068,1148557008301424797),(2069,14020088505352482988085),(2070,114859316620739711664037924),(2071,435612606275438937280907693534607654928390),(2072,14905446628856040955950),(2073,6198808639032118452264),(2074,8264952076524132671509),(2075,631425893117043759524246388760),(2077,12102005439999112716358),(2078,810733705034899477),(2079,6491138673071247515258349058449473),(2080,9408979009255553384605),(2082,828755251309977736),(2083,127006747828393),(2084,102266461036706),(2085,2515281263158860604195441513873436),(2086,1012737713966424133435226759174),(2087,76472712479359561232523328),(2088,140201692627119),(2089,1139540462862180517),(2090,6678405983748827086872),(2091,77078356093389130800840861),(2092,1148547662855119017),(2093,9371648620262064889941),(2094,7121271974300468134024),(2095,1139548706112372898),(2096,16980082781),(2097,9297974257601169399932),(2098,15089819494548301324294),(2099,4686035992510108016662),(2101,2535563671855448907461399987404804),(2102,56494725384528362084999568864028565510),(2103,257522661479593917990119702536),(2104,16980345028),(2105,495231632537542998733055590428),(2106,60452526669359389095264328),(2107,9372022476213258363054),(2108,1315084628981489668),(2109,1116978479696093205),(2110,9371648634557662142485),(2111,8264843990133075779605),(2112,269902967459890680502558244892),(2113,1108012517094187174),(2114,2515281263158786803703399991230492),(2116,29319845718424222372667412),(2117,37782510923167363691126804),(2118,139103388934313),(2119,905324691513983121),(2120,9150598491985956929693),(2121,74959156884873874888106049),(2122,3210116312179331506196),(2123,1116998822339616784),(2124,188022998622293),(2126,436899747228958785),(2127,309510702520570657603485614100),(2128,614065413200738163195948572694),(2129,4685909891720541642774),(2130,76473782579654369976492117),(2131,42041865872275714446252383196028338198),(2132,29319919527919614859354134),(2136,71286747986509816996559848368960094228),(2137,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579618,get4 s2579618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b8c21f857b182d 0x3fec2078983130a 0x2a1403a4c1789ae 0xfd471e407583de) (w 0x17fc03a807d00ee 0x1d271ec73503de 0x1cd639a8e3d010a 0x115a71ec07d20e9)) (q (w 0x184c3df5039a0ca 0x410e104874e8c27 0x17542e980311d7d 0x3afc33986929d7f) (w 0xc0a834c1ef1c92 0x41d633986751d7e 0x1ef2843d0690049 0x29fa3dec4170416))) (q (q (w 0x7a412c509b8d0a 0x2d8c180830705c2 0x42b67b08138a157 0x1a4a857c54f1739) (w 0x2b8285aca5b0ce2 0x28544da84ef0196 0x1a5c2c1898d1042 0x2b862a784d7073a)) (q (w 0x2b8485bca7b10d5 0x145c0f7886910be 0xc4c5b18b2895c3 0x1e412081fb041e) (w 0x21fc07b80ff0fd2 0x22a408a90b3213e 0x32c25284d712c6 0x2ca6041884481ff)))) (q (q (q (w 0x45485190af2045 0x135c57080ff036a 0x3924065851703de 0x206407b8ad481ff) (w 0x21ac53c87d90d2e 0x1e0c277807900fe 0x217c429854f20ba 0x145c0f7884d10d2)) (q (w 0x2e7a56ace490196 0x3dc43f855d034a 0x1fc04187e9107e 0x45482e805500f2) (w 0x135c4b188a911f6 0x1e43e741a58196 0x221c82e81ed14aa 0x154445c8905194e))) (q (q (w 0x6cc59441ed8a9e 0x22e44828d7b20ba 0x45426b81610b06 0x2e7c0d9884682c3) (w 0x241c82e80550106 0x4540b08a7b117a 0x3fc56a81a503da 0x135c28b8e490196)) (q (w 0x3fe01290870e6a 0x217c2c1855115ed 0x4154429839d0356 0x20a440f834906f2) (w 0x7bc43587d91e4a 0x21fc69488fa82c3 0x32c07b834906f2 0x454171881f05fe))))) (q (q (q (q (w 0x6960f789650fd2 0x76c6c7881f07dd 0x1f4c07b88888357 0x377a07bc1152146) (w 0x135c07b81ed8aa2 0x21d452a87c481ef 0x15042a890b51c8a 0x2b861bc8f6e95ab)) (q (w 0x39144158a550029 0x1f4a00ac1a90366 0x35ec2c1890715c2 0x3dc56a8115002a) (w 0x145c0b081a50356 0x426c03c807f0106 0x421c0f780ff00ea 0x9639a802509ae))) (q (q (w 0x3de2b2856b0025 0x1efc79f876f18c1 0x45426b8ee30f7a 0x6ae2c290a881ff) (w 0x23ac53d8bdb11dd 0x428c46c4025804a 0x32c78c4735822a 0x37b40d883050af2)) (q (w 0x23145b183431086 0x8d411c82bb05a2 0x240c31f8c1d163e 0x132c19088b50632) (w 0x318401e8f0e918b 0x6c43b78137062a 0x3a2c78c87bf0e2a 0x1ac256ac1151322)))) (q (q (q (w 0x16c5dc4ae19032 0x4548334b299ff6 0x10ac2924bb990ce 0x164c8354d2989ea) (w 0x25f446289690f7a 0x135c69489371772 0xc644819093022a 0xc8443380e101a2)) (q (w 0x102c3c78fb4918b 0xc8446289608f1f 0x210c66e8e38918b 0x67484a4bb98432) (w 0x1dcc0ce8b709c73 0x152443389031c72 0x10641ad90429c8b 0x2dc467684570092))) (q (q (w 0xb74722819d0b26 0x42cc18a8c610622 0x240c08a84a5118a 0x156419088670632) (w 0xc64481839b0a92 0x6c466248c58642 0xc440fd82d51772 0x1c7c3b78781062a)) (q (w 0x45469489370736 0x8fa5dcc1ef10ce 0xf240d882a519ba 0x13c2662c2190796) (w 0x392609b8e458036 0xd2418280cb15aa 0xc440fd82d5198a 0x1e0410c84d7062a)))))) (q (q (q (q (q (w 0x28543df871f0ede 0x24dc08a89910f6e 0x26445dc87be95ab 0xc644818115118a) (w 0x4e2462c32110ce 0x411c4b44b7b96f6 0x34a207fc3f701fe 0x199c12b4bb98642)) (q (w 0x3d9c662425785aa 0xc5418881fb05aa 0x34f2662c7810ede 0x1ecc40d84eb07ee) (w 0x309c662c1ef198a 0xc64481811509ae 0x24dc1cd832110ce 0xc6448188c51772))) (q (q (w 0x1f246a748c58642 0x1ea450a871f134e 0x3fc2754bb98f66 0x36e466289371772) (w 0x35ec2c090af0196 0x153c08a84d7036a 0x13ac5948f3e81ff 0x6d46bd85811772)) (q (w 0x1e32594c11509ae 0x95c6dd8f611ac2 0x269c40c81391b7e 0x29e43c0876f0e3e) (w 0x95e08a87b30f52 0x11cc33f8f67136d 0xfdc58c85d508d6 0xe64594825709d6)))) (q (q (q (w 0x3842c080ff0726 0x42bc6bd80cb01a2 0x23140da854f1b72 0xc6448184a509ae) (w 0x7bc1908867022a 0x173c75f830481ff 0xc441c2896905aa 0x135c85990a1181a)) (q (w 0x10ac0f78867022a 0x1504707897a84af 0x69c8538a4c918b 0x219c08a88c5110a) (w 0x4282462c54112f6 0x45426b88c51ab2 0xe6c4b0897b10ce 0x25f4704897a918b))) (q (q (w 0x2ca25dcc1152146 0x135c6bd857b01a2 0x95c43381b5022a 0x6d408a90a71772) (w 0x95e433897b118a 0x7bc12b858515a9 0x3fc1cd8867118a 0x129418c83211206)) (q (w 0x3fe10c8025146a 0x95e7fd84111815 0x419422b840b1c7d 0xad212bc4d704ae) (w 0xf341e58c9904be 0x3a2c3df87770ede 0x1d5c205878f1b7e 0x16c83286ef08ae))))) (q (q (q (q (w 0x13a412b812f00ce 0x45426b80d101c2 0x4012097c5490ab2 0x16c79f85911946) (w 0x1eec38f87e1026e 0x38e43b98dbf0f7e 0x3cd40fd811509ae 0x318418a83110cd6)) (q (w 0x152408a812f2166 0x95e28b88de825f 0xe6c47588e5025e 0x2b1c14f8afc825f) (w 0x23bc34289fd1b62 0x1504448857913ba 0xc9c46c812f11da 0x214481e84a511d6))) (q (q (w 0x8640128a3501fe 0x1ddc3b7903e84bf 0x23cc74587bf11de 0x150408a825f1322) (w 0xc9c46c812f11da 0x9451a885111d6 0x97e07f8219094a 0x6440d88de31061)) (q (w 0x239451a88510a82 0x28d442890950af2 0x374463087728eaf 0xfe43a290b3034e) (w 0x4bc08a85910eae 0x1d162948a3510a2 0x2b1c3abc29f1d19 0x1a143508db10f1f)))) (q (q (q (w 0x15e43a288ef118b 0x4bc47685411122 0x3cd44758a3510a2 0x214419388d904be) (w 0x8642528025146a 0x239412b80ff11d6 0x23641cd80ff11d6 0x3fc4758025064e)) (q (w 0x97e3ca8444825f 0x7ec2048bf91059 0x1dbc4d383151b7e 0x1d1608a87b30f52) (w 0x7ec4d38ee32009 0x4e456acb8d0e2a 0x134441880670362 0x2b5477f4b29822a))) (q (q (w 0x6440e0883100ce 0x2ca42e44ad5822a 0x1546b788309773 0x3bfc4e288ab054a) (w 0x1c540ce872d079a 0x264474587bf0eee 0x45426b85790b82 0x18cc6d68ee2938b)) (q (w 0x173c36c88e7105a 0x302e21586770b96 0x197c32280f70ff5 0x15ac2ea823903e2) (w 0xfdc5948bb90aca 0x2714215874509d6 0x236447784d715aa 0x2b544e28c0b064e))))))) (q (q (q (q (q (q (w 0x214408a84d7207a 0xc9c46c8219146a 0x13bc47588ef0d0a 0x135c21589dd0e8a) (w 0x9451a885111d6 0x4bc07f88e50432 0x3fc47588e504ae 0x23ac19388d90736)) (q (w 0x1cda07bc0ff004a 0xc546df8db30092 0x1ddc4d489a70fb6 0xf2c13f80d101c2) (w 0x1b0c1a48afd19da 0x150c47688730d42 0x15042a785510a9a 0x6d444884a509ae))) (q (q (w 0x236407b90a311de 0x214408a88eb064e 0x3fc10c8025146a 0x45407b84d70356) (w 0x8640128a3510a2 0xc9c46c839b01fe 0x9601280ff11d6 0x2c543f088251731)) (q (w 0x164431a84f90f76 0x1dc1fa40f7882a 0x17fc03a8b6900fa 0x15ac84840ff83de) (w 0x191c15d8c1c825f 0x188420085d88ad7 0x1fee56d8c228e8b 0x3fa2b5c6a10ad6)))) (q (q (q (w 0x14c42b940ff863e 0x2b561909068938b 0x32c5ff4b298a2e 0x40ec32f4bb9977a) (w 0xf8414f82970486 0x309e2e78ed49817 0x1a9412c89872105 0x17a41884ca38cee)) (q (w 0x1efc3dd876f0fc2 0x11442e845e99dc6 0x18cc2f44cc58cc2 0x1a146d88ac70722) (w 0x34f67fd906c8bd3 0x1db42c88a15162a 0xe7418888f30ece 0x2af45984d4f85ae))) (q (q (w 0x2af62c8840b15be 0x4d26a7c4d71a9d 0x16c09b4d6f833a 0x268c5098f429b5b) (w 0x18cc2fd4db3873a 0x4548598f429c13 0x38e64e682ee9c1f 0x2c543cd8ee30e95)) (q (w 0xfe42c8858d0f3e 0x353c47987670eda 0x1a5c16b84d70622 0x1bf48174d4f873a) (w 0x152479f4e3f8f02 0x1ecc40d906d1642 0x48c08d8abd1c7e 0xd5c26b839d1a9e))))) (q (q (q (q (w 0x30240e64abd85ae 0x2c543a382ef0b9a 0x3f6c3cf8fb90fc2 0x1db42c8858d14d2) (w 0xc4447987670ed6 0xd5c26b8697073a 0x29e421845cd85ae 0x1d643b089a70e3a)) (q (w 0x38c08a89a30863 0x27761ce89dc91e7 0x30260f884031b25 0x26426a7c54f2139) (w 0x2c4e2c18b211626 0x4d2787c5851575 0xa4410b4f2596d6 0x1e545f0814a9ec3))) (q (q (w 0x3b8c60687bb0196 0xc4a5f0c40f09ae 0x135c84e4f6783f6 0x3ed62c28f349edf) (w 0x3a62706ce0d0f7d 0x40162c28fdb8736 0x1d3c79f8d5109d5 0xd4c1a58d5d150e)) (q (w 0x38fc3b78a15104a 0x48c3df87b7162a 0x3dac5d880f70236 0xb5c10c84d7073a) (w 0x305a71fc40f004a 0x1ea43d789a70f2a 0x305e80289628f5f 0x294a817cc1f120d)))) (q (q (q (w 0x187281dc5590a92 0x135c8454f9d9f3a 0x1dcc836503f81c6 0x285452f84f90816) (w 0x47c41088230a92 0x314c2ca89d90232 0x3fdc69e49d9988e 0x164c2c78a15162a)) (q (w 0x273c74c87670eda 0xd5c26b88dd0736 0x34f6481892118a7 0x3fde4fd802512f6) (w 0x275e59089d71cb1 0x25ea821c2350cbd 0x3fde4818ff71d36 0x2c62694c1291a51))) (q (q (w 0xbbc01189cd0b26 0x29a449589a705ea 0x1c5c38a85590a92 0x135c0ce8135173a) (w 0x43c07183571242 0x3fdc4bd80251a52 0x12fc7a24b199206 0x25a47018f330cbe)) (q (w 0x209418b86d50bca 0x1edc58a876f0f3e 0x93c14f89910f7e 0x16541de82d70242) (w 0x135c27a897d0d2e 0xe441f183390856 0x25a2701c2cf07c2 0x3a42ae9059181a)))))) (q (q (q (q (q (w 0x265444282790242 0xf8c1f08e03204a 0x86451588b5038e 0x380e1678867077e) (w 0x210c58e84b51465 0x6440dd81c5110a 0x3cce6cc88849467 0xf841da8c030242)) (q (w 0x25f42c28a3307c6 0x380c4b0854f183e 0x86451588b509ae 0x380e1678867077e) (w 0x221418b81bb1c51 0x2ffc3df80e90ede 0x161416b81211322 0x2a5c0fd89fb0a9e))) (q (q (w 0xb3c7018937010a 0x219c1df82191456 0xc5e58c897b004a 0x2e72701c19b1085) (w 0x38a6442855d0326 0x1b527a2c3491345 0x264458a8825075e 0x1a5c7fbc10f0b2a)) (q (w 0x1b5c1ef505992fa 0x22d40978c031dba 0x135c27a8e290c8e 0x43c16780e30252) (w 0x70c5cd88849c53 0x20d40878e290322 0x135c60e863320b2 0x19825cdc2cf01c6)))) (q (q (q (w 0x2e6c2914e29898a 0x25ec27a8d29126e 0x9418b81291632 0x1ecc0c08e1a862f) (w 0x135c2778bff173a 0xf2a58cc10f01c6 0x4842e64b9b99de 0x3a5a2e6c4a510a6)) (q (w 0x4541d789cf0b2a 0xd5c46e45cd8b9a 0x21ac4838cef81c6 0xc5c28d80250b9a) (w 0x314c28b88588b9b 0x146c01284a510a6 0xfec8374c53862e 0x226447e81e500c2))) (q (q (w 0x1c043a690010e5e 0x3d0c18983ab03f6 0xd8421890b31492 0x86426b88f306a2) (w 0x156408a82d701c6 0x23d20f2c0251632 0x33bc0f28d298a2e 0x942e68c53094a)) (q (w 0x2d0c3d941e5862e 0x2d0e08a8b9c8b9b 0x4d438a89a91161 0x314e071810f033a) (w 0x146c0f2890510d2 0x276a0f2c317004a 0xe6c4d84cef9c1a 0x2af44b24e0d833a))))) (q (q (q (q (w 0x147434989310d0a 0x129410c885f0656 0x386e1958a7a957b 0xc5c26b8d4f1579) (w 0xcac5a24abd804a 0xd5c4798abc9a9f 0x2af625281e5004a 0x28ac3498685205d)) (q (w 0x2c6455e83170432 0x9455e88fb0a9e 0x38fc4bf4abd83ca 0x2d14349896b0d0a) (w 0x21a4195851d1272 0x24940f28963062e 0x3eb271fcabd120a 0x15ec1a9834b0732))) (q (q (w 0x23cc4d88b9d092a 0x6d408a8b711e32 0x24944828e3f01c6 0x135c0f28abd12c6) (w 0x70c81241e5804a 0x38fe601901a957b 0x3eb60dd8c0307c5 0x38fa781c6171e05)) (q (w 0xae41f04e3f8376 0x8f271fce3f076a 0x362280dc1d703b2 0x6441f14d898d0e) (w 0x154254825ea04b 0x276c121865f0f76 0xf8412fc297053e 0xb3c80d81c3180a)))) (q (q (q (w 0x41660ef82f2a05f 0x1ecc30b86fd0ba6 0x304e62583631826 0x103c817903d1092) (w 0x135c28d886105ae 0x1a4c3398b4505d2 0x97c7d6502f864e 0x3a445b887f07c2)) (q (w 0xb3c80d83bf05d2 0x77c60a89da84bf 0x3eb41f18e690692 0xb5c80d83bf037a) (w 0x6f4609887e837b 0x256c16b840f04be 0xb3c26b902f10be 0x1a4c3398b4513f6))) (q (q (w 0x2fb443541bd864e 0x29ec0de869704bf 0x12a45f041bd864e 0x90c090865f027a) (w 0x3eb41f08297053e 0x22de167901b0376 0x211c0ef80810489 0x1ebc37e84b505e6)) (q (w 0x3a458e83630f66 0x25b416b88b71112 0xb3c01284d714f6 0x13d421585210a9e) (w 0x16ac18b81e5064e 0x22de28e886a8f5f 0x2d143d78a7b1276 0xc9c01281bd183e)))))))) (q (q (q (q (q (q (q (w 0x6f6252831703ca 0xb5c08a90b31ced 0xd246858f428f5f 0x2f8608a88f32166) (w 0x6f407184a50f5d 0x38c5f047af804a 0xe440c883dc97c3 0xc445b88c138692)) (q (w 0x45420788f32166 0x29ec252896d05ae 0x30560718327168a 0x2594685c5171275) (w 0x1ebc60a86930d0a 0xc5c0f28327004a 0x940de903f037a 0x6ec6058fac837b))) (q (q (w 0x2f5c3dd88870f2a 0x2d144b5840f1306 0x146c4b18583059e 0x135c434851d1272) (w 0xc5c0f28327004a 0x268a3d7c1bd1172 0x1bf47a18dcf1826 0xc9c3d9876f0e3e)) (q (w 0x77c2188b6c9817 0x1a4c6c982d7022a 0x135c60584f107ee 0x249418b81e5064e) (w 0x943d780e3037a 0x302e0dd8e3e8f5f 0xc9c0de87af2045 0x3c7a0dec31703ca)))) (q (q (q (w 0x38220f2c417082a 0x28543e143178812 0x3a5c40247af94d2 0x25f23e1c1210b0a) (w 0x150c3b94c1397b6 0x13f4011855e982b 0x37d417884f109de 0x1db45348a15162a)) (q (w 0xb5c26b83110ece 0x201e40389908abf 0x364e2b185691001 0x28ac0e3902717f9) (w 0x219c45a82191206 0x82c20b8b9697fb 0x2c746fe88849c13 0x135c4c887b7142a))) (q (q (w 0x39a61c98fde9c7f 0x25a473bc40f19dd 0xb5c2ca897d20ae 0x94074888513f6) (w 0x15e44b088b5037a 0x163c1cd855e9d2f 0x3f7e2b690408abf 0x1abc0128e970abd)) (q (w 0x3a5e09081bd1242 0x22140748dbd1be9 0x3f6a6dec5410ada 0x9c274bc0251d2e) (w 0x2a641bf902f8572 0x13c41fb9070a083 0x135c820888501d2 0x26443db8a15004a))))) (q (q (q (q (w 0x28ac45a88670242 0x3a5c5fe89030432 0x3cca820c1bd12c2 0x48482085410ada) (w 0x944b08e9717fa 0x41244864bfd837a 0x21521b9c37315fa 0x187c1b98d152092)) (q (w 0x2ff4802802486e7 0x160c0908e3e90ab 0x302e45a8c0b12fa 0x154471fc5851b2d) (w 0x28ac605888501d2 0x219c5fe88551206 0x21560de80250432 0x42125fec5951e69))) (q (q (w 0x2dac6e74c0b892a 0x3a5e16b81a71bea 0x29a43a783531345 0x1c5c6a883930732) (w 0x37342c089b1173a 0x314c42a4f33836a 0xd7c4d14f35804a 0x3ec47019094a083)) (q (w 0x13d40ae81c32096 0x15e44b081291242 0x41043a64e038a82 0x22641d283ab14d2) (w 0x372c2ad89b10e2e 0x2c6470188850326 0x45407189210d5e 0x936132824c9133)))) (q (q (q (w 0x292414481630666 0x1dbc37e83131346 0x26445ff88070f7e 0xb5c08a88991e32) (w 0x215407181bd0d5e 0x58e79a8903004a 0x372e2a881a91739 0x6cc1c8909707bd)) (q (w 0x161478c88070322 0x4546e5888506fe 0x3cd4481816305ae 0x9426b885501c6) (w 0x1a7479f4163837a 0x63e0aa818e90ab 0x3c62318c6310ecd 0x146c4ad4e03836a))) (q (q (w 0x3faa79ac32b168a 0x385e7388e1707f6 0x35ba7d8c7150269 0x21347ef4d6f821e) (w 0x256a7efd035207a 0x15e47ed5041968a 0xba47ef90032097 0x400c2b18e8c9fbf)) (q (w 0x213435089bd206e 0x1b0c1a488dca007 0x3f7c42f90030b7e 0x97c3508f3510c2) (w 0x3a44444fdf9e2e 0x40de16b8e76a007 0xb5c7ef8e7713f5 0x159c2b78978a0af)))))) (q (q (q (q (q (w 0x419e45e89c106e6 0x415a52eca5d05dd 0x27740b181bd0f86 0x425282bc02505ae) (w 0xf0c33b85d507ee 0x29247a186c303be 0x23cc21890b30692 0x222407184a50ada)) (q (w 0x3cca1e1c1151d2e 0x3dc407184a509ae 0xf0c4b24f33822a 0x302c6df43c39e66) (w 0x2c5427884ef0a5a 0x3d0c3b3876d142a 0xf0c34289bd0722 0x3dc474b85791e66))) (q (q (w 0x2774252905701c6 0x6f4357802509ae 0x2154275416382c6 0x7342f28d510f3e) (w 0xebc1058b9901ee 0x28542c182d7156e 0x20943dd87e10f6e 0x103c26b8aef162a)) (q (w 0x15bc82741bd81ae 0x27760eb8b6890ab 0x6f45ff854113d9 0x942c184a50242) (w 0x16d20dec2191456 0x419c4444c0b8342 0x276c3db8a15163a 0x135c34986710d0a)))) (q (q (q (w 0x28ac012840f037a 0x37f444041bd8432 0x13ec3db8a15163a 0x6f447e81210b0a) (w 0x28ac5a2802509ae 0x13d421585210432 0x2c7483941bd8b56 0x161427d87b7142a)) (q (w 0x1abc26b851d0242 0x2da41a490589ee3 0x1bf433986711846 0x212481e8b1d0f66) (w 0xb5c17484d710da 0x3dc442986930ce2 0x8645158025037a 0x152c8078b92837b))) (q (q (w 0x1ef407b87bf0f6e 0x4841d789db181a 0x135c424903d13b7 0x103c252802505d2) (w 0x28fa5c9cb4510c2 0x70c0ea83e30d4a 0x2e4c85b4f7186fe 0x2134429885f1ee2)) (q (w 0x6f44fd82191456 0x21fc07489da9727 0x129401284d70a36 0x146c47d49db881e) (w 0x27ec4ed8b929ee3 0x37f47b849db837a 0x6f410c8a2b13b6 0x2e4c0de8f351726))))) (q (q (q (q (w 0x276c70d825e93b7 0x9020dec1bd1726 0x29240fd805503be 0x1c7c37e8313026e) (w 0x135c27d87bf0ede 0x97e08a82d701c6 0x2ef24edca7b1111 0x2e4e27a825f14f6)) (q (w 0x9943618b331f9d 0x20944d18a490692 0x15343df8b150dfa 0x13ec1d385410a86) (w 0x135c2c1880717fe 0x3d126fec2d701c6 0x15043df86c30dfa 0x38c26b8bff09f6))) (q (q (w 0x3d0c2d786309c37 0x15e436e83911362 0x135c35086851c36 0x3404002463181c6) (w 0x2c5433b8695104a 0x37f427d8e1b11fa 0x35b431889070b06 0x135c2528b93064e)) (q (w 0x165412f4b938432 0x1d5a680c025037a 0x409c36e8ac70b8a 0x24ec44e86a10d0a) (w 0xd248174f358a2e 0x23cc2a088bd17c2 0x135c79a8edf0bd2 0x1294012811501c6)))) (q (q (q (w 0x23d42f4890697c3 0x3404723851717c2 0x15e408a8b9309ae 0x17a601281bd04be) (w 0x16542a089fd12d9 0x17a447983491632 0x940de825f094a 0x77c5c1425f968a)) (q (w 0x1b0c5248a150cee 0x3b8c2a084310f6e 0xd2407184d71dbe 0x35b428b88f511e6) (w 0x23c45c988fb0432 0x9412f8327037a 0x362400184068bd3 0x77c0fd8e6d15f2))) (q (q (w 0x173c58cca490626 0x17a447e84312166 0x23ec07184f50a2e 0x35b447881bd1726) (w 0x97c19382d70432 0x147442741bd804a 0x78c7f4425f918e 0x1a4c338886c8bd3)) (q (w 0x8bc3b28f4a90db 0x4847584b838722 0x160c12f82031727 0x382212fc2d709ae) (w 0x16547584be18246 0x6f412f89fa9a03 0x3626436887084bf 0x17a41788bf50459))))))) (q (q (q (q (q (q (w 0x3d2c7748be1074e 0x1e543e38d890406 0x1dbc3a186fd142a 0x1efc3db87bb134e) (w 0x135c2c18bd715de 0x30325ebc40f05ae 0x146c4664a5d94ba 0xa4c1384bf5909e)) (q (w 0x2fd41018ab69b13 0x135c12f840f17ae 0x97e16b84a5037a 0x410428d8b4510c1) (w 0x2f5e1bf81d4956f 0x1a744d3877315dd 0xbbc7388e170eb2 0x3054278469d89ae))) (q (q (w 0x269c53c8aef09de 0x2bbe26b87590ec2 0x1ea43b787a50bd1 0x2c5427c47a58f66) (w 0x150c34f87730cde 0x2c7427784f106ce 0x1b943ba87710f4a 0xbc413281e30de2)) (q (w 0x46c091869d15de 0x99626b82d70b06 0x1bf4177824d05e1 0x15441d383ad0f7e) (w 0x9945ff88071322 0x201a126c58305ae 0xd9e0908265875e 0xb5c55b869d8b06)))) (q (q (q (w 0x29e458e425f84be 0x3fac3d2469f8ec2 0x1bf417782f103c6 0xd9a3d2c2d70f66) (w 0x27ea1b3c58305ae 0x148234ec2d70d3a 0x10ac55bc4f50b56 0x1bac32785f895df)) (q (w 0x305612c886517eb 0x19dc35186a50916 0x15b40ea8f3102f2 0x2bbc81a81c31bf2) (w 0xba4065903d06fe 0xca44308687109a 0x3052245c69d04be 0x18b431586a30d4a))) (q (q (w 0x21340e18df903aa 0x2192577c5cf0d0e 0x3cfc351862b091a 0x15042a586c30d8e) (w 0x12943d284ef09e2 0x8042088b968f4b 0xcd41d6874e982b 0xc446ce82ef1ffa)) (q (w 0x1ea43b786fd0186 0x135c2778bff0f66 0x10245cb40c385ae 0xcd62fc85f703f6) (w 0x193e12c864f10c9 0x1a8c352862d0c56 0x30c2a086c30d8e 0x213457788490f4a))))) (q (q (q (q (w 0x1a1c2e78335182a 0x30e26b82d710c2 0xa6c3ac901117f1 0x30c1a4880b05de) (w 0x173c343884d066a 0x30e43084d705ae 0xcd6250849b0b91 0x93442f81210185)) (q (w 0x1294357869d0916 0x30e12f83291456 0xe9c2f48fed05d9 0x1dbc3a186fd1e96) (w 0x3fc4275424d85ae 0x160c25284d70a82 0x9343d987d11c82 0x80c35785831d62))) (q (q (w 0x1b943b882e901d2 0xb5c5f084a501d6 0x9364fd80d709ae 0x1d841108a791c89) (w 0x17a4178822b045a 0x1d9c39d8f4b074e 0x80c16b84a50f5e 0x88408d8d008443)) (q (w 0x135c16b8be1049a 0x30c1018ecf0406 0x6f426b825f1456 0xd9c7b840c385ae) (w 0x4182061c0c310a6 0x12d461b42218692 0x38144ca85a6849b 0x1a840ea8685109a)))) (q (q (q (w 0x97e1bf89fd0ace 0xd9e174903d09ea 0x2b1c1c885791d31 0x1286350848b8db6) (w 0x212234ece051329 0x13bc58e85411c02 0x1bf427682ee8ee3 0x27ea276c2d70d42)) (q (w 0x135c27687b30ee2 0x3f8c2df85208ee3 0x1efc27c45bf8c9a 0x16fc43084ed081e) (w 0x38144ca89bd0af2 0x1abc26b84f50942 0x1dc42158685109a 0xd9e061886b06ce))) (q (q (w 0x1a14276c51d1275 0x1e961018bde8b7f 0x235c20787af85ae 0x2bbe76b86851e2e) (w 0x260a2dfc5bf1dad 0x2f7e3d489a70b0a 0x135c1b38aef0b7d 0x12821b3c0c3037a)) (q (w 0x21d442a86850c8a 0x129c4de44a181d2 0x1b0a2dfc6a10db6 0x122a250c6a10942) (w 0x1e92245c6a10c9a 0xb5c24588fd081e 0x230428e88f50d0a 0x128457e84d7037a)))))) (q (q (q (q (q (w 0x128644a80e910ea 0x14cc36e833f0d05 0x18b463182590a62 0x225451b8ea90d86) (w 0x21d219fc6850d42 0xd2457e82ef0d3e 0x146c32588fb067e 0xb5c24585cf1ad2)) (q (w 0xcfe342889509ae 0x13e42bc8cd90db1 0x13bc3d489a70fb6 0x1a8426b86c30a82) (w 0x1f6c1dd8caa8917 0xbbc3ac89a9134e 0x103c245834905ae 0x147447a833f11fa))) (q (q (w 0x230448386850942 0x135c061836710a6 0x3adc76b40c3837a 0xde44f48f62867f) (w 0x3adc6eb436786fa 0x9c21ddc85106f2 0x48461e448b8a82 0x19cc1b3833e8943)) (q (w 0x6f435783bb1dae 0x3d542f743678186 0x1b6c4de86330af2 0x1e2a1ddc40f0d42) (w 0x23621ddc3bb0722 0x30c1b3869f8e82 0xd9e62c8b088187 0x270a37dc1b30df5)))) (q (q (q (w 0x20c23d2c10f033e 0x6cc7534aef8df6 0x14842678660986f 0x174c2b486fe987b) (w 0x316630f8e411b42 0x38c7074cab8b9e 0x1c7c10e813699b3 0x10c475887bf1492)) (q (w 0x135c08a82d71322 0x184c4c84d0181c6 0x38260fd8bf88c27 0x367438a4e0f8812) (w 0x78410e874f026e 0xe9c1d683131492 0xb5c66c90b30862 0x367607184d7022a))) (q (q (w 0xf41d6820d0cdd 0x3ac44038695162a 0x135c70d89910c26 0x83616b811501c6) (w 0x1e5a337cd9d1a01 0x165430948078ac6 0xf9c79f4d9d821e 0xa5414f83de9c2f)) (q (w 0x18b412c86eb0bf2 0x7540e18df90d4a 0x375c4488b4706fe 0x1ac6ce4e458b9e) (w 0x39146eb88df1b3b 0x174c1be8e329c8b 0x187c738cc230ba2 0x16540c989c29d4f))))) (q (q (q (q (w 0x16541324eb7821e 0x3ade06e8eb684cb 0x38c3d2c5850f49 0x18c2798c0c31d9f) (w 0xde470c4631822a 0x3cd633d86a111de 0x3cfe1bf8379168d 0x26542b385bf2031)) (q (w 0x375c4778891168e 0x1b0c36084890c5a 0x3cd679f80cb1e6a 0x26f42df85312031) (w 0x3aa44fe8e05132a 0x3cfe6eb88ef1122 0x21cc0d485851e31 0x3cd479f837f06f2))) (q (q (w 0x3cd67988bdb0186 0x38643d2c0cb0f49 0x1a1476788ef06f2 0x2f6c0618f350cea) (w 0x6042048b709e6b 0x7ec101896d17f2 0x42cc2bc8313137a 0x129466c83911a02)) (q (w 0x38c5ed811505ae 0x375c47741818186 0x64c2bc8f1a99b3 0x2f5c4ca8873137a) (w 0x340635088e51122 0x34022e2c5c517e5 0x30c66c8e051bae 0x6060c08f3517b6)))) (q (q (q (w 0x2fce16b90b30625 0x3abc49d4cd9822a 0x45444480dd0a2e 0x1a1478b896517ae) (w 0x30c26b81810ce2 0x27f20c0cf3517b6 0x135c27785411e8a 0x4d438b8a1514d2)) (q (w 0x2f5c43880dd0326 0x3abe46686a1021e 0x22fc18e85c51405 0x235c44688cd1d5e) (w 0x6f45ed8f350302 0x18cc00241818186 0x4dc0358d288b8b 0x150427787b30e3e))) (q (q (w 0x367447a4a0391f6 0x230479888fb0a2e 0x60406180e3037a 0x23d403586129b3b) (w 0x30c07188c10a2e 0x60479888fb037a 0x2b1c50187569e6b 0x135c79a8579137a)) (q (w 0x30c07188951182 0x241c3508f31037a 0x30c08781811b3a 0x13aa3abc1810d3e) (w 0x1d0439a4a0396b2 0x1d5c34289071e62 0x336239ac0c30302 0x3adc43a4cd981c6))))))))) (q (q (q (q (q (q (q (q (w 0x23ec66c88d91522 0x241c47e82030e6a 0x1d5c33886850d0e 0x30c0c088c111e2) (w 0x209465940c3837a 0x6062c18991162a 0x6f60618ed711fd 0x6044bb863110c5)) (q (w 0x23a20c0c0c3037a 0x30c47f81811bae 0x6f608788628303 0x60406188ff1dae) (w 0x4dc6658a488303 0x1e7c38a87590ece 0xc9c46882d71fc2 0x1cd6071860b0c1a))) (q (q (w 0x146c43184d70d26 0x6f628d81bc8eaf 0x6f46eb875711d1 0x30c47f818112ba) (w 0x17ac18686d48303 0x1edc3ee882109f6 0x23a41bc833e837b 0x135c306860b1c56)) (q (w 0x14bc3d28862861b 0x23a41bc830d063a 0x135c2c181bd1c56 0x25dc30586090c1a) (w 0x6f634389670d0a 0x257428d8ff710c5 0x6043428977037a 0x30c306860911fe)))) (q (q (q (w 0x6062f482f08187 0x40f20dec66f0419 0x361c435877104be 0x83621586af09ea) (w 0x83212fc6271329 0x13d42908bdb1d9e 0x375c34983290b56 0x27a41698c3c861b)) (q (w 0x1efc38f86fb1062 0x22fc08a85851322 0x14845ed820d061a 0x375c34983270652) (w 0x8362d586af09ea 0x23d43008c2711f9 0x241c3498a2b0a3a 0x834061885317b6))) (q (q (w 0xcfe35186c2861b 0x18c653f863111b1 0x18c43abc7410659 0x4a45ed89070d26) (w 0x32aa106c20d061a 0x27ec42f88610856 0x239c28b8e44861b 0x6f2318c8e5117e)) (q (w 0x375c18686310b2a 0x1a4c2528329064e 0x180451541bd841a 0x95c472463193f6) (w 0x1294300866f04af 0x1a542ee8e2a8cdf 0x3b8c52e83130f6e 0x45446390b30862))))) (q (q (q (q (w 0x22fc28b80e305ae 0x6f4318866f119a 0x12941938dd709ae 0x6f6061820d0d26) (w 0x19be46b8eaf117d 0x3364218821f1491 0x129410fc0e3022a 0xc340de866f0ee3)) (q (w 0x1a4c6eb83270652 0x34023d2c0c3041a 0xc343d288ef1c0a 0x1a4c19483271bae) (w 0x12ea186c1bd041a 0xc34318866f043e 0x375c19384a5037a 0x30c10686930d5e))) (q (q (w 0x8643a08c58837b 0x10c458c430d8b9e 0x38c2e784f52166 0x23646b6863185ae) (w 0x1a4c18688c114fe 0x145c28d885311e2 0xc360de820d11f6 0x38c47982211dbd)) (q (w 0x18044608a7f11b2 0x214c47a830d11fa 0x23c447d851b0a2e 0x6f6061820d037a) (w 0x19c418e83271d4d 0xb3c662420d8ce6 0x7b442442218c3e 0x83475984d710da)))) (q (q (q (w 0x392a0f6c1bd0ce6 0x7b410689fb0856 0x3c5a0f6c1bd0ce6 0x27a4738420d97b6) (w 0x19cc33886af043e 0x87e193831d094a 0x178c2ee8e2b1d8d 0x42cc7a183130d96)) (q (w 0x45407182d71c36 0xc9c10f88d7117e 0x1a1433884d7063a 0x3c6a10fc20d094a) (w 0x23bc7f985830352 0x2b5c342867104ae 0x83430087710ce2 0xf740c88b70861b))) (q (q (w 0xc4c1a483910bc6 0x42cc21882ef1e86 0x19be071811505ae 0x19ba110c2211c95) (w 0x7b410f820d094a 0x22fa106c0c3037a 0x19cc110867115ae 0x7b410f830d041a)) (q (w 0x7e20f6c1bd0186 0x17442e9840304e6 0x180447a861f1846 0x19c4515832b0646) (w 0x1a1c47e88530ce6 0x19cc06188531d66 0x1d5a106c1bd03da 0x2974694421f8432)))))) (q (q (q (q (q (w 0xb5c6fe843111f6 0x230419088d901c6 0x241c2528671043e 0x4a434388fd0d0a) (w 0x6f40f6820d022a 0x80c66c869e843f 0x7b434388fd094a 0x4ca110c20d037a)) (q (w 0x20c03c80cb002a 0x7bc03a830300aa 0x1efc38f8ecf11b2 0x302447d85831322) (w 0x8844608e4b0a2e 0x241c1068115043e 0x19cc33a868503da 0xca476d4015837a))) (q (q (w 0x23a408a8734837b 0x1a1c5a28dd703db 0xc740f6420d89ae 0x178c6df41ed89ae) (w 0x38ac3b387b70626 0x87e08a84d705ae 0x19c410f8ad711d1 0x8344b381ed0d26)) (q (w 0x182c47f81bd10c6 0x5606180150c1a 0x2002061c25f146d 0x28dc4fe84890a62) (w 0x3ae42df864d1016 0x22d47028995137a 0x7b60908264837b 0x28cc0dd85511109)))) (q (q (q (w 0x6f634581bc841b 0x25f410fc2d703d9 0x30a2110c969037a 0x264212fc1bb01f6) (w 0x210c09084b51436 0x154426b8dde84cb 0x22d412fc25f110a 0xa4c2458bfe861b)) (q (w 0x3f7461483dd0196 0x48410f88eb06f2 0x6f44be88b50b2a 0x12264338961038e) (w 0x97a110c0150441 0xc6c24488b50636 0x884475896910ce 0x12f43304221802a))) (q (q (w 0x1a8c69984011a3a 0x34ca12fc5d30ba2 0x28fc12144899a2a 0x19dc12f448b950a) (w 0x97e30f8c231a2a 0x1a74405864d1d71 0x19be32685f88c17 0x97a365c21f10a1)) (q (w 0x1cd600a8937116a 0x1d062a880e91b2d 0x25f445a8d3314b1 0x22d4405836d043e) (w 0x5439a837911d6 0x103c26b87ae8e6b 0x25842c2820c8eaf 0x2912106c4d7038e))))) (q (q (q (q (w 0x8343ab88d31456 0x5443387350442 0x3f7418689608ee3 0xc6c45a8d151a66) (w 0x54433877111d6 0x1d5e3ab88ea861b 0x28fc1f0829f1515 0x8343ab88d31456)) (q (w 0xdb41bc880b11d6 0x219c39a8221061a 0xcba106c015116a 0x1c7c61b42218432) (w 0x161444c430d8f66 0x32c04b907a865f 0x25c2c28960812f 0x386a04bc57909ea))) (q (q (w 0xcbe4b7832f022a 0x1e823abc4cb1e51 0x1dc60098009001e 0x1e9652490791345) (w 0x2dac17a47af8e5e 0x1c7453c8fd890db 0x1d643b089a71fc2 0x1964321880a9133)) (q (w 0x1a8419788ea9467 0x3a4c04b86f8865f 0x135c08a81bd12d2 0x295a04bc06b0252) (w 0x25c46981bd8632 0x83400a897d065e 0x198204bcbdb0e6a 0x54481420d85a2)))) (q (q (q (w 0x261c3374015812e 0x2d1204bc68b04b2 0x19044bc432f865a 0x190420d466f8c7e) (w 0x1cd614886588837 0x22024f9c9f30659 0x1a4a0eac95b03aa 0x192432b49f393e6)) (q (w 0x1cd614d8734947f 0xf2c51dca3b1715 0x1982522c39d1562 0x174c2288a5784da) (w 0x173c6d08a599ec6 0x2a162e78da1160e 0x308a545c2730ba5 0x187c33886731c76))) (q (q (w 0x296652c85d0960f 0x27ca58cc1a710fd 0x2c1c00a83bf200a 0x27cc520832c93e7) (w 0x541df8b070d26 0x3d8c52b85d293e7 0x1b042b386771a1e 0x10252bc61f0d8e)) (q (w 0x9b42e94b8b8692 0x1044be4c099ec6 0x343c51f88009853 0x19dc4e0856f0ace) (w 0x295c1c38afd1ec6 0x237252bc8b50c3e 0x295c44280e906aa 0x27cc4758937002a))))))) (q (q (q (q (q (q (w 0x1a8c2b386c493e7 0xc5e0fd831694af 0x1bfa61ec40f1ca9 0x19dc2e885d31c6e) (w 0x5262cc61f1846 0x40dc4ad4caba00a 0xefc655832d0a36 0x187c7208a85002a)) (q (w 0x23ba662cb070d26 0x146c4728c3d0776 0x20b4300832d0406 0x1a4c5428cc511ce) (w 0x135c30f8e41160e 0x27cc2158015077e 0x2a1481b88ce8777 0xeec45f861f1c82))) (q (q (w 0x23aa1ddc9f3002a 0xeec662c9611956 0xbd40ef85d29997 0xd5427787b30dfa) (w 0x15042b6888501d2 0x135c6118a4d0cee 0x324266cc61f002a 0x19dc7b14c91881e)) (q (w 0x187c2b683871382 0xeec4758ccb19b2 0x180420789709a03 0x78c3ed8d9b12d2) (w 0x29bc3d481df03c2 0x13bc33582db05b2 0x135c2a08dbd0d76 0x187c00a892112de)))) (q (q (q (w 0x2a2c1c446bb99b2 0x1aec4e086770d4a 0x336430f8015077e 0x3404475888501d2) (w 0x27cc1dd88d31996 0x1940d882308777 0x1aee37790308463 0x1afa4b8c6a513e9)) (q (w 0x524f9c62b0ade 0x2c5c27d49f597fa 0x2a2e02c813894df 0x25c636189710d8d) (w 0xce41c44b1795fa 0x18b48298b808713 0x2ff616b8df49703 0x1c52665c3a30da5))) (q (q (w 0x15b458b4cd99d16 0x35b60ce89fa9a03 0x5d26c3c1e105d9 0x28ec546427b84f6) (w 0x31c29e84e69477 0x14f60918c14818f 0x42d260ac5a31dc9 0x7744ee4d97863a)) (q (w 0x245e1f5891693bb 0x3b26cec4dd1df5 0xf9c37140ed894a 0x36f62528f388dc7) (w 0x1e326fec6af2011 0xc6482e478d87d2 0x386e18c90149c0b 0x42aa494c31f1251))))) (q (q (q (q (w 0x68c68f4e3b83b6 0x2d2e2ae8b4a9a3f 0x106225dc4bb11d9 0xfa43b9441987d2) (w 0x7961f481e48ee7 0x1ef2706c10d1c19 0xc6481047bd8246 0x39c648b8ee69c8b)) (q (w 0x27a1f3c3e71175 0xe1452a409f8566 0x6ae08781aa9177 0x4252749c5411739) (w 0x3ba420c878d07fa 0x2fe458481fb006e 0x15ec38a84091352 0x380c4df8b710b02))) (q (q (w 0x14744b2886b036a 0x5449d89770a2e 0x3b542e786870bb6 0x3a4c74643fd8b9e) (w 0x32a60358ca89d27 0x2fe42fb8c9518b1 0x1c544d38dbf0812 0x173c21586871952)) (q (w 0x3abe1918b449d4f 0xff426b8ea710d6 0x3aa44034ea7984e 0x19342908adb13fa) (w 0x29ec6b483230c96 0x3a9c46b888d0b9e 0xeec27a83fd0856 0x372c2a08fd487fb)))) (q (q (q (w 0x2592403c1b5173a 0x135c08a88070a2e 0x24ec45b893b002a 0x1a4c3398e4a900f) (w 0x13d41cd84a0916f 0x80c403842b0c02 0x128600a896d11ae 0x3a4a403cfb50029)) (q (w 0x15e478a89bd053e 0x256c4568e03036a 0x1a84342801509ae 0x26a45d94e4b822a) (w 0x2ece2bc8715137a 0x45400a8e031b9a 0x3c5432387fa9c07 0x22a43508e250af2))) (q (q (w 0x1fee34282031c06 0x69c78c8579106d 0x1b0c530837110fe 0x80c70187fb0a82) (w 0x1a1400a83bf1c96 0x145c49947fb8d42 0x26fc5d98f189c4b 0x80c28b8879034e)) (q (w 0x4543fd8a911c4a 0x2ece3508685002a 0x15042a88a611091 0x392e26b8d3e9c4b) (w 0x27e43508e251c7d 0x23324fccbb310b2 0x231c42788070a2e 0xeec1fe84a113f2)))))) (q (q (q (q (q (w 0x1544530887893f3 0x27dc28e909d0a82 0x1a8400a84d713f2 0x27e61dd83fd0942) (w 0xa7c7468541173d 0x381c78a89bd034e 0x184c45685ab0af2 0x1ac08a8ebd0ff6)) (q (w 0x1a8434284d70d5e 0xc8c53d47fb802a 0x1e2a712c8611767 0x103c300878b8736) (w 0x1fec7128e3f8406 0x1fee250801509ae 0x23340d38a9110e1 0x1a8400a880716e2))) (q (q (w 0x201c5d9884e900f 0x27e43fd88cf081e 0xff61dd83fd0942 0x393a250c48f0f19) (w 0x100468e47fb8c3e 0x106c6d08d9b0d46 0x1a1c349861f0ff6 0xa5412c441b8b9e)) (q (w 0x12f475a86610cae 0x345443288078cee 0xe146968ea30d82 0x27e630f851d109a) (w 0x22da1fecbdb07f9 0x10ac4ff4e258646 0x393e7f08f3293ff 0x54746ce0d11c9)))) (q (q (q (w 0x25dc1e188ee9d27 0x17f40fd8e030787 0x6d45b885cf0812 0x3a4e34380151d26) (w 0x3a9e428900510bd 0xff419580151d26 0x135c16b8e4e9d27 0x380c2f180249c9f)) (q (w 0x23bc47488e70d0a 0x37345b887151c9e 0x3a3408a8015036a 0xcac7498ea7002a) (w 0x52701c3fd002a 0x383446f43c38786 0x16ac4fd80150a2e 0x1f0c4b24e039c06))) (q (q (w 0x23bc49d82d70a2e 0x380e00a8e0314f6 0x12f625e86490cbd 0x2142727c21f1c05) (w 0x380c4fa8e4f1482 0x276c2a08a609c07 0x29fc3388dcb173a 0xc8449d851712ca)) (q (w 0x135c08a81b52136 0x426c49d851712ca 0x276e1fe80151c06 0x24ec4ed892910d5) (w 0xff4701909b117a 0x1e403f81a493b7 0xc8484d851700ea 0x2b5408a80152146))))) (q (q (q (q (w 0x1e403f8160834b 0x426c03a8083010a 0x38f2042c5ab0642 0x21442c80750bfe) (w 0x276c0d289fb0642 0x2ada042c3fd1c06 0x29740ea41618252 0x3a5c31884310692)) (q (w 0x45421582d711e6 0x1abc25d8015094a 0x5841e186a10d0a 0x383447441618856) (w 0x3f7a0b0c01502c2 0xb5c29085ab1cee 0x10ac27a832b10a2 0x10ac00a88b7034b))) (q (q (w 0x5861fe808502c2 0x7560d880670275 0x1b2a106c4d10419 0xff40b089f50656) (w 0xf0e21588b682c3 0x10ac56a808502c2 0x1b12042c3fd010a 0xdcc67941618cee)) (q (w 0x33121fec8b51bde 0x157c7ed4431810a 0x23ac21885ab0242 0x214490896f0d5e) (w 0x6744334431802a 0x157e0428c128977 0x38dc32b864315b5 0x17440fb8407098e)))) (q (q (q (w 0x18c630f85cf1b36 0x2ffa365cd210bd9 0x157c09086a1214a 0x2ffa479c0850862) (w 0x157c09086a11cce 0x1c744df89fa93b7 0x16146b68a670eda 0x15e46f689690406)) (q (w 0x157c350801513b6 0x18c44b449f5810a 0x48447986f912c2 0x10ac0428431116a) (w 0x37b471f896891e7 0x135c4fa88f30af2 0x2142af86a1002a 0x16142b5896091e7))) (q (q (w 0x157c45a893713b6 0x21447988d30862 0x45407f88668ad7 0x25a47a48dee93eb) (w 0x27d44ed85791bda 0x21447988d30ad6 0x2162af86a10862 0x1c52218c1a70269)) (q (w 0x78c178455f95d6 0x23ce51d83ca8ad7 0x276e0d781b51091 0x25e44facef32145) (w 0x25e606e80e1094a 0x38425289f51111 0x192412c49f581ba 0x187c68a88068c93)))))))) (q (q (q (q (q (q (w 0x3a8c4bc88079846 0x544fa83851a5a 0x11a4795497985d2 0x1bc462f834908ae) (w 0x39c0d78a45082a 0x218442482031caa 0x48c20d861f13f2 0x160c851839d0172)) (q (w 0x25e4431884f10d6 0x257a20dc4a5002a 0xe146968ea3100e 0x428a20dc41b20fe) (w 0x22f44268807822a 0x106e00a841b1152 0x4546d7866b172d 0x21420d83ba92f3))) (q (q (w 0x1940d88b7a8837 0x28ee1c28c5893f3 0x27d600a82e913ea 0x27d64fa89ff10b1) (w 0xeec4fa8a3b20fd 0x147420dc0850836 0x27fe0318dbc93eb 0x106c4fa8e250775)) (q (w 0x15422a441b9826 0x16d423586e288ab 0x213406e886e93eb 0x14843238ed890df) (w 0xbe44378d170bb2 0x308c53d8ab306e2 0x21427a86a10c3e 0x20da51dc41b0776)))) (q (q (q (w 0x2ecc51d4a5d8d0a 0x400251dc41b0776 0x1b7a55bcebb052e 0xa4c6878aeb8a62) (w 0x180432c8657126e 0xa4c5754b7b8c8e 0x187c78e86590ae6 0x2b6c3238ab31382)) (q (w 0x1e2a559c6a11846 0x2dec5598937081e 0x2b6c55b89690406 0x135c30f8c231382) (w 0x234c45a80150d42 0x106e51d841b0776 0x1e2e2e7864b1ad1 0x21c24bac97510b1))) (q (q (w 0x3be251dc84f01ba 0x29be2ca812114de 0x30ea260c4c10b91 0x41f255bc2030c02) (w 0x106c0428d5917b6 0x2bae20d851b0776 0x158c341801309cd 0x9644fe8ea905c2)) (q (w 0x35a475a864d15b6 0x1a1435085cf0f16 0x381c06e88608c9b 0xe6c0908ab70c9a) (w 0x13d44378a3b12ea 0x542d584d70d5e 0x145c3508a910d92 0x2141dd8aeb0a36))))) (q (q (q (q (w 0x43c622464d8836 0x2984814869512fa 0x15b400a88eb070a 0x135c433907b01c6) (w 0x21be326841b010a 0x1eec3b787e1192d 0xa4c36f4a3b8f7e 0x168425f86450cba)) (q (w 0x37bc51b8d9315b6 0x27da530c61f116a 0x80c5374a918b56 0x10ac3188969156f) (w 0x135c530897d1522 0x21bc46988b50836 0x1dda1ddc3bb0c9a 0x42b220dcf7d1d16))) (q (q (w 0x1dec4d489a70e32 0x34ac6ae46318eee 0x14aa326c39d0c6e 0x1c0c0aa8071014e) (w 0xf437486e50e42 0x3bfc53388ab0312 0x1c543e3876f0e5a 0x13ec74582dd0f7e)) (q (w 0x86426b839b0f86 0x540d1903d02ba 0x34407090350b0a 0x38c1dd88db021e) (w 0x3f6c4284071810a 0x21481a8585002a 0x62421580708313 0x3c32038c4f50a42)))) (q (q (q (w 0x16842cd88150026 0x279c34288370c56 0x2f6c12a86af11de 0xefc07188911a02) (w 0x40f4038856d002a 0x69453d4189810a 0x5428b885910d6 0x87c0c480710776)) (q (w 0x1474038c18910a2 0x69653d893a8313 0xeec038832b116d 0x1e41f740718312) (w 0x363c40f80750806 0x214065832103b6 0x69203ac3bb00e2 0x1d442c8931100e))) (q (q (w 0x541dd80710642 0x1d42158ad480eb 0x24a203ac3bb00e2 0xeec56a832103b6) (w 0x1d403880850196 0x1c61dd80711652 0x219a03accab12c1 0x1d20c4c071100e)) (q (w 0x3fc0c4407580e2 0x23ac4b083bb002a 0x41ea00ac07100ea 0x544be80ff07fa) (w 0xeec042807511d6 0x15b44e0401580e2 0x21400a80e9110a 0x1c410f897d0d42)))))) (q (q (q (w 0x304a03ac07111d6 0x283483d83852052 0x1c41dd8219010a 0x37a200ac075002a) (w 0x1d41dd80850196 0x3fc1dd4015802a 0x1d4042801520f6 0x32cc084401580e2)) (q (w 0x11ec20340718b06 0x191c32b40758892 0x2acc61184cb15b6 0x25a042c61f0d42) (w 0x1aea04bd04904a6 0x18fc61940ff81d6 0x6260ec81dd117a 0x4d2129c6770d85))) (q (q (w 0x187c52c42559332 0x2a1472043bb8b9e 0x262409a43fd8c3e 0x14ae30589fc8893) (w 0x9c2305c4cf0cbd 0x2512138c3df057a 0xf8a35dc5630ad2 0x35e2381c3dd1b12)) (w 0x317c62f0b2a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,1121527164602957921),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,16979255381),(18,6235476935654773530676),(19,846777897163235461),(26,59243416400319521383055493),(32,572010483352567861),(37,128450951049373550557331463),(43,10330320810210796642311),(56,1062268010808539364670174339093),(58,114912321380484),(66,1148557006690754722),(75,5172603778213680792077685275041954),(79,4505186139058222038194041398178581904028254214),(86,7047444454062500708488),(96,12544200348019135275027),(97,9408978994413287473314),(98,12081062043),(99,14363025563),(102,168797668150216573936684183442075429158916),(105,262463237744553761983627837444),(106,123615801299341883471872004),(108,10330320812410021150725),(114,144294679032498808326202026140991415001134),(118,15717068780756244143063044),(120,13208337187768711176199),(121,1116979029519540358),(123,38387232159450403762200638),(127,17613995112394178188941906138840055814),(132,8701468188776658409987367395074069),(151,1117016417478754461),(152,11474018942780788867080),(175,210469454010749894714980565017),(176,1139540463332327612),(177,6235476935654773530689),(192,3457034754751937715054166334824410208079593478),(196,15503483006),(199,47525620721578902731620965680362438670),(210,1121506270727094344),(213,436899747228958745),(222,1148557006153883817),(230,15089819494550180372486),(231,228702781145113),(232,4612122914324513988628),(233,1144044063160664238),(234,10330505479785952739345),(237,101167217795220),(242,262474421489161483201370275844),(243,1315079681783144452),(246,69824827531314),(252,810742502202318980),(262,129757472956561),(266,9187586565073077551230),(267,126455515504774),(271,69824827531317),(272,1116994422614433833),(280,257511174986999933356833144849),(283,15168282788),(294,99135754568056224505733137),(297,139103456428220),(298,28412966809682178847457300),(299,1121495269704794164),(300,102266259734690),(303,1139521219596877986),(306,5030394137756847982577704327782432),(307,15385147558008279416877),(312,626464157919780223449618972817),(314,98967322140813),(317,71636972226331059244212378),(323,1648378493358686257),(332,4611978786491584528416),(343,12986944727638283100177),(344,9298059812248247607377),(347,11216408561937858002960),(355,77076142290422957662797969),(371,102266662445202),(382,9334881263145278742681),(389,15237560097920201842711),(390,12581116329975435395089),(395,127001042673703),(407,9187518985786476527768),(410,1013430876330582176),(413,9298023808193998979227),(415,139102986657980),(417,1148555905367113890),(418,105015844151461),(419,1108009767241474203),(434,262462633392378466706752110620),(435,609138741169542762574323712134),(441,1139524516520935581),(449,9408978994413287415970),(452,7084410015749225414812),(453,11806208974137992675345),(476,17047224511),(477,1139537712808100008),(481,139104932528201),(498,80273342496835),(499,4649878254950370722153936976344067719521517574),(502,26374619235),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(510,139103724535976),(511,1459208065542299652),(515,112163609419908),(524,262474119257666047147497807878),(525,29319919505389520752607257),(526,140203236450505),(531,963883583378350214),(532,1035941177416278150),(536,10330469431197724491796),(548,1589788262325731348),(550,4685909890618882236441),(551,4612235510912603635741),(554,936859236700815369),(555,15053020595190753755202),(557,923326993851793540),(559,77078356160925530878091426),(560,932334193106534532),(562,986377388634980484),(563,80273342496875),(572,126034501605920164077404172),(575,15973589168),(580,1139516821214732450),(581,7121280983148990349448),(585,13208364209364596580390),(592,30830597097011191943839748),(594,67),(603,262470492148165809933201719312),(605,136349642924065),(606,113812943798447),(608,8302034753246746378385),(614,16980598980),(627,119861130453138),(630,1144051204818452552),(661,9408979015305954599074),(662,1531276106215890964),(663,1112492474403037332),(668,1261043631469543432),(670,3210102804130436554759),(671,941322149498200156),(675,12987079838376621506589),(687,154484739457046),(688,2150158272886700134584118252052486),(693,11363433067675876753413),(698,138553499295900),(699,12986944728737324933137),(723,77078356160942575187574974),(735,1148557009710866622),(738,1121523315975774305),(742,1535745066797269000),(756,51510160965148391581751650419803832326),(759,13208364209916567142441),(760,462801633109047799366691630839095225655302),(761,11806479192864883712025),(762,562996686222671901),(765,130857387475110),(767,99517144965267),(773,130855374028945),(775,1261021641035620360),(776,10330559516384411435016),(777,28412966877232324765974536),(778,1121514514916573208),(781,200119438647340),(782,200118431744044),(791,14094852773211485511702),(792,11843201526082977316871),(797,1648378493358686254),(798,1648386740299874350),(804,1076474122878681250),(806,4685936917165254262831),(807,4848067889464883355353859535077400),(809,1144045712428351662),(823,1076487319165960318),(840,7563957791726800871560),(845,1711436585125814331),(846,1148557006153965730),(847,1139547607807819828),(853,9076816018191502762162),(854,9076816018191838306482),(861,1139534415615606868),(869,11474343244840013709350),(879,140203706269886),(880,126456656355462),(881,2804229396311381688324),(882,1751936540138848260),(883,1769950938648330244),(884,1787965337157812228),(885,869298093920936096),(886,126033542186047456325828627),(887,1823994134176776196),(888,1842008532686258180),(889,7748447747163028619411),(890,2810165),(891,29319919527889374464344072),(892,3800452665382795550742),(893,10330613552982870114321),(894,3547445),(895,112163609419941),(896,1751958533056086060),(897,76472675527315822027751584),(900,3350799),(901,3481873),(902,1769972931565568044),(903,119688268305299409180672066),(905,13208337187768711561257),(908,3449113),(910,3514649),(911,3547417),(913,3350811),(914,3514653),(915,3547421),(916,3383583),(917,3514655),(918,3547423),(920,3252517),(922,15839125671),(923,252559716987521837668862312452),(926,13023869716791220813832),(927,3481897),(928,3579091736499086336029),(929,3547433),(930,13758963876),(931,14942340130748496445506),(932,1783483730447679532),(933,26643054691),(934,1819512527466643500),(935,1842030525603495980),(939,139103322054832),(941,15384967400829044949012),(942,38386973855493776128655380),(943,139103322087600),(945,421967749342159461738097653846165642330116),(946,2548009),(948,3449143),(951,3547447),(952,981897982156275784),(953,262470492369558262365773406226),(954,27381252195),(960,3547457),(961,140204444229813),(962,1265559329550417942),(963,16980148388),(964,3318085),(965,140204444541135),(966,30830486416546749686530052),(967,631425893818114609917518667938),(969,3449161),(970,3481929),(971,981897982156013608),(972,274854729019115366590001463342),(973,14610298737421724516418),(974,3252585),(975,1878068121400131634),(976,900800198816596040),(977,80273342496852),(978,93098061391700600899706884),(981,257506036793998641153001570312),(982,4612100396326377136148),(983,117277168079803543099482116),(984,15973351505),(986,1400652473018236948),(988,38388006895679902000398401),(990,3837386685927465140231),(992,1783483730917580844),(994,864771401797632064),(998,15827743314989084311569),(999,1134987379439861884),(1001,1143994578694602878),(1002,963850593599782998),(1003,1035908187637710950),(1004,684627416702812184),(1005,3383655),(1007,3449191),(1008,3481959),(1009,12544348973408069525524),(1012,1008886589873487968),(1019,1148555359436914878),(1021,1139548159846326453),(1024,136354073264332),(1025,1860053722890649650),(1026,170430141308978),(1027,4685909891720541642777),(1028,14131746243216962732054),(1029,1139516821281816738),(1030,76169411014207791055470740),(1031,15973753037),(1033,15385147558010427047996),(1038,170432825442329),(1046,8486403092793753395252),(1050,140201625723056),(1061,1148557008100319295),(1066,9335047910077265846336),(1067,983027757818548728225922727940),(1074,981897982155882520),(1078,1265544484197007380),(1093,139101979811997),(1095,140204444541112),(1097,1148554809681100897),(1099,1176501089039917271056484411686916),(1100,765073241551257452059516149780),(1101,1148555360644874430),(1103,8301958157414907936913),(1105,15053034108739421585474),(1107,1148544912331382946),(1109,1288081174836748302),(1111,14021056788617746849869),(1112,170430141308981),(1113,572017632325673008),(1115,139104932659384),(1117,1139511872942481555),(1122,9408979025201693687970),(1134,391848905736101908),(1145,314465182133603519358027694100),(1152,121509458256037),(1157,9408708773486836179104),(1158,129756265054383),(1159,11843278096073809510436),(1161,11806353092076257116189),(1163,32039670540121858879045636),(1164,140201692881072),(1165,27808430103891370167156756),(1166,1585320401323089945),(1167,27808430103891370167140360),(1169,136349240836228),(1171,3579051193653321211912),(1173,15384967400829514850324),(1186,119860593524820),(1193,981902380337037398),(1199,1008926177124515936),(1208,1139531664621682850),(1210,7379400274594278998037),(1212,31435871731117794965897241),(1216,175926223011869),(1217,12618036868861838114889),(1218,12618036870511105556559),(1219,1040433780048076967),(1221,2398355979149968146454),(1222,1720444885033271358),(1223,210015244755038),(1224,1540282755446382614),(1225,114860497212369227316109380),(1226,1148524020670759074),(1227,1720444882952806462),(1229,28412966809682178847457288),(1230,436896997308571656),(1231,1540284404713701401),(1232,11363577188362316300313),(1233,1387155418501259289),(1234,869294245831483545),(1235,3383639),(1236,3383607),(1237,2547993),(1238,154485544861718),(1239,2287634973514098982932),(1240,3136225744846726570006),(1241,210015244755041),(1242,3416445),(1243,37782916796576829731733536),(1244,38388006945224996063715360),(1245,421971238626495623837598853285389619216388),(1246,1148557009710989502),(1247,1261055726567235604),(1248,16980590812),(1249,28412966877236173258014740),(1250,1008928926910218396),(1251,1589840493758890006),(1252,1544804497485185046),(1253,9150274186628532019249),(1254,1540282755446104086),(1255,170430141284405),(1256,140204713017564),(1257,1531274456680013844),(1258,3383679),(1259,38388006895682650913644604),(1260,172884213733421723996520405304915589038133),(1261,702645111263600673),(1262,2072739),(1263,11363464594523139842073),(1264,11363568183911840456729),(1265,12618144960200697258009),(1266,101715093749800),(1267,8707854093673433104436),(1268,130304208502836),(1269,15905816660),(1270,139104932823224),(1271,136899466002504),(1272,5637734424),(1273,139104999809181),(1274,58487999441028387955943174269621551108),(1275,10268442696),(1276,19647332181198187853430801),(1277,6443040792),(1279,1480744659223180397313852478398470),(1280,37783433354935644885319712),(1281,12544848946634322255954),(1282,1589822351347335190),(1283,38388006954232195318456352),(1284,1724931989905735712),(1285,1544781406935744532),(1287,3121461),(1288,13245226163519336554518),(1289,2548021),(1290,3416405),(1291,38386973832974677137661972),(1292,16980394180),(1293,12654903335411828523040),(1294,29319919527919614859722784),(1295,3514721),(1296,1445708812874547232),(1297,1445708813008764960),(1298,19647332235247982129479712),(1299,11400380605617169367072),(1300,1878030185027371028),(1301,101709120864280),(1302,3449173),(1303,115465033918161135642271766),(1304,1927609368179343420),(1305,76473265994265715688210594),(1306,101715093651496),(1307,140204713017532),(1308,1720444884831944769),(1309,12654934865555545899046),(1310,2629943),(1311,129756332417199),(1312,98966314745908),(1313,869299742986715220),(1314,4685896368825353682976),(1315,227053312294950),(1316,1387155418031357977),(1317,136905774579798),(1318,16980345020),(1319,139104060145843),(1320,1950111969327956028),(1321,262470492037476332793191841836),(1322,846777897163399315),(1323,1139540462795194525),(1325,1139548159443738805),(1326,9408979025201693458618),(1327,3449175),(1329,1787965337627713540),(1330,689132662241525788),(1331,170430141308966),(1332,3416373),(1333,139101979771037),(1334,1265544484197122068),(1335,69824827506726),(1336,25692699239112873404039188),(1337,13490135126),(1338,10268360776),(1339,29319587432472643843104788),(1340,3514709),(1341,17114800312),(1342,9297843613625530097688),(1343,136905707921577),(1344,13154754724),(1345,869295894495002760),(1347,1720444883154198590),(1348,16980492496),(1349,10330361346455935041543),(1350,19647332235247982129446932),(1351,1585320401255964704),(1353,115465033918152339079282710),(1354,703187724824897537175839735820),(1355,869295894495019144),(1356,9334921797191997825177),(1357,13154230309),(1358,26296534932603932594405401),(1359,37783433305389451108917273),(1360,14020097521897922011165),(1361,37783433282889047305846804),(1362,38388007008281438160666684),(1363,38388006873149807557754918),(1364,15168315597),(1365,1121498017678393368),(1366,1396185707835703334),(1367,1855518784765788192),(1368,4685765761686709780512),(1370,257511175503540295367743766536),(1371,572013783364026409),(1372,1387154318989631508),(1373,1585320401457348673),(1374,77077322904561673680732317),(1375,1724930340168548422),(1376,1441221704109391904),(1377,1441221706257014832),(1378,257520848090832965900962103304),(1379,1148557009711120606),(1380,3137847),(1381,38387896242242555199627289),(1382,170430141186086),(1383,14020088513049064480837),(1384,4686036011752367030332),(1385,900803498021822473),(1386,136902620913833),(1387,139104999710901),(1388,95668719894569),(1389,1139514621721690274),(1390,3449129),(1391,1720444885033271361),(1392,1927609368179474524),(1393,1531274456545656883),(1394,1878069772278267964),(1395,37783433305411993916112928),(1396,37783433305410893599178784),(1398,169328817643556),(1399,693300828974794783238631137302),(1400,1585336894333091872),(1401,2793801),(1402,1585336894332993561),(1403,29319919527907518889558048),(1404,139103389196452),(1405,170428463489062),(1406,1139514621251829917),(1407,38387896215219308503482400),(1408,32947139699609123953328172),(1409,572024229395562561),(1410,1531305793096949828),(1411,139104798277800),(1412,9076838540037124849798),(1413,109413085282471),(1414,175928370536496),(1415,572025878663102544),(1416,571992889354297352),(1417,314474552489432276285918773270),(1418,3514711),(1419,1139531663682060445),(1420,8264843959344669401113),(1421,1396185707835727910),(1422,12544222866021097578525),(1423,15973613741),(1424,1711437685778513980),(1425,38386973855493775927328800),(1426,572025878662758438),(1427,76167935017930528055935000),(1429,869299193499615293),(1430,292754868647698440),(1431,101716705206406),(1432,1540282755446382662),(1433,314470321470415540720478142508),(1434,1400671166997774358),(1435,9408970004258610659534),(1436,76774685314995785788989478),(1437,1540284404713824278),(1438,3468379737511440990233),(1439,130855776870576),(1440,1337586683192967176),(1441,27808503967456346931142676),(1442,16711999672),(1443,810733700538114069),(1444,6973441285742551375964),(1445,4612068857384486019092),(1446,68310359903299754909147156),(1447,1711498158918287452),(1448,1531291499445788692),(1449,114860497212360430753120276),(1450,11400650838089163833364),(1451,89464347903039054343880729),(1452,15839584325),(1453,4612100396326712680473),(1454,108210298332288151586324518),(1455,15200680126069894455316),(1456,869298644079460514),(1457,851279847053607069),(1458,1711436584052219964),(1459,1265540635704983572),(1460,16980394148),(1461,2531609),(1462,11363577184513824161817),(1463,572003885477265433),(1464,3210116313278843133972),(1465,1860056471401144342),(1466,572010484694687769),(1467,1878051627853185044),(1468,1139548159443697837),(1470,756683907134595081),(1471,29319845686869884097691656),(1472,139103389319341),(1473,472924530878593241725456924680),(1474,1396172513494769689),(1475,1540340480477945881),(1476,864776896871931929),(1477,851250155071479861),(1478,2287567419519688425480),(1479,2793753),(1480,12544222866021097775172),(1481,423386199231971366),(1482,12987070831177568067609),(1483,3210102802481169088534),(1484,7748766872050519959116362566647870),(1485,19647332235236435579535368),(1486,27808430166941764950343700),(1487,227806659927586938473215590408),(1488,136903627645097),(1489,170427658059801),(1490,154484739457049),(1491,1261030437799796743),(1492,2629913),(1493,1396172513696096278),(1494,10921215611965601529864),(1495,1148557009711120574),(1496,12618144956902162473030),(1498,170427859386390),(1499,10330415389651463372805),(1500,628938222985889196022277251094),(1501,1441221704109490208),(1502,139652338819167),(1503,1855536379099578400),(1504,1445673074249875464),(1505,572025878327517244),(1506,1540278906014556182),(1507,19647258394216945212899336),(1508,4686035995257544867872),(1509,153933775577096),(1510,175926222913568),(1511,1585320400987488321),(1512,1711436584052031539),(1513,170428664692761),(1514,1544788004810915872),(1515,1139548159779283101),(1516,7674606730971398152334),(1517,8523538517),(1518,228702781087782),(1519,12581143382363686453321),(1520,463918595878305799),(1521,1139511872942645421),(1522,1400667318371532822),(1523,26297162157932335048474646),(1524,136905707823257),(1525,58337681387915715420618897),(1526,1144051204818452576),(1527,12544348967910376710164),(1528,12544348967910376710169),(1529,2150150845246021596846513356718100),(1530,609136323133350512640281403552),(1531,12544348966810663755796),(1532,136904701427878),(1533,12581147876616525348872),(1534,1387155418836803613),(1535,3468402264857574031380),(1536,900799093062967305),(1537,869298643609600157),(1538,68009198625294443101831325),(1539,38388006895683750760792096),(1540,1062973768954421416),(1541,12986944728738600452113),(1542,31133234447846165530722324),(1543,210015244755031),(1544,9408708773487171616928),(1545,139654620438613),(1546,1148538315932745878),(1547,76170591335560848140148789),(1548,7121298997547902492832),(1549,1108012517093335079),(1550,130856984846512),(1551,69827377684565),(1552,3579082729299831693334),(1553,16980590780),(1554,126458199326803),(1555,17114800359),(1556,9372062935482716618805),(1557,1148553160883462334),(1558,1022420481855627428),(1559,1022418282630906004),(1560,9408965512751396298927),(1562,127008023036070),(1563,10330613552982870097937),(1564,869295893890195517),(1566,38387195238940657974779945),(1567,38387453479834795660148768),(1568,8301827554674377588872),(1569,9408965512754617917649),(1571,4686035992509906690070),(1572,9408947493955041632418),(1573,12544348966810663952413),(1574,1135011022027219100),(1575,135255904018630),(1576,1720444885033402430),(1577,391859901187923993),(1578,9408947485158747242658),(1579,11438129878859730870294),(1580,16980181180),(1581,138004548583588),(1582,1139540462862368932),(1583,4685909893919564873760),(1584,170428463259667),(1585,981897982156210240),(1586,12987079838376621940768),(1587,1148557008100319422),(1588,12544200348019940556805),(1589,1261025489527668755),(1590,1261054627055607827),(1591,314466089898014508338383159316),(1592,9408956492909435797708),(1593,9408979024651467980990),(1594,170429872848918),(1595,3394583749617892139028),(1596,1720545490481061935),(1597,1396143375027191815),(1598,1589840494832894014),(1599,10330505466592283009046),(1600,170432825565209),(1601,12987070831176964505632),(1602,208924121587772),(1603,208915598762076),(1604,1711436584052031547),(1605,1720444884831576111),(1606,1017921280006226052),(1607,1720444882952527919),(1608,12618144960200697331785),(1609,32038895664264827462058000),(1610,1139542110049312935),(1612,170427591024662),(1613,572024229797994543),(1614,940931148534558564588571697184),(1615,1711436584052072507),(1616,10330559509787811454981),(1617,76473819464162810965336226),(1618,886471457437845056170932953120),(1619,869298644079050780),(1620,10330568534579856220180),(1622,140203236393136),(1623,214020291254243630300654520572190951057104303491694596),(1624,423374102456385561),(1626,905332389907144840),(1627,99135754491495030974652441),(1628,115465402853049207104331808),(1629,11806488233050628382752),(1630,108312969494662),(1631,10330505466592283009044),(1632,1441220604597854240),(1633,99135754568056224505602065),(1635,10920940888539839766533),(1636,114861382656092461955907628),(1637,1720444884026638401),(1638,115465402853036562720612384),(1639,1783486482179801134),(1640,14093884496543492988990),(1641,1144020420103487504),(1642,1441187618108071968),(1643,1720444884026376251),(1644,1265563178176593945),(1645,140204712624301),(1646,1117003217700716560),(1647,1837529677708247086),(1648,14020462341507165143132),(1649,14905446628855839596585),(1650,1711471770773463132),(1651,1724914395572043808),(1652,108202698242201285109817351),(1653,1531274456948449348),(1654,19647332235236435579551764),(1655,391859901523566642),(1656,1535794549719973938),(1657,1139547059999326365),(1658,1139540462862303419),(1659,15827729787694776238094),(1660,9408947485158948569250),(1661,1860056473280430142),(1662,10920940922624901677064),(1663,38386973864499874327928857),(1664,1139534412461129885),(1665,62871780364736985262334088),(1666,571978045544669192),(1667,76473634929162033890295970),(1668,12987449133546267705376),(1669,1144051209650290760),(1670,869295894963937341),(1672,170982581968993),(1673,572025878662660121),(1674,16980082875),(1676,119996218156275477900427289),(1677,38388006895683750760775712),(1678,981897982156251301),(1679,4685909891720206098454),(1680,2941239),(1681,122408425186410819356295234),(1682,119688342092277903713206338),(1683,66796287786463161051414536),(1684,1121520015158870080),(1687,12987070831177568526368),(1688,12987070831176427241489),(1689,106115355779234),(1690,103366442524835),(1691,9076798001593969074199),(1692,869298094524858513),(1693,2398355985747843219478),(1694,614076292537053566372701347893),(1695,29319919527918515347783700),(1696,15384998935374231478297),(1697,1720444885033402462),(1698,114852565098906733662429217),(1699,66498484090639526938181777),(1700,1148555360443285679),(1701,7564052382712339865754),(1702,12544348966810663755801),(1703,136904701190297),(1704,123314344747336099095494722),(1705,170428664791062),(1706,170428664791065),(1707,4021732521227411881988),(1708,139103321890973),(1709,69520282076803788751044742),(1710,1396172513696170031),(1711,1396172512689307655),(1712,421967749342159459622477478531062644752388),(1713,11806208974138261053457),(1714,1585320400517718048),(1715,13208945174268498165798),(1717,14020088513050138124341),(1719,1261055728781828116),(1720,14020088505352483135548),(1721,1544804499364626494),(1722,1148544911525945506),(1723,13960323248),(1724,1540298698834763798),(1725,29319919527919614859411478),(1726,4686035996358868451388),(1727,38388006895683748747452445),(1728,980480550969046753614878007362),(1729,3579082729299630096406),(1730,17114833084),(1731,11363464594523139973161),(1733,188022797295701),(1734,309514329740872988338164072470),(1736,12986944727637813633041),(1737,1139547060267884750),(1738,15168086189),(1739,1139547609687924917),(1740,28413151353713248545513494),(1741,15839584420),(1742,188022595969049),(1743,9076798001593970114583),(1744,15839584452),(1745,15503753325),(1746,15503040581),(1747,15385624957713340080188),(1748,136905171460193),(1749,1540300897388216345),(1750,10330505457795518857223),(1752,1148557009912316094),(1753,38386604889075008240263193),(1754,129757473218736),(1755,1540353673946374166),(1756,4612122917624860639254),(1757,114859759342597481028755488),(1758,15717068780757343856017412),(1759,1540278906820018201),(1760,869298094323605664),(1761,1126036811544150194),(1762,169328817643540),(1763,1878051627853299780),(1764,238046415101972),(1766,10330613566177009647636),(1767,10330568541177731350553),(1768,3210116313278843166745),(1769,12544222866020157857817),(1770,12655038445049581412374),(1771,136905708019893),(1772,1535760461839351828),(1773,140202632265903),(1774,9297920205609078169724),(1775,436899747228958749),(1776,1261037034869596185),(1777,1013431976714305681),(1778,1860038328989302806),(1779,1148544913740783817),(1781,846776247090618516),(1782,140204511650014),(1783,17114833116),(1784,1148548761964372158),(1785,140202833731774),(1786,11363577191111095369757),(1787,257519336601526065335468851208),(1788,1139540463197888669),(1789,139102986444957),(1790,1139518469944688692),(1791,1017923480170299524),(1792,1148557007965921437),(1794,869294245227544712),(1796,136904701427751),(1797,1148548762367180998),(1798,46733606690841),(1799,136904700387367),(1800,240186664340723270208700227606),(1801,4685909895569302102041),(1802,9187325324955051303060),(1803,262470492295739760873408970758),(1804,9187347846801680384148),(1805,9408708771837098868896),(1806,11843246591219194896409),(1807,37781330218939061262090262),(1808,1585320401457348633),(1809,11806353092076256960529),(1811,15680200877151237996552),(1812,129756131041456),(1813,1878068121400131637),(1814,8302034753246813757597),(1815,140203236311206),(1816,11363757346092111798297),(1817,887308094182588581),(1818,2547999),(1819,139101979844796),(1820,846844077627690166491336065044),(1821,6789217066326523355284),(1824,139102986338472),(1825,140204444541025),(1826,7121294492298604986528),(1827,1121519464866627680),(1828,841883854657747412419073966085),(1829,29319919527919615060738068),(1830,1062973769558466741),(1832,10330505461644010897425),(1833,1950128462002274342),(1835,130855843733649),(1836,14093884498192760496193),(1837,1387177408263856148),(1838,8818611126460476784800),(1839,140202632405182),(1840,3468267136524231065622),(1841,1441221704109490201),(1842,175926223011865),(1844,1819512527936544812),(1845,1071986467646464175),(1846,15503753380),(1847,153933775577108),(1848,462804790350056340991316879557594156417028),(1849,828758550046343304),(1850,140201759989950),(1852,19647332203721134262427668),(1853,76473265944715673285705885),(1854,1396185707835727894),(1855,11437553330685716373529),(1856,38387453493361538668937248),(1857,4686036001307006148633),(1858,16980082852),(1859,1008928926910300366),(1860,15385147560759206117436),(1861,1860038328989499417),(1863,14020088513049064284205),(1864,115465033918153988346748950),(1866,123159665246233),(1868,423386199433396277),(1869,563003285574426689),(1870,37783433305411992103944221),(1871,3800466176181677662233),(1872,1071986468787191953),(1874,1261061223655587860),(1876,140204712763580),(1877,16980435108),(1878,11474370266987869519910),(1879,136904701288601),(1880,3468379744108309430294),(1882,139103388999853),(1883,572004987136352281),(1885,140204712976574),(1887,124258237055125),(1888,16711868600),(1889,15237506058024618049574),(1890,68310360011387797246804053),(1892,106115422920873),(1893,8301904132363334844569),(1894,7121298999747529646233),(1895,436896998315434009),(1896,14093884498193632993367),(1897,136905708019881),(1898,140204444541154),(1899,136905708019865),(1901,139104932528281),(1902,74961702850860256047923352),(1903,31133234447846165530746900),(1904,12617996332616565071891),(1905,12618036865013211799574),(1908,170430141087763),(1909,15385147574503101579341),(1910,4686035998008135983121),(1911,1148544911861473446),(1912,85771571437601),(1914,1013431975707672733),(1915,14020088513049064382509),(1918,11363577188362718978073),(1919,1261055728781828104),(1920,1585320401457225760),(1921,11812053073),(1922,17614238560735380151456110419145769004),(1923,136894969708568),(1924,130855843766437),(1925,20605184100368234344513846969725632540),(1927,1585320401323089985),(1928,1319590975911280644),(1929,6247145584145743035067464222392326),(1930,1148557009912447198),(1931,136905774579814),(1932,3468379745756368805908),(1935,262470492037476332790507159556),(1936,9335047910074916995096),(1937,122113314174702019414401056),(1938,1391629878721429524),(1939,7121298999746992775313),(1940,16980246704),(1941,9335115473968086614172),(1942,55617266207344130883035289),(1943,85765463941141),(1947,864795044384989340),(1949,119687567288493311217205314),(1950,170978420686877),(1952,12987070831177568526401),(1953,1396163717401845785),(1955,1108016365720846471),(1957,1396172513494868009),(1958,1950115267661439017),(1959,1261021640901402632),(1960,31132127436007019819221000),(1961,1148555360645005502),(1963,1932073379146440726),(1964,1148555359906750654),(1965,1860038328989302809),(1966,12618144956902162350105),(1967,112163609419925),(1968,126455716831366),(1969,1062973768954380456),(1970,1540282755446358035),(1971,170435509895190),(1972,56494056017969720086977076164397555733),(1973,4685909891719535009814),(1974,103374594950228149008539670),(1975,436899747228983361),(1977,15089914069593136472110),(1978,2150190453584401461496005454520324),(1979,4612122914324849532953),(1980,2576128492272046993798198600974340),(1981,2109610781212689651809977171755033),(1982,11806353092076257017881),(1983,1711436585126027349),(1984,10330568534581466963993),(1985,1396172513494843433),(1986,3468379737512246190088),(1987,4686036005155297206304),(1988,572025878662881333),(1989,15384967400829514850329),(1990,170436315299878),(1991,26296534932597334115295240),(1992,14130777969297078075414),(1993,4686035996358532931609),(1994,1396220894757855257),(1995,262463237744553761984097738756),(1996,170428463538214),(1997,14093884496543895789647),(1998,4021867631414518071340),(1999,2150098845719447346883892655210500),(2000,1000352269719158943043914375200),(2001,12130544221903226470881691335905116169),(2002,15089936610131060293671),(2003,46525129998359798723265975957856714777),(2004,2150098843603384418182525842767876),(2005,1711436585125765173),(2006,58337459990954185596313753),(2007,12986944723789992796192),(2008,1855500640340590612),(2009,262474118076930293647676858374),(2011,14905541226988472623148),(2012,15385147574503235821645),(2013,13208422760010325221414),(2014,1860157076916592705),(2015,14647106643978392584196),(2016,227055460081702),(2017,130868618329269356206637097),(2018,130881604994736979389620253),(2019,119989023840511190087385094),(2020,10330568516986596392967),(2021,63475284052849770200481939),(2022,10330361342607443001351),(2024,945862663279975253389777682526),(2025,1720444884832075841),(2027,732948758678933967724783665156),(2029,423386199433420853),(2030,9335065917328211706009),(2032,227056332455986),(2034,11363487112520941248532),(2035,123315119627687931564097602),(2039,17114652870),(2042,7121289988698641997972),(2044,1135030259721953367),(2045,1540278906820042759),(2047,140204511649982),(2048,17114652838),(2049,9371648620261259255829),(2051,1148556451766411303),(2053,262470492037476332793527386156),(2054,1035947774888738918),(2057,9408708777335999340706),(2059,1148548210060943522),(2060,981897982156111924),(2061,101166882300067),(2062,15168020649),(2063,13154754729),(2065,1135044007644086396),(2066,869298094524989473),(2068,1148557008301424797),(2069,14020088505352482988085),(2070,114859316620739711664037924),(2072,14905446628856040955950),(2073,6198808639032118452264),(2074,8264952076524132671509),(2076,2150158272886700134584116373004294),(2077,2535563671855448907461402672087084),(2078,810733705034899477),(2079,4612122915425703338009),(2081,1071971072939991207),(2082,828755251309977736),(2083,127006747828393),(2084,102266461036706),(2085,1004350551364214837),(2086,1012737713966424133435226759174),(2088,140201692627119),(2090,6678405983748827086872),(2093,9371648620262064889941),(2095,1139548706112372898),(2097,9297974257601169399932),(2098,15089819494548301324294),(2106,1112499071472804004),(2107,9372022476213258363054),(2109,1116978479696093205),(2110,9371648634557662142485),(2111,8264843990133075779605),(2112,269902967459890680502558244892),(2113,1108012517094187174),(2116,29319845718424222372667412),(2118,139103388934313),(2119,905324691513983121),(2124,188022998622293),(2126,436899747228958785),(2129,4685909891720541642774),(2135,309514329408786528776199782420),(2136,71286747986509816996559848368960094228),(2137,770030744179842629739735072788),(2139,1121497472486588440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ca149c29304b1 0xc9c5a247c38746 0x207e2a0891c902b 0x96241bc56d10f5) (w 0xd643a6486f84e6 0xc5c51748f3869a 0x201218bcf5d1bca 0x23dc6b787151352)) (q (w 0xf3a48ec2d7002a 0x24a61a982f504ba 0x4544d389d5062d 0x20544a343178b06) (w 0x2a7248ec015123a 0x23824c4c39b033a 0x251a48ec015123a 0x137c0c04999802a))) (q (q (w 0x12942c183a709f6 0x60616b83130402 0x13fa1fec91d07f9 0x11a4529491d9c1e) (w 0x2836169865e93fb 0xff600a83fd10b5 0x13e252cc1c11bc5 0x333a1f4c3e907d6)) (q (w 0x13fc5178857092e 0x298601f878c89f3 0x2a2a381c1c30e05 0xa344cb4a858226) (w 0x13e627c8a2f09f6 0x209c3b68b150c5d 0x3a42317ce7d0ede 0xdfc3814997822a)))) (q (q (q (w 0x28be2c18bbe8e07 0x2a4a545c1e10451 0xe7473e8dd51592 0x275427c4a918b06) (w 0x18bc47b44f9934e 0x18be00a8115102a 0x34043158bf51289 0x37e40e182530d46)) (q (w 0x18bc197837f17ae 0x2664343893f106e 0xff406d887b1142 0xa7c58b432f802a) (w 0xdfc1298271000a 0x1bec41d881f037e 0x232418b87150f8e 0xcbc54888f7102a))) (q (q (w 0x21ec45081151332 0x9c61fe80db002a 0x338a197c1b11ca1 0x18be1e783cb072e) (w 0x9c440fc01511c1 0x13f42c08a6084e3 0x262447b4a6189f6 0x548148bd70692)) (q (w 0x159c2954a918d42 0x20141c888f70b4e 0x5445084f51e86 0x10d4250452b85ae) (w 0x4e44cf85bb007e 0x1db438e8b15143e 0x24fc0cf85850a56 0x252c43d810f1522))))) (q (q (q (q (w 0x36c13885db002a 0x1a1c1fe80cf01be 0xff640f82719332 0x3ba21ac4dd09f5) (w 0x3be25286e50e22 0x1286374811f10ad 0x2bea26ec4df1ec9 0x216a295c3ad03fa)) (q (w 0x31ea1fec3fd002a 0x1d3c66f45a78246 0x24fc28d89988e23 0x202a4ccc3fd002a) (w 0x2a461f083e3052e 0x2ace194832311b1 0x371234ec69d0b7d 0x4d2575c13516d6))) (q (q (w 0x4540d480db14da 0x269c71c4b2985ae 0x4d438b871514d2 0x2ece08780db16f7) (w 0x4847a18f570ed9 0x210425a8932977f 0x48459a89ce97af 0x2cd44024bf5875e)) (q (w 0xf6a402c2d70242 0x1bea59ac2cf0632 0x26a47de4c33822a 0x210c03389369877) (w 0xc0433d8c22988b 0x93c12883bc98f7 0xdf44ca845e992f 0x30e34280c308bf)))) (q (q (q (w 0x2ee16f80bb1961 0xeda655ced3117d 0x36121dbc24f04a2 0x6047454cb188be) (w 0x1c5453489a9134e 0x21b409d41818e2e 0x32ce6f28fb090db 0xd5406d8a6d1b99)) (q (w 0x19a43654a6d85ae 0x17f2365cb970626 0x6046544cc59ece 0x1b2a0c0c1150b06) (w 0x19724bcc9790cda 0x166c6f644a7894e 0x25c64058970999f 0x4234824890d04b1))) (q (q (w 0x337e30f86770d4a 0x2dea5fac59517e9 0xb740694b7b821e 0x103c08a89789a03) (w 0x1ed47a149798406 0x3a2c38a8efe8f6b 0x2d9e5b38ca89a1f 0x293472086771c99)) (q (w 0x27b630f89c113da 0x33661cd8cd91add 0x4da68bcde50e29 0x16546874d2b8196) (w 0x10247b64d2d873a 0x1c542fd89a9134e 0x4545c6813903f6 0x35b62ca8f849ad3)))))) (q (q (q (q (q (w 0x202a4bcc60112f1 0x12ac22b4d89857e 0x23cc7914d8f8962 0x12c42aa85bc91e7) (w 0x36be15383cc8aab 0x2a4a479c8f30732 0xebc09089c91012 0x30ec3e38f0e9013)) (q (w 0x2a4e1d08dae9393 0x19dc1be83791ec5 0x36be30f89c1149a 0x26fa6e5c2c104b1) (w 0x1a5451c4de38352 0x37a669a88909473 0x1282404c5951011 0x36208cc8570232))) (q (q (w 0x17c5db40d980be 0xd6415683ce8943 0x1b34146863a86b3 0x2ede0c883e090af) (w 0x3efa6fcc3b10da5 0xf43744e038236 0x102427b8cc49c0f 0x1cd639a8a96998b)) (q (w 0x3b8262ec3f718b9 0x64c09c44df89be 0x2e40774e25821e 0x38960358e248173) (w 0x1d4615a87010ea1 0x44c02c84171335 0x2b2c6ea8d789c73 0x20aa565c583022a)))) (q (q (q (w 0x15c2415c1af036e 0x11f42e18d798a6e 0x38f605a817902de 0x13ba71fc641189d) (w 0x38c09a4e4d9572 0x155c1b18ae69c9f 0x399e0fe8fa89cab 0x16ea73bc4730c39)) (q (w 0x6747c74e8d836e 0x2c2c2fb4e918736 0x283c35b4b0b8bf2 0xd8c074855d05de) (w 0x362e2ca8d8a9d27 0x42c274bc3691a65 0x312a751c71d14f2 0x29c2625c0e91bb2))) (q (q (w 0x30626ecc1e307f6 0x158c4e04c19852e 0x284c4d14ea78d46 0xdf43634a139902) (w 0x544714eb38c4e 0x128c32e4eb991c2 0x2df456988c68947 0x183e032860e96fb)) (q (w 0x25164a980151289 0x13ca563c68d158d 0x1c7c070813b0036 0x3af63e48a150fa2) (w 0x3b1e32584211c15 0x3b6609c80190269 0xf44558e3514cd 0x4e47a080010072))))) (q (q (q (q (w 0x1c543e380bb1db2 0x4542c28c3b19b2 0x4e405485ba8073 0x45474587150f8e) (w 0x3b6470381388153 0x1dbc38f8c61062a 0x160422b8d310fa2 0xaac3a4874f0152)) (q (w 0xf2c1e6835b069e 0x3c7a054c1151b72 0x3b6409c8d31007a 0x287c63083150b02) (w 0x1dfc4d48e8b0e32 0x36e405487770ef6 0xb2c05a40a9822a 0x1a1c62748ab899e))) (q (q (w 0x336655988ea989f 0x381e7f780532001 0x115a6c3c3611b0d 0x6c48b4e358a8a) (w 0x4ec27984ef0076 0xaac25b401b826a 0x33ee67d87768557 0x350a770c3550081)) (q (w 0x29ec4a545c58b8a 0x16142ab8af69dcb 0x300c1ee4197832e 0x6fc43d4ee78386) (w 0x6c41c54ef39076 0x1ed616b87b49df3 0x29a44d389e11dc5 0x36c21887170e2a)))) (q (q (q (w 0x278626b8b9c8863 0x224c4bf4efb8aba 0x7640ee85fc9e1b 0x16942d190188bfb) (w 0x4061bb81009e37 0x101a78ec2cf2035 0x174c24280070a3a 0x22d40ee81d70baa)) (q (w 0x75c7554f1f909a 0x175a799c8b91e63 0x3cd60ee81d70c3e 0x13ba79cc0d71f8d) (w 0xde46f44f3f89b6 0x4846064de99122 0x3d2616983e09e8b 0x7760ee81d7046d))) (q (q (w 0x335a11bc2031745 0xddc70c4cd7874e 0x3d5e51e8f7c9eab 0x109a37ac6f51b7d) (w 0xd6c7344335866a 0x387e16b8e1e9ebb 0x3184188805b1a01 0x1c643b481391db2)) (q (w 0x34407086ee8ed3 0x184603586109a03 0x3d961ee834507c5 0x382a7b3c19f1c9d) (w 0x19dc35386a9012e 0x13f204bcded0c7e 0x20244be4e0b8cca 0x93c1da838c9edb))))))) (q (q (q (q (q (q (w 0x43437d438d8672 0x1ec03987d49ee3 0x1dc03e87d49f0b 0x135c37a89a29f1f) (w 0x3ea60718b7a8deb 0xbcc333866d1545 0x6dc1c54aa396aa 0x29a44da902c8717)) (q (w 0x3ec633186b496ab 0x25fc625c3631895 0x25fa7dac01509ae 0x16f27dec0150a9e) (w 0x1c527dfc4b10aa6 0x108471f4fc79876 0x9b413b81d29f9f 0x25e449d41d3849e))) (q (q (w 0x2ed61018bb484db 0x4e25b3c2d716cd 0x2dae08a8aed16d6 0x28927eac6210ba1) (w 0x28841c54fd986ae 0x103c3654a21896a 0x157c09c46cb8406 0x33f27efc05b0416)) (q (w 0x14dc0ad4cfd80d6 0x126431e415b82f2 0x3f8e1a88e668a6f 0xad27f4c4950831) (w 0x1bbc3a9811300ae 0xf2c141874d0e1a 0xcec0bc4057879e 0xb3c11e411382e2)))) (q (q (q (w 0x3f143e441718632 0x11d437142838fa2 0x30402c806b0677 0x36409d816b09e6) (w 0x1c743928a79026a 0x97c62c40d981ba 0x173c78b82149f8b 0x69c06d8a8c842b)) (q (w 0x338c66a4feb85ae 0x12ac66ac74714a6 0x36ec2de8a8f0962 0x26d43bf87d1193e) (w 0x153c38b871d0e3e 0x1ac477b861c9fdb 0x12c4255879b0d32 0x18764da87f10a9e))) (q (q (w 0x1e046dd87c10799 0x338c30e85bd0fa2 0x18762a789b5193e 0x1f242de8a8f1b1d) (w 0x42c37786f10c3a 0x34646368ca118fe 0x18762a781b51fda 0x1444471810f1841)) (q (w 0x23a446d861d11be 0x16ac09485230a9e 0x1f0647585110a47 0x30865498d230e99) (w 0x346a314c6291c51 0x11f480c4d1b8b06 0x13fa298c531093a 0x4544d38f5b1836))))) (q (q (q (q (w 0x363e24185d89837 0xcb2714c06b124d 0x8647f6c6930a2a 0xc6ad4ff18d0a) (w 0x120c493840700aa 0x176442885cf07ee 0x3fc445f8515211a 0x1444470838904de)) (q (w 0x28dc36489e702ba 0x40626adc8ed1d72 0x36c42df85a31b1e 0x279c75c86851ab6) (w 0x224422f88ed0d92 0x16fe4768a370d0a 0x40642d286511e29 0x21cc4f98afd0ace))) (q (q (w 0x22444f38a370b7e 0x23b475c86a10d92 0x194614f82588b7f 0x356e6d88f150672) (w 0x1a4c7f682390cc1 0x356c29886851016 0x224451b85bf04e6 0x1b244f388ed1d72)) (q (w 0x117c79b4d8f93d2 0x356c78d856f1b1e 0x279c51b85bf04e6 0x1a14364889113d2) (w 0x23922dfc8ed1d72 0x3ae42df89e78a1a 0x144475c45bf91da 0x23b26adc8ed11be)))) (q (q (q (w 0xe8c477481f903e 0xd2462c4d8f8b7e 0x4d402d80cc9e2b 0x1c542558ed90272) (w 0x2dcc2dd85b71e02 0x21442c5810d138e 0x68c4708c5f0a2a 0x356c6c7881f11c6)) (q (w 0x236c47485bf11de 0x33476988d8819b 0x33640f88e30d12 0x17346e983f71bf9) (w 0x22fc6ad806b11da 0x17322dfc1a9019a 0x356c06688bf00d6 0x1c6c39f8cfc8b9b))) (q (q (w 0xfdc2ec813b03be 0x18044f485cd1ba6 0x22fc6ad806b0b7e 0x4a481e81a9019a) (w 0x238a2dfc8e110e6 0x16fc428881f0a2a 0x1dbc3ef8b5c8b7f 0xdfc4488fc48b9b)) (q (w 0x40623efc8ed0b7e 0x20c42b382c1121a 0x2bf42a08a210ade 0x6d462c8e410692) (w 0x10ac448851510a2 0x238c2df80cd117e 0x23644768d5b103e 0x34e2066c9e90fbe)))))) (q (q (q (q (q (w 0x3ae447645bf837e 0x33606688e50a1a 0x19423efc19d1581 0xce4330865f04f2) (w 0x19463b2881c84f3 0x2ffa3b2c57915cd 0x153c725481f8b06 0x153c0d58850921b)) (q (w 0x29ec47549e989ae 0x135c2a781aa9443 0x356e34a8ae696bb 0x163428c2b0009) (w 0x399a615cc0307bd 0x310c32f4d8f85ba 0x3b5431f8d750cee 0x145c46f897911ce))) (q (q (w 0x22fc47186851122 0x28841948851064e 0x161468b4c4391d6 0x45426788310df6) (w 0xb4c3238c2a9a2f 0x1bec7ca88310db6 0x37943df87150ede 0x45444885851322)) (q (w 0x238410188e50d0a 0x238c6218c2711ce 0xc9c45f832910a2 0xd0a6fec8eb1442) (w 0x197c80c86470c52 0x1aa43538d33106a 0x1c5457746299122 0x16146fe8de5037e)))) (q (q (q (w 0x80c46f8d170c52 0x239461388e712f2 0x22fc42881151886 0x238c51083270652) (w 0x11fc78d462991d6 0x224431f88931aea 0x1bba577c50d11ca 0x1d3466184130046)) (q (w 0xb7c12e8c930bda 0xc4c67e822f0cd6 0x26a43ed873f0f2a 0x1c5438d83a50756) (w 0x1ac63f8601171a 0x434101851111be 0x239c1df88e911b6 0x1434472819f15de))) (q (q (w 0x1a1465588eb0c52 0x242c7d64c4391d6 0x310c28a88509217 0x242a314c62911d6) (w 0x8042af490b8376 0x310e3368ba70222 0x2fdc7eb84db1e22 0x1c5c38d8a150e7e)) (q (w 0x180481e813b07f6 0x237c470806b1c52 0x2bbc47382030a22 0xca445f88510352) (w 0x14344728a21064e 0x21cc47580cd11b6 0x38944394a218c52 0x2bbe51088e30c52))))) (q (q (q (q (w 0x22fc655c32714f5 0x2fc43d9871f15de 0x18a443988eb019a 0x237c4708a2111c6) (w 0x214466c8a7a95df 0x2bbe47583bf15de 0x40f40d4810f1df5 0x145c28e88e510a2)) (q (w 0x23ac06688e115de 0x2884471862910e6 0xe9c1d683648c53 0x209c2e6882286cb) (w 0x135c0d545cd8d9e 0x14442a7885111c6 0x6ae46f88e11482 0x2632439cec111c5))) (q (q (w 0xebc4774a219f22 0xb4c5954a418c52 0x26d441881910d6a 0x271c41085771a5e) (w 0x153c34b8a41131a 0xca442880cd11c2 0x43431488ef11d6 0x162c475832910a2)) (q (w 0x23ba2bbc62911de 0x16ca520c6290b16 0x26d450f86b11e06 0x29044c68821104a) (w 0x1a5c2bb839107a6 0x23842a7862911de 0x21ca1e9c8eb019a 0x18a447780cd183e)))) (q (q (q (w 0x6ac1e988e111d6 0x28820d5c8eb019a 0x3321e9c583022a 0x23ac31488ef183e) (w 0x17e402983348aef 0x1a1c28b85cf189e 0x17e40298b2e866b 0x15dc47046298bee)) (q (w 0x23ac0d589e68aef 0x2fc45c78ca88357 0x32a45c789d290e7 0x6ac2bb88e293a7) (w 0x15de2628d768357 0x122615f880b0911 0x3f3a064c2e50191 0x18846d049e78d1e))) (q (q (w 0x112622485bc9483 0x1ba2577c58b1995 0x109a595c06100b6 0xc4a597cfef1c0e) (w 0x2e3e33684db1cce 0x2fc6209840d1c2d 0x23921b2c39d06c9 0x6d40544ca98b86)) (q (w 0x1242f187368153 0x45418a8dbf1932 0x1f0406888bf004a 0x13d426b852109de) (w 0x23842d588e911b6 0x28543e8876f019a 0x21443e389a70f92 0x34464c88968f83)))))))) (q (q (q (q (q (q (q (w 0x3054081813518fe 0x124a60ac4090826 0x225a249cd5d0502 0x318424987690222) (w 0x6ac46c88e911b6 0x124c3008cb68927 0x224c05188e7182a 0x238c28888df09a6)) (q (w 0x18cc4288ebd0f82 0x11f42d584630db2 0x1f1c3ed871f0ede 0x327c1e687cb0f26) (w 0x23843e489b51b76 0x14d434286dd0722 0x16f43e887810a62 0x33465484a90a82))) (q (q (w 0x28e0d588d911d6 0x28c28a89c911c5 0x23ac0d588d90a82 0x6ac46c81a31952) (w 0x12a458140a39952 0x1a5c0d588d91952 0x23ac06680a311de 0x11f465485ab0ae2)) (q (w 0x28e47580cd0d5e 0x2392078c0f11abd 0x1a3434e44938b16 0x316062868289a7) (w 0x3c9a298c4cf1cad 0x1694563453585a6 0xfe45c8469d8c8a 0x1b4642b86d08f83)))) (q (q (q (w 0x215e2c384ab0b65 0x336a581c68d19f1 0x2e463468b0308be 0x294a60ac2d31d41) (w 0x162c7104ca98afe 0x332e08688509987 0x1b7266cc1b31ca1 0x35923c7c6a10f1e)) (q (w 0x1ba43cd8cdb8956 0x388a082c1050216 0x1a5c72a410b873a 0x3a455c8b1c9a2f) (w 0x1f2450a87d10dfa 0xd061a082929573 0x101a6afc5cf2119 0x21a2016c02d090e))) (q (q (w 0xa4a243c8d50656 0x4da137c33904de 0x36c43e429396fa 0x35964718b7d90ba) (w 0x41126f2c1af1d39 0x186a6fec0810656 0x1b8a30dc7010fde 0x1b8e27884ef08e2)) (q (w 0x21ea272c4e50d55 0x2f02355c8f706ba 0x21723efc7df033a 0x232a3f7c85b002a) (w 0x2d2a5e0c8c9002a 0x312a710c5f501d2 0x17d44424e2589ae 0x17d64a388eb12f6))))) (q (q (q (q (w 0x38a64a3801512a9 0x3aaa199c3332101 0x240630f8da11202 0x20342fc821116c5) (w 0x7bc75f90751bd6 0x3c12725c31f0b9e 0x3c042db85bb0a8a 0x39562b6878e9ca3)) (q (w 0xd6c1e482630d65 0x4545f283148793 0x176c10a46b389ae 0x2a0e1938a82842b) (w 0x337a1b9c9dd06e5 0x7645484be593ba 0x1c0e2b6870283b3 0x9e2548c6711945))) (q (q (w 0x181c30d427984de 0x328e1b18e208c37 0x1c42199c6070665 0x180467e47118c12) (w 0x8c6159823099bf 0x4624fcc2b313f1 0x454659411987d2 0x11b62368f0a87d3)) (q (w 0xaaa0cbc35d032d 0x1804365424b8496 0xa4e09482928557 0x37622fec5fd1a0d) (w 0x37477d46cb81d6 0x33f60888fde9967 0x2e3a072c24b01c9 0x38ec406424b87d6)))) (q (q (q (w 0x21a407188ec87d7 0x40ac54d8b54901b 0xd5c4da83f709d2 0x2e3e0748dc49537) (w 0x7bc764898702e1 0x36d20b8c5cf1b2a 0x100452049878c46 0x17e41488b0a9a0f)) (q (w 0x1a9c6674b0b8cb6 0x358e1ad8d62999f 0x32b222ac3f708a9 0xa442fc4db59aea) (w 0xa4634586770686 0x173c82381ef1bfd 0x115c2c686d08687 0x195412246d18ffe))) (q (q (w 0xd0c72585d30052 0x5c42e7904703de 0x3f9c3684029863e 0xc7e5ed897e82e3) (w 0x153c34b83c91991 0x20844da88270f02 0x4e408890648687 0x1ffe59586d18276)) (q (w 0x33262c38d2508ae 0x31aa6ecc4b11f5d 0x18402d86f120ca 0x4546bd405b8da2) (w 0xd8c4ef46d1836a 0x100e20185d493bf 0x31ae30f8c5b1845 0x3f5400784231c7d)))))) (q (q (q (q (q (w 0x3f4a211c6870b9e 0x339e0d3839d19ce 0x7dc0f780751615 0x366c2e7868f0bee) (w 0x25d44f040759b42 0x25d642c815d0aba 0x13ec24a82892015 0x269c6df8f430626)) (q (w 0xa2608a82d71352 0x15642a482031fd1 0x169c1898dbf09f6 0x28544d489a709de) (w 0x45426b87170e2a 0x24ca4f0c0e305ae 0x7ec101840917f2 0x26a44d383131b7e))) (q (q (w 0x2c2e08a82d709ae 0x1b8c10e90b31dd1 0x2c2c3ac87a91492 0x27847e4813700be) (w 0x135c484893501c6 0x1b8e00a8939022a 0x4546df8fe909f5 0x2c2e18e8b4489f7)) (q (w 0x24cc188839b11ea 0x237c08a83130406 0x24e26ffc9370dc6 0x3886498801516ba) (w 0x25d446f81911c35 0x227455e88791896 0x2af600a893909ae 0xc9c55e81ed1275)))) (q (q (q (w 0x24dc710839b11ea 0x4a41888dff118e 0x2b5449b4dff822a 0x17846b98dbe9c37) (w 0x386c46f45e38bc6 0xf326b9cdff05ae 0x34046718f231eba 0x1c7c3c08a85137e)) (q (w 0x17c0708136937f 0xc241e48e66950b 0x37fe16f82dd0cce 0x1b7a149c0cb0525) (w 0x191432f85d5068a 0x13ac23483f70ee2 0x3674387879b0af2 0x2c542688d191322))) (q (q (w 0x10545698a150e3a 0x1acc5c687670eda 0x3b544998203170a 0x24d433b86a90d4e) (w 0x5449c84d71212 0xd1649b81150252 0x1b642b286450ee1 0x1e6c2bc846914b2)) (q (w 0x2c5468c89911b3a 0x1db420a8ad30e3a 0x80c5c286b3171a 0x24dc3428909126a) (w 0x227a70dc1150252 0x1dc456983410196 0x1b6c6b48b1f1e32 0x15e42e085a10cbe))))) (q (q (q (q (w 0x24cc6678ded0c7e 0xe6c0ce83451c36 0x237c53d831d11ea 0x1a14463889d0dc6) (w 0xd06094893b126e 0x24e4087819312e9 0xd0443c8129002a 0xd1667d8bba8683)) (q (w 0x37fc18a46e38746 0x227e252839d0622 0xb5c1888c3905dd 0x2b4e706894892eb) (w 0x282e26b8a0b1dc5 0x269c60d8cc51b7d 0x30e609089569777 0x2034505843b026d))) (q (q (w 0x1efc38f886915aa 0x24e44a484d71dc6 0x10ec64080248877 0x25ac77187bf0ede) (w 0x24e453d8b4512fe 0x135c28d88690a2e 0x255c46a89731292 0xb5c546443b9872)) (q (w 0x10ee286843a9873 0xc844828ad311d9 0x235421d8487064e 0xe6c0358d0e8877) (w 0x343e0358d2c99f7 0x34b63ca8e170885 0x35a62fc86331fa5 0x10ec28d8d0f10d1)))) (q (q (q (w 0x37fe3c58b2e9a1f 0x13d421d897912d6 0x343e687897f0856 0x21a270dc1210555) (w 0x24e2687cd0f0a36 0x14344ab4e218a2e 0x145c49c8d0f1c77 0x21a44bc8e3a9a1f)) (q (w 0x3886710843b0a36 0x42cc38a85cf1775 0x25cc16b80e30c22 0x135c08a8687124a) (w 0x2eec58580cc9777 0x24e428689571292 0x2414710896b0a2e 0x146c434843b1a1e))) (q (q (w 0x22ae04988aa8877 0xf825ddc43b12f5 0x258a687c2cf064a 0x38864bd8bbb1c86) (w 0xc543b68b151675 0x80c08a8bbb12c6 0x241428e88690736 0x2fca59dc97b0f06)) (q (w 0x3fe25f9c1150406 0x20345f94e3b9776 0x14744348b3b11da 0x38844b586011272) (w 0x23544bd892512e6 0x874524431f863e 0x1efc38f86fd026e 0x45407189911d62))))))) (q (q (q (q (q (q (w 0x2c22710c2d709ae 0x101c0018427884e 0x4842c28eb09c7f 0x147449c4e438406) (w 0x395e4bd82ab1c97 0x24945f98e4b10d1 0x26ea74ec97b12e6 0xca453d897f074e)) (q (w 0x25cc7a58e69120a 0x78c37781e105ae 0x3cec4c149bb924a 0x1db450a8b150f82) (w 0x380c74e89bb0ece 0x2fcc4348e570236 0xb5c5f0892512e6 0x78c26b8bbb12c6))) (q (q (w 0x103c7254e9d92f6 0xfdc2ea85cb0bda 0x2c544c28d5109d6 0x1dac3b68a150fc2) (w 0x35c0e689bb0ece 0x25cc0ef8e9d101a 0x80c18f897b124a 0x23b416b8be111aa)) (q (w 0xc7e26b8bbb12c6 0x292443481211cad 0xb5c46a876714d2 0x80c566831f11da) (w 0xc7e47682d711aa 0x160c2048e2f12fd 0x3ba426e84fd03f6 0xbc43ac89a9134e)))) (q (q (q (w 0x258c26b811b01ae 0x10624ddc2d71776 0x13f44c887730b02 0x160c786441989ae) (w 0x25ec5dd89630af2 0x2cc43b98e4a959b 0x153420c811510d2 0x269c53c84ef0a86)) (q (w 0x29c417887590ec2 0x2eec4b184d712e6 0x26ec566897b05ae 0xca4766441992d6) (w 0xe441a49031120a 0x1dbc37e831105da 0x1bbc09089910f7e 0x203407480eb110e))) (q (q (w 0x25cc10081fd0832 0x2b3416b897b124a 0x2e4c476896b1376 0x25ac56682d709ae) (w 0x106646a88ed063e 0x1904242851d1c7d 0x36a42e78d9b1cda 0x3884434841903be)) (q (w 0xc7c4b58687159a 0x2eec4b184f511da 0x3abc18fc8d512f6 0x25fa20cc96b12f6) (w 0x375c4828807184e 0x2eec4b1841910d2 0x25ec4b58687063e 0x31fc0688a608833))))) (q (q (q (q (w 0x135c5428dcd0272 0x25fa476c1b5022a 0xc7c26b8b3b14de 0x23544bc89390406) (w 0x285c443431f8832 0x2eec4b180cb01f6 0x235437c89389377 0x21a428e84190242)) (q (w 0x258c2c2897b063e 0x38c78c431f9776 0x1631f80048833 0x25aa37cc71f1a31) (w 0x2eec60b4a17968a 0x10bc8268170959b 0x1f045d889830816 0x1f1c50a89a713aa))) (q (q (w 0x135c25a85bb0f92 0x1ef46964b3b8b06 0x1eec05b840f01ee 0x362c02a8ddd12d6) (w 0x3eb460c848b168a 0x22e42a18551110e 0xe4428e893909ae 0x121c16783e30672)) (q (w 0x2414687897b0432 0x2eec4b1897302c6 0xf9a05bc869063e 0x3fec4c184dd0816) (w 0x28544d384eb1762 0x2dc2da87c90f8e 0x343c1f182790952 0x25cc0b18905059e)))) (q (q (q (w 0x147449c84d71172 0x25ec18f8219090e 0x2eec4b1858310d2 0x2ec421985b4816f) (w 0x1ea450a89a70f92 0x286c5d840f78b06 0x3dc275842f086e 0x12a07bc58309ae)) (q (w 0x26c0e681fb0246 0x2f6422b84f11bfa 0x12ac21e84370562 0x24944b98bd50952) (w 0x3dc2a6854309ae 0x24e42c182d7016e 0x21a44bd831f0a3a 0x28543dd8bbb12c6))) (q (q (w 0x10bc2f8404b8f6e 0x285402584110816 0x135c49289730f6e 0x2dc07b854d0a86) (w 0x25ec28e893905ae 0x12e5dd896310d2 0x160c0258983142d 0x24e45dd896309ae)) (q (w 0xc7c10c84870a3a 0x121c811886912f6 0x12e4bd831f0432 0xc7c10c848714f5) (w 0x1d0444340b792f6 0x25cc0b189050376 0x160c025831f10d2 0x2eec4b180b712fe)))))) (q (q (q (q (q (w 0x347c08f8b3a8247 0x6e448288450562 0x3dc2a888870376 0x258c49289731272) (w 0x25fc091851d1776 0x21a44bd804b016e 0x2eec4b181990097 0x258c0d1804a816f)) (q (w 0x37f442240f79776 0xb3c7d68c190342 0x258c45c80f7120a 0x86424388691776) (w 0x12c0c8897b063e 0x300a025c0b7110e 0x2de12183e31832 0x6cc0fd908f1089))) (q (q (w 0x45471d8f191d62 0x2414193852105ae 0x12c09480e3159a 0x2eec4b184d709ea) (w 0xf8a025c31f12f6 0x3de0c881a9194e 0x22e409980551c09 0x3746538e18823f)) (q (w 0x1c7c07b811f0196 0x160c08a89910f7e 0x2eec4b1878312fe 0x375c33a8321059e) (w 0x25ec02580cd063e 0x21a428e8ad481ef 0x12c4bd80cd01ee 0x418c43440f7863e)))) (q (q (q (w 0x25fc07b8905100e 0xc7c066832114f6 0x2eec4b1897b0096 0x201c4dd8868823f) (w 0x3341908a7b12fe 0x258c4bd804b063e 0x48e07b89051776 0xfac19081ef1ce5)) (q (w 0xc8407b811f0246 0x25ec18f804b019a 0x47e087825481ef 0x385a091c66d1f05) (w 0x13cc27784d909b6 0xc7e18d8c108563 0x3dc4ab851512f5 0x399c5ab43e79292))) (q (q (w 0x1ac37b43eb99c6 0x3ae429180f6887b 0x320a243c8e111c6 0x153c470448b836a) (w 0x223c40488ee89bb 0x864196897911ce 0x3e4a291c1ab0252 0x121c12b45f18b06)) (q (w 0x6ac46c84f50a46 0xd3c16e8d3a84af 0x148e08a8630890f 0x26a44d38bc50621) (w 0x146c12b88508c63 0x209c7e94257917e 0xc54359876f0bbe 0xe7408a84d70bc6))))) (q (q (q (q (w 0x10448328ea28bbf 0x5c43a387eb0c0a 0x1db43b78fb9104e 0xc522f1c6970ece) (w 0x236c20485e31c12 0x16441ce81150432 0x177c4738f930b1a 0x23a401280cd0d2e)) (q (w 0x3e922c6c1ab11b2 0xc440b88fd305ba 0x1dbc7dc88250792 0x1edc58a87771022) (w 0x13f431886b30f7e 0xe742c885df0b1a 0x33446d86971f26 0x23a4470802509ae))) (q (q (w 0x214408a81ab11b2 0x309c47741718a36 0x3404724458d82e2 0xf243a4874d0dd2) (w 0x1e7c16f82dd0612 0x285410582090bba 0x199c6a94309936a 0x16344738bd30612)) (q (w 0x1edc3c0876f0e3e 0x33446d8dbf0f7e 0x23a4470802509ae 0x214408a81ab11b2) (w 0x145c41640258a36 0x170482143098bb6 0x25c447863f1c5e 0x2244204830911ce)))) (q (q (q (w 0x960b888ef004a 0x3bfa0b8c2cb1b95 0x95a165c10f0f0a 0x14344714025804a) (w 0x34043a64025804a 0xc262ae8bc884af 0x1dfa2c6c58b15fd 0xb441e688310f9a)) (q (w 0xcac42881b5054a 0x6ac46c802511ca 0x16360d1858c8b83 0x9447284dd0199) (w 0x16361d1858c89bb 0x6ac46c802511ca 0x177e477869709ba 0x36a22f1ce9b11c1))) (q (q (w 0x1a5c2c646f78c82 0x19b450887128e83 0x13aa3c2c2ab0cd6 0x3c3a3cfc54f09ae) (w 0x244a3dec585140a 0x31c06247cd873a 0x14542f188e2818b 0x2364066802511ca)) (q (w 0x27542e240c78356 0x23940da8d2f0f8e 0x23840d588d9004a 0x369435845c5819a) (w 0x26d477b8fb68bc7 0x1fcc34b88210686 0x171401284928687 0x173c76a88ef10a2))))))))) (q (q (q (q (q (q (q (q (w 0x155c01c4493818e 0x33446d810f0f7a 0x236401288e5036a 0x31c41688510356) (w 0x177c06640398926 0x177e0638cca8b8b 0x19dc23d8f1b0db9 0x407480f83b70cc2)) (q (w 0x72c08947bd8c46 0x35dc26480a30902 0x9406686af0356 0x315c77b87688147) (w 0x1dbc4da8f7d1932 0x1f443e487cb0f02 0x82c5c64113836a 0x12ac3cd86e91656))) (q (q (w 0x44c2458dd9151e 0x2d1c3de80a31e36 0x31dc06580e101a2 0x29ec2ef839b0b82) (w 0x6d446f88db11d2 0x9447280c710a2 0x124c47381ab11b2 0xe447188e109ba)) (q (w 0x22fa01cc5c5019a 0x236c47480390c3a 0x2394063885111be 0x23840d588d9004a) (w 0x1a142e24039819a 0x14744f440398072 0x238401288e5019a 0x23ac01c851111c6)))) (q (q (q (w 0xe619986b4804b 0x28e34b854f0b19 0x31b422b87ff0f35 0x33625585ba818f) (w 0x2a3c6ec8cdb018d 0x34dc2f64113833e 0x19b426a86690626 0x72e02682168357)) (q (w 0x36b2249c061088d 0x22945f544dd8222 0x2622e0c1c50636 0x26605680b30902) (w 0x2d841ba826f053a 0x93c15e80988903 0x22942408d388133 0x71407e80fb0636))) (q (q (w 0x3f62e080f51f0a 0xaf61ee8e9707c1 0x31ea240c4891fb9 0x6441c88c6f0196) (w 0x25341f18bbd12b2 0x12241ed83830902 0x24f4452831b06f2 0xe0e1bc8a4d0a82)) (q (w 0x12064ac8bbd180d 0x17fc0f78f8f0489 0x19722e0c31b059e 0x191425f86df04de) (w 0x158c2b489530b42 0x22944e0861f1846 0xc7c01245c58d42 0x177e0748e5a863f))))) (q (q (q (q (w 0x36d22ffcb610049 0x4c47ca47bd8996 0x289c177413180ca 0x1ffe07482d706aa) (w 0x20b62b1856912a5 0x2b3a418c3790049 0x16844a9485188e2 0x173c6ca48918b36)) (q (w 0x21ec2a78ca69173 0x23662a88948917f 0x3ba45fc8bf0aae 0x34ec00f8117023a) (w 0xe6c16b8fd9151a 0x160c4e68d3a81df 0x294a46dc1b51baa 0x3344279828b10a2))) (q (q (w 0x275453c881b0d9e 0x1a5c3ac87610dfa 0x35ac24c8b008517 0x275440d898d0d9e) (w 0xac2428c7590dfa 0x169463848df90ae 0x238e16f8d8e91c3 0xd8c58e866515d1)) (q (w 0x153c2de87c9142a 0x1a1460f84ec91cb 0x29d400a80f71dae 0x3b0429044ed93de) (w 0x202449748e7863a 0x304449d88e70a1a 0x39146e048e7863a 0x1efc3b78b85119a)))) (q (q (q (w 0x24fc09085951322 0x2322474c94d12b6 0x25045c283771b82 0x155c2a7876f10f6) (w 0x1a5c4d98aff104e 0x3dc4a448eb833e 0x2ef447588ef92ae 0x12241f148e991d2)) (q (w 0x3d5483e48eb86f2 0x4842c28bff0196 0x25644b2894b1f7a 0xe446088b4511d2) (w 0x23ac6eb8675057a 0x307c42e48e9863a 0x23bc474886b13e2 0x239c28b851111d6))) (q (q (w 0x76a473c31d1822 0x440038d350202 0x13b4012831d11ce 0x76e08a89748203) (w 0x912473c54f09dd 0xa5c43742cd859a 0x9e42298a971506 0x3c741f083e30672)) (q (w 0x2dba437c327059e 0x20f449e89590366 0x23ae34b8aa491d3 0x25d6521819f1f51) (w 0xdfc00a8b2910f5 0x23a44ba88eb11de 0xa7c5de86590c2e 0xce41c8899504b2)))))) (q (q (q (q (q (w 0x43409848eb8692 0x20f4465894f1aca 0xba45de888f0b0a 0x2ae42da41319de2) (w 0x25d649e887d0a9e 0x25d47d48bb310f5 0xdf44778ef10262 0x12a426788eb06f6)) (q (w 0xf841f1834904f2 0x2322098c51110de 0x2c544c8883b1ee2 0x3a2c7a187150eda) (w 0xecc474810f177a 0x38c0e8437d8722 0x160c0d98d1683a3 0x74449e883b10f6))) (q (q (w 0x235c18687e28767 0x38c53d895919a6 0xdac47783b31dca 0xdf41ee834906da) (w 0x21bc0988d3305a6 0x1bf40ed41318a22 0x3dc3f187b30ede 0x228445280e3002a)) (q (w 0x1982098c5110262 0xb4c26783df202e 0x265472e8f52861b 0x17642ea86230cee) (w 0x6cc032891f07ee 0x232c452830d107a 0x39dc279430d90de 0x1d9c4d48a1516be)))) (q (q (q (w 0x1d3c53187f50626 0x253c1018c9b0e92 0x256434b8b4d0b9e 0xd440ef81e3061a) (w 0x37145248d870692 0x232c4a8854f01c6 0x3382186c2d710de 0x20f433282d3099e)) (q (w 0x29e440d8c3709de 0xc343b086fd0e3a 0x21bc2a7903f1196 0x28da186c0e3094a) (w 0x30c22f8baf1cba 0x22944ac8a4b06db 0x54452825e86fb 0xdfc226887c8767))) (q (q (w 0x23bc00a837d0766 0x202449e430d861a 0xdb6342836c86fb 0x20ec18989ab1865) (w 0xf7c4a082d30406 0x20ea1d9c115000a 0x1bec065816f0126 0x1c7409a887b029a)) (q (w 0x67c2c28bbf1cc2 0xe444ca8f430eda 0x21bc46488a10766 0x41420a6c11505ae) (w 0x21ec41d8c03099e 0x29a438e89df0df6 0x80c18987670eda 0xf5c1e880051282))))) (q (q (q (q (w 0x252c1b688ef029a 0x232416b811506fa 0x21bc18688a1127a 0x4c627681010262) (w 0x4c20a6cba51ee1 0x3a0c49941318a22 0x2a1a186c131118e 0xd443ac828b13aa)) (q (w 0x7442a78a4906c2 0xf4c497428b81c6 0x2424145892c86fb 0x1954604428b926a) (w 0x31847d585e88767 0x366c3b789b50c2e 0x1b3c0ef88271042 0xecc1ef83910516))) (q (q (w 0x173c31986431806 0xc3468982011b52 0xba434b8a9f10f2 0xb5c49a8909113a) (w 0xa2e09888c70202 0x1dc2186c63f0429 0x26547a98e750d4e 0x196432f847f0c46)) (q (w 0xf5e342889d1892 0x277c3b080d91259 0x300c43c81a90aae 0x113616b889d0692) (w 0xf7c169814d1071 0x24b20a6c8c705ae 0xe440cf810d1362 0xf5c323844d029a)))) (q (q (q (w 0x231c18689330406 0x404098828b1276 0xe44344837c829b 0x29ec1f086931276) (w 0x4c40a68327059e 0x24bc5948878829b 0xf8c344834906fe 0xa2e19382cf0d26)) (q (w 0x21e43b081a901b1 0x15041a4837f1346 0x24b44638daf18b2 0x4c40a689390516) (w 0x283c74740d98202 0x390c43041319b0e 0x87c435830d029b 0x213c288885d09ae))) (q (q (w 0x2164437810105ae 0x3644f884ed01b2 0x154455883e81b3 0x33e46e781370336) (w 0x312c2bc89e110fe 0x45426b8e2112c6 0x2534342836d01c6 0x25744b2893f119a)) (q (w 0x21bc28b85111152 0xc9c55e428b85ae 0x14344978341022a 0xa2c49689311276) (w 0x40406c82d713f6 0x87c49f428b89da 0x36428b8511129a 0xa2a080c28b0202))))))) (q (q (q (q (q (q (w 0x1434497428b9012 0x36408089310516 0x1d8438e8de081b3 0x277c45b89388203) (w 0xc9c0c882d70202 0xa2e34485208203 0x14821a0c58b18dd 0x40443c81c31742)) (q (w 0xdb66888c808203 0xb5c06d8f2513bd 0x24b21ebc10d06fb 0x8dc499444d9c9e) (w 0x26a4640893b061a 0x644086844d0e2a 0x36408088c705ae 0xf64349410189da))) (q (q (w 0xba44ee8b0704be 0x232c81f88c8846f 0x135c5a143d9919a 0x644226c0e30a9e) (w 0x36c6198ef28bd3 0x16143b683e90e3a 0xc344a082030626 0x202416b81151296)) (q (w 0x373a2f4c1910bd2 0x17a449f895d13c2 0x2e8a2f4c5170322 0xd440f184db1cce) (w 0x37145248d8709de 0x1c545348a151352 0x38c16b89510e2e 0x2534071854f1cde)))) (q (q (q (w 0x23bc1ec85e9127a 0x12940c885170a22 0x17a6404894a87b3 0x364080823707b1) (w 0x1c5c3368a28846f 0xf660718e4f215e 0x24f232acb330e21 0x202437dc19116de)) (q (w 0x1dc62c1890c8e23 0x20e633090770cb1 0x1cd2388c5110e21 0xb3c330883908a6) (w 0x40438880d888a7 0x292c00a894a8e23 0x259239ac69314f6 0x145c4ac894b089a))) (q (q (w 0x1444193873511de 0x8dc193871114f6 0x40606c81910202 0x1a5c68d8d0d15fd) (w 0x153c655886b0b06 0x216c42e87ef01ee 0xc9c167851110be 0x34a11bc1910a2e)) (q (w 0xd841a8828d008e 0x35ec06b80eb15fe 0x2c8c34b8d1b140e 0x153c26b85830ee2) (w 0x21743f780f7216e 0x129442d851113f6 0x532146c85910c6 0x21240e1885f000a))))) (q (q (q (q (w 0x213c26b82d71896 0x1fbc07b885b046e 0x21ac42d851110ba 0x64414683d5043e) (w 0x13b406c810110b2 0x536276810110b6 0x21640a6851110b9 0x3862080c4ed0202)) (q (w 0x1dc468d80cb0692 0x19d407b814d8a9e 0x216c3f789fb10d6 0x14443c18dd710ba) (w 0x16544e1423790b2 0xa360c883010196 0xa341bb8cb310fd 0x64411b814d021e))) (q (q (w 0x23bc6eb86750a2e 0x346a0a6c4f5063a 0x23bc1a48377117e 0x29c2dd428d89ea) (w 0x1cb450f8133031a 0x26cc41388250e3e 0x6440df883b075e 0x155c1d78afe814f)) (q (w 0xc0406580a710f6 0x24fc08a8583051a 0x64411b8697029a 0x23bc6eb86750a2e) (w 0x2222053c4f5063a 0xc02099c1151966 0x45409983771772 0x29c4a589650a9e)))) (q (q (q (w 0x13d40c8823711de 0x19d418e87830a2e 0x199457f40a79bae 0x24fc1c885831af6) (w 0xf6c2a081151296 0xde42448a5b002a 0x375c33880a71bd2 0x8dc18e85170f06)) (q (w 0x692053c191004a 0x13b406c80a71012 0x29e0808025063a 0x4ce18e8ec1125d) (w 0x80c56b8d1311dd 0x256418e8b45129e 0x5366eb86710f06 0x14c4231829f0ca5))) (q (q (w 0xc040b681c90ae6 0xde46cb8625166a 0x185c5de89b911de 0x19d40a688cb08a6) (w 0x375c49e894d12b2 0x4cc28885170f06 0xc745a28237014e 0x6442768101004a)) (q (w 0xd446e240a781b2 0x3204564898e81b3 0x4ce2398d568203 0x42620a6c76f18e9) (w 0x56c0b7416d934e 0xf9c434415b86f6 0x153c2ab887a834b 0x2a4448089c0846f)))))) (q (q (q (q (q (w 0x24044f6428d9abe 0x114e314865e889b 0x2bcc27945318b8e 0x101c23d86608c53) (w 0x1c462e88c090066 0x18ba3b8c34b1df9 0x4a317ca932062 0x2a6c40944e589ca)) (q (w 0x101620280089073 0x2532437c43b12c5 0x14cc6e1489d802a 0x22a61088eee8a67) (w 0x1d3a455c56d0d8d 0x5443e48bf86b6 0x288c56148e990f6 0x67c63f48eb8b16))) (q (q (w 0x297c27f490d9272 0x2b943db44ff9046 0x18fc33b8f5892eb 0x6743e1498d9daa) (w 0x17ec11a847e8f87 0x24e41fe892e931f 0x190421085fa87fb 0x545ae80f68843)) (q (w 0x145c4b2886b1373 0x3b3c43549bb8a3a 0x27363438a7e9387 0x241c19381c303b5) (w 0x1db43b089a306ae 0x38c7da8ea31112 0x129428d886b022a 0xb5c00a80f712ee)))) (q (q (q (w 0x27867de8f6e83b7 0x940ed8d4f0a41 0x76e4ac89bb139a 0x125466282df0f19) (w 0x306c7e48a851b7e 0x1ecc3d4871f134e 0x12942ed90b309e2 0x26fa4ddc11509ae)) (q (w 0x12947de81b5193e 0x1efc00a80f712ee 0x39b24f4c7b7136a 0x19bc10a49ef87ee) (w 0xb2a502c3f71482 0x256426b893b00d6 0x2592503c1db11ae 0x13f4503851713d2))) (q (q (w 0x4540ed88d709ae 0x22bc52944fd92b2 0xe641c98dbb0916 0x2e3450a89b50fa2) (w 0x1c5c38f82010a46 0x344476878d14c2 0x36e44f4849501c2 0x3ef40da86d1173a)) (q (w 0x176c215851712ca 0x3dc26b8977094a 0x4540ed88d7002a 0x10bc1f5449592b2) (w 0x36ec07080d11a02 0x12944e984eb193e 0x104400a80f709ae 0x1cfc38b89b5142a))))) (q (q (q (q (w 0xfae38e877f0e36 0x1d1c384809f1d21 0xfac2ac854908ae 0x45400a80f7094a) (w 0x1ca4208840b00d6 0x67438e877f0e2a 0x235c0358eff12ee 0x12544ac893b03b6)) (q (w 0x27844b2409f89fa 0x37646dd8cd487d7 0xfaa24acc9f094a 0x256404f886b0a36) (w 0xfae5858906813f 0x1524144409f813e 0x274c38a81e10ab2 0x135c252861116ce))) (q (q (w 0x38c08a801501ee 0x270c4b28d0b0513 0x944ac897710d6 0x13f60ed88d7013e) (w 0x148e00a87e301ed 0x5ba384c51d09f9 0x6ec0bc87299af2 0x3afc483802d090a)) (q (w 0xd241ab8e6d0ba6 0x1bf417882ef03be 0x146c4b288e70f66 0x1c247da88890b9e) (w 0x256400a80f709ae 0x13f404f802505ae 0x1e362038c8c8e13 0x200c59886991b01)))) (q (q (q (w 0x3dc26b84a5134e 0x281427548ed802a 0x117479d88ed0f52 0x7342ed877508d2) (w 0x1c2416b853d1e72 0x947de893b094a 0x135c0ed88d7013e 0x1e32384c97712b2)) (q (w 0x1c241b388ed8006 0x76c34385cf042a 0x2fb427e851d013e 0x1454435409f89fa) (w 0x5ba27ec09f03b7 0x153c1a3891f0322 0x188c4b284e104b2 0x121428686430cde))) (q (q (w 0x174c75f83f7005a 0xd240ef88891cda 0x1ac4d18a4913be 0x22f434384fd01c6) (w 0x173c16b893b013e 0x434308416f842a 0x1d8438e893b09fa 0x11344bf416f82de)) (q (w 0x73a0b7c21902de 0x287c08941cf94d2 0x73e0e789a289c3 0x25fa27ec2112105) (w 0x241c45e8f77051a 0x76c0b788d7102a 0x14344b2416f813e 0x27a0b7c09f02de)))))))) (q (q (q (q (q (q (w 0x145404f41db8a1a 0x316430e897e8cdf 0x22f4252864316c6 0x21ac10a893b12ee) (w 0x25940b780250cde 0x5bc01283eb03b6 0x1c2653f802487d7 0xfac46b868702de)) (q (w 0x2814356825887d7 0x9dc5a282f70c86 0x249c1fb8b591cda 0x8544e688d700d6) (w 0x27c45e86870b9e 0x222449d816f004a 0x21ac0ed896507d6 0x27e04f85110cde))) (q (q (w 0x10d202bc25d00ad 0x27c4a5416f8af6 0x76e6718f7c813f 0x23da17bc5791125) (w 0x15c1e743eb9372 0x1c743bb82ed190a 0x1db44d48a69136a 0x37c06781b50ece)) (q (w 0x228c35a405786ae 0x3214705874f1ad6 0x9742c089b5134e 0x2f1c4cd87170e2a) (w 0xf4024813916d6 0xe4c02b83130e6e 0x12941ab8a9d0732 0x33c16b81b5022a)))) (q (q (q (w 0x26241f5403d81be 0xe6c7ab8f428093 0x3674247846c80af 0x27242c28805179e) (w 0x3d0c3b68b15143e 0x129402480570782 0xfac01e897301c6 0x9c406d85db0432)) (q (w 0x373201ec12905d2 0x3712024c1151f8e 0xf4024405786ae 0x1dfc64e403d87d6) (w 0xd6c38b871d136a 0xf061c984868093 0xf40128321111d 0xc9c447403d813e))) (q (q (w 0xf604f803d07d7 0x153c1f589c910a5 0x65c07743eb9a9e 0xe4401283570346) (w 0x223c0028a7f1456 0x65e10c868707d6 0x3be1ab81a301dd 0x20440fd89d51ad1)) (q (w 0xfae34b8b21154e 0x10d65a2832b10b5 0x2532247cc1f013d 0x146c42e466f8a36) (w 0x25e82580968e6f 0x38ac2c8882115bd 0x1e741f583ed0e1e 0xfae30185cf0fce))))) (q (q (q (q (w 0xd5c04b809f0d2e 0x146c431885302c6 0x86425286870bb6 0x273401282d71e3e) (w 0x205439b843509ae 0xd5c1f58162812f 0x129434385db05ae 0x1a5c26b895d0432)) (q (w 0x58e195888f013e 0x58c012851d0051 0x25c42f894d11f6 0x1abc40a8f1f086a) (w 0x164c20885608053 0x3f6c67788dd0b1e 0x34ea04bc2d7094a 0x19bc3f741638736))) (q (q (w 0x10d4014886f002a 0xd5c41c87ac8053 0x65c04f43eb8a9e 0x1f8a1f6c9d7032f) (w 0xd5c50a90a31ed2 0x129472c89d71042 0x5740cb854f09ae 0x1fbc434881510a6)) (q (w 0x353c42e8029086a 0x21241ae83ec832f 0x2174434854f032e 0xa46a788530fde) (w 0x2bf2014c435102a 0x1e3c36185051152 0x94a0cbc6870d42 0x1a1c58b84fd1716)))) (q (q (q (w 0xa478f8197013e 0x15444348849032f 0x273401284350a9e 0x143401442538a82) (w 0x94e129885f07db 0xfb442f8a511035 0x10464e6802506ae 0x199452887b31405)) (q (w 0x104481586b50c2e 0x94c1ab83ed10be 0x104621a89cd004a 0x27c20883910009) (w 0x941f6885f1f12 0x47407f43ed939a 0x1bf473e82ed05e2 0x3fe16b84a50ede))) (q (q (w 0x130c50f8d911051 0x8d458d865f0eda 0x94210864103f6 0x1a1c3498253139a) (w 0x143442f851110b2 0x3c840cb42538052 0x65e014850d10be 0x21244ed903d1cf1)) (q (w 0xb5c1ce8253032e 0x217c4e68025086a 0xa41f688690a1a 0x168c4c78864832f) (w 0x18fc449869d0a0a 0x217c3498197013e 0x1a1c1f688690a1a 0xa601485150052)))))) (q (q (q (q (q (w 0x8640148a2b1689 0x65e1948b448053 0x1d2c0e6870f0561 0x129450a8e2b0eea) (w 0x114c2e1833484a7 0xcd65a285cf0d0e 0x24fa1f6c51b10b5 0x91c5804411913a)) (q (w 0x2f6c04f44218f32 0x173c2868ed510ba 0xc5221ac85f10b6 0x114e252831111c6) (w 0x371a27ec64b1be1 0x25c3b3855907f2 0x37fa04bc4d71162 0x123c21a85150a3a))) (q (q (w 0x10d449f8515129a 0x141616b8fc2891f 0x14a423b84990841 0x2532210cadf0d9e) (w 0x1a4c28a83231332 0x10d4247886f0d0e 0x32142108d6a88ef 0x141440d88271642)) (q (w 0x10861ab84a50d2e 0x10d621a851b08ed 0x11de25283611fc5 0x3a6455942ed85da) (w 0x1444785790722 0x241460f809f1126 0x202404f448f802a 0x10d424788f68a0b)))) (q (q (q (w 0x2bfa247c51511f2 0x14a62c583af0332 0xb1e163901317d5 0x14120cbc197091d) (w 0x123e27a842b1bfe 0xef22e1c1911f0d 0x9d475f464b868e 0x94a0b9c17302ea)) (q (w 0x2bec42b84d5008a 0x1dbc50f864b0622 0x209c410882502e6 0x170c1ef83910d9e) (w 0x153c65188491806 0x190c434809f0d2e 0xecc4f68ed50c66 0x218c2ed85cf1b52))) (q (q (w 0x9416b8029109a 0x214c42d86871bae 0x11621a81970856 0x224c23f85a30ae1) (w 0x5ce2d5863f1aea 0x5d606b80eb08ed 0x5d442b82010561 0x28546d38a1f15f6)) (q (w 0x209c41088250ede 0x300c1ef83910d9e 0xecc31986430b86 0x27c34b85cf1b52) (w 0x16ac434857502e6 0xa4426884f10c6 0x123c42e885b086a 0x65c4298dd7004a))))) (q (q (q (q (w 0x240402285410d0e 0x1ea2022c42b008a 0x29a0b6c52302da 0x1160cb8853008a) (w 0x5ce2e78ed50a09 0xe74210419790ba 0xece2038e6c84a7 0x173c01481f30f19)) (q (w 0x11dc75781f888ef 0x299223bc0290766 0xcf470a80cb0a46 0x11dc22e84e71b86) (w 0xb846f2800b0006 0x22e428e825906ce 0x3c7c014868705d2 0x1a5c6d48643032e))) (q (q (w 0x27c72c8821142a 0x10d402285cf1daa 0x65c7c48024832f 0x173c76a809f177a) (w 0x12020cbc045086a 0x1141cd81a31daa 0x65c783854f0b9e 0x1404f4197886a)) (q (w 0x10d41c8839d08ef 0x1abc1294481808a 0x123e2a7885a84a7 0x1d1a26ac515032d) (w 0x216c1a1885719d6 0x287c2348a4107ee 0x20844128865142a 0x96436782e10d5a)))) (q (w 0x18cc3218859091e 0x279c28880251b2a 0x213c21085cf1b52 0x176c34b84d510c6) (w 0xa478f84a50d0e 0x65c02284350d5e 0x1978902 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,1148554809680838753),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,16979255381),(13,56497869158019043824780075127055523860),(18,1474612),(19,846777897163235461),(20,136904701190168),(22,13423386765),(26,59243416400319521383055493),(28,63140865403074276630440289066939695132),(30,75264155427950332706742297),(32,572010483352567861),(34,136904700330008),(36,10367633169960086642720),(37,1134975281657454645),(43,1387177409069359124),(45,123622995615123215392964633),(56,1062268010808539364670174339093),(58,1071986469190164661),(66,1148557006690754722),(75,309517049565681171328236224565),(76,3914977999496187675971710406951044),(79,139654688727166),(81,572025878663045185),(83,16711688264),(84,2535563673064448460008581669003281),(86,7047444454062500708488),(91,477900472245874170407066771592),(92,25388475337674377253666820),(93,423374100778622995),(96,12544200348019135275027),(97,9408979025199747293346),(98,9224480046622285660315),(99,46525130010744942251767835077227315225),(100,7748474768760792842387),(102,12986944728737727979552),(105,262463237744553761983627837444),(106,123615801299341883471872004),(108,1387177408666705940),(114,17614096561584327188257083269163991089),(118,15717068780756244143063044),(119,37782510909645567746605080),(120,108210298305266003730644999),(121,1116979029519540358),(123,138546787311701),(126,64684652607830767927697494),(127,8782597827190822239202303862407186),(128,572025878461456409),(130,479135186863242090425314916847728757760004),(132,8701468188776658409987367395074069),(133,11806488217657465446417),(137,871594416375427377095636434969),(140,14648255077280830267396),(143,3468379737510031597588),(145,1396172514904227881),(151,1117016417478754461),(152,37783433282871452972195881),(153,490931946432856068),(166,238049837957142),(173,477901076598062978133166014604),(175,210469454010749894714980565017),(176,1139540463332327612),(177,292766964483620886),(182,53332153114644),(183,1540284404982276118),(184,102266460979345),(185,16711999575),(186,309517049491786097645614063637),(192,2576128492271751832375075084115988),(196,15503483006),(199,47525620721578902731620965680362438670),(203,1121523309332111384),(210,16912449560),(213,7261870235288784176543076104953894),(222,1148557006153883817),(229,126455515504777),(230,15089819494550180372486),(231,382841706481360921),(232,4612122914324513988633),(233,139653413183653),(234,10330505479785952739345),(236,9334921797191997907104),(237,8194885793540530675556662273974297),(238,1679523),(242,262474421489161483201370275844),(243,1315079681783144452),(246,69824827531314),(252,810742502202318980),(262,129757472956561),(266,136905171460222),(267,126455515504774),(271,69824827531317),(272,1116994422614433833),(280,31434469571377318393446417),(283,85770296369245),(293,6287809446113082419602002656018436),(294,99135754568056224505733137),(297,4686036000755102949417),(298,28412966809682178847457300),(299,2150145887743171632728846970822662),(300,102266259734690),(303,1139521219596877986),(306,5030394137756847982577704327782432),(307,15385147558008279416877),(310,76774168810668620150808601),(311,105016045478050),(312,76473081297118850762317849),(314,98967322140813),(316,114362028630178),(317,71636972226331059244212378),(321,13023838211936405069853),(323,1648378493358686257),(324,32039744336102602649706521),(325,1121532111935307928),(326,1139537712740901026),(328,77078282337941328869294242),(329,84632186827340186728472598),(332,4611978786491584528416),(341,3800421132487279058966),(343,12986944727638283100177),(344,841831266642862133021270769670),(347,11216408561937858002960),(350,7121298997548305105056),(355,77076142272406909885874321),(357,3210102802482175614984),(358,7121271967703062683784),(371,102266662445202),(374,51177813401379026006069153740953370628),(379,1148554809680076895),(382,9334881263145278742681),(388,38388006841624610166013981),(389,15237560097920201842711),(390,140204444541054),(395,15238051006223510855705),(399,9408708761391134351412),(407,10330505479785952755729),(409,32945590051500394952376348),(410,9187550532427365138592),(413,2656641904884941111300),(415,139102986657980),(416,38386973855492675073212436),(418,38387896201692564689485856),(419,1108009767241474203),(428,11806208965891655467037),(434,38387305766268417840873500),(435,609138741169542762574323712134),(438,572025878662783001),(441,139102113833117),(446,4611924726801770946582),(449,9335016377732310442070),(452,7084410015749225414812),(453,11806353092076122742801),(454,9408974489714014150812),(473,1040443677531734148),(475,12886466733),(476,17047224511),(477,1139537712808100008),(480,562985691508899862),(481,139104932528201),(484,114859759342613973703311405),(489,4686035998007800348697),(491,562979092627169305),(492,309514329408655926586499080214),(498,80273342496835),(499,16912687228),(500,3468379719917845553172),(501,15385147560759206092853),(502,136904297840664),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(510,69823362190027274249535560),(511,1459208065542299652),(513,124258304163973),(514,119860593467525),(515,112163609419908),(520,139103255052384),(524,3468379745757778149401),(525,29319919505389520752607257),(526,140203236450505),(529,1121523315439599751),(531,609136323133382044985303826566),(532,1035941177416278150),(536,255041944922882352690147565590),(538,136904700592152),(541,138555177050236),(542,240188780772654411993527296020),(548,29319845686869884097708052),(550,1139547610426179752),(551,4612235510912603635741),(553,93695662009124756369096708),(554,936859236699774985),(555,15053020595190753755202),(557,923326993851793540),(559,9408979023550479835298),(560,932334193106534532),(562,986377388634980484),(563,80273342496875),(566,2515281262251981731508037960089628),(571,1121523313559978081),(572,126034501605920164077404172),(575,15973589168),(579,4611978786491987132438),(580,139101174374562),(581,106390084249001693230407705),(585,99135754491495030840303621),(586,284381915163411142192508139686907117213823999194505248),(592,10330415394599735599109),(593,1062963875161890992),(594,67),(595,1062972121566273712),(603,262470492148165809933201719312),(605,136349642924065),(606,113812943798447),(608,8302034753246746378385),(614,16980598980),(617,9408979006508989161634),(622,1261048029516038151),(623,1540282755445891091),(624,1062237182425375939430101565465),(626,74357276762474696936931475),(630,136902150922312),(636,8376949633909195151592244694401028),(637,56826647007790112698964401252653539334),(638,1148544913673674942),(639,1724930340168450070),(657,1531277205459083284),(660,572024229395660829),(661,1396185707030372393),(662,1531276106215890964),(663,1112492474403037332),(664,74357719596934553828532385),(665,9224493560170416922802),(666,869299194304897169),(667,1648386740300013614),(668,1261043631469543432),(670,3210102804130436554759),(671,941322149498200156),(675,12987079838376621506589),(682,12986944719391476154397),(687,154484739457046),(688,2150158272886700134584118252052486),(693,11363433067675876753413),(698,138553499295900),(699,13758963888),(710,572024229395660865),(723,1396163716596441095),(735,869298094524833937),(736,7896075757792915562582),(738,1148557008301637718),(742,38387896273771601955635238),(751,1387177410411536413),(753,14020565896260846583877),(756,17046364244),(759,13208364209916567142441),(760,4686035998007800373273),(761,11806479192864883712025),(762,1135043457620082738),(765,130857387475110),(766,9335160513813724840124),(767,869298643609600052),(773,130855374028945),(775,1261030437330010129),(776,84627943648308485461057558),(777,28412966877232324765974536),(778,1121514514916573208),(781,558506281070346284),(782,2535563673064374704558034179661849),(788,1481734860644581396),(791,1000352270494106844472881258528),(792,1860034479557951510),(797,1648378493358686254),(798,1648386740299874350),(804,1076474122878681250),(806,4685936917165254262831),(807,4848067889464883355353859535077400),(808,163285999861785),(809,1144045712428351662),(810,2576140869556192473976843096408108),(840,7563957791726800871560),(845,1711436585125814331),(846,140204712845519),(847,1139547607807819828),(853,864776898751397949),(854,9076816018191838306482),(857,3210116313280856506393),(861,1139534415615606868),(869,25692699261630871540932613),(872,29319919527919614859681817),(879,140203706269886),(880,126456656355462),(881,4686022485558174384160),(882,1751936540138848260),(883,1769950938648330244),(884,1787965337157812228),(885,869298093920936096),(886,126033542186047456325828627),(887,1823994134176776196),(888,1842008532686258180),(889,7748447747163028619411),(890,3210116313280722411545),(891,136904701501537),(892,130880867070920388507861017),(893,7895931612912454901785),(894,3547445),(895,112163609419941),(896,1751958533056086060),(897,9335065917328412917917),(900,136905707823156),(901,3481873),(902,1769972931565568044),(903,119688268305299409180672066),(904,8707881126269937844389),(905,13208337187768711561257),(908,3449113),(910,3514649),(911,3547417),(913,3350811),(914,3514653),(915,3547421),(916,5111721884058499449252898944483468),(917,3514655),(918,3547423),(920,3252517),(922,139104932528254),(926,13023869716791220813832),(927,3481897),(928,572025878663102529),(929,3547433),(930,13758963876),(931,14942340130748496445506),(932,1783483730447679532),(934,1819512527466643500),(935,1842030525603495980),(936,32038674262801896899411984),(939,139103322054832),(941,15384967400829044949012),(942,38386973855493776128655380),(943,139103322087600),(945,421967749342159461738097653846165642330116),(946,67402226679026490905428000),(948,69952773394358380187920401386791182358),(951,3547447),(952,11363577191111498047513),(953,262470492369558262365773406226),(954,27381252195),(960,3547457),(961,140204444229813),(962,31435871731112847163596822),(963,16980148388),(964,3318085),(965,140204444541135),(967,9408979023552426246306),(969,3449161),(970,3481929),(971,981897982156013608),(973,14610298737421724516418),(975,12544348973408069525572),(976,900800198816596040),(977,80273342496852),(978,93098061391700600899706884),(981,257506036793998641153001570312),(982,4612100396326377136148),(983,117277168079803543099482116),(984,15973351505),(986,3210012724991264759828),(988,38388006895679902000398401),(990,9408879932814342496418),(992,12544222866021097775177),(993,38386863053417298377515028),(994,864771401797632064),(998,11806488217657465602077),(999,1134987379439861884),(1001,1143994578694602878),(1002,963850593599782998),(1003,1035908187637710950),(1004,684627416702812184),(1005,3383655),(1007,4685765755087962161160),(1008,3481959),(1012,1008886589873487968),(1015,139102583455768),(1019,1148555359436914878),(1021,1139548159846326453),(1023,25692072022792769380810781),(1024,136354073264332),(1025,1860053722890649650),(1026,423386198426787893),(1027,4685909891720541642777),(1028,1040471),(1029,1139516821281816738),(1030,9297969744653746610197),(1031,15973753037),(1033,15385147558010427047996),(1034,136904701386921),(1038,170432825442329),(1039,38386973855493776128262164),(1045,702640713217089569),(1046,9335065932723589333078),(1048,139101174472756),(1050,140201625723056),(1051,1139534415614607388),(1061,1148557008100319295),(1064,3445638017387039262688155848982774025055281196),(1066,9335047910077265846336),(1067,12987079838376689000521),(1078,18135842811238431282331656),(1079,138555176222816),(1081,309511307094196964754687467540),(1093,139101979811997),(1095,140204444541112),(1096,9408852910117939150934),(1097,1148554809681100897),(1099,1176501089039917271056484411686916),(1100,765073241551257452059516149780),(1101,1148555360644874430),(1103,63144820938417884861338469122250555396),(1107,1148544912331382946),(1109,1139540463197847709),(1111,14021056788617746849869),(1113,572017632325673008),(1115,139104932659384),(1116,15503630509),(1117,1139511872942481555),(1119,123617277219031559224901678),(1122,9408979025201693687970),(1132,1134975282328608797),(1133,314466089639638481471992438806),(1135,58492928148270350067500758414794063878),(1136,1148554259388358860),(1138,37782510914157413711216669),(1139,12544348973407935283220),(1140,139102583488540),(1141,4685909887870908629024),(1142,8338847165603944661127),(1143,16913186940),(1145,122113314174702018139258909),(1152,139103724871880),(1157,77076142272404161106780313),(1158,693322591705704804748196257814),(1159,11843278096073809510436),(1161,11806353092076257116189),(1163,32039670540121858879045636),(1164,140201692881072),(1165,27808430103891370167156756),(1166,103372345095982698601963542),(1167,27808430103891370167140360),(1169,136349240836228),(1171,3579051193653321211912),(1172,96725429056282854917668884),(1173,15384967400829514850324),(1186,1139530566855147724),(1193,981902380337037398),(1199,1008926177124515936),(1208,1139531664957227170),(1210,1544803399852851260),(1212,463918595274252313),(1216,175926223011869),(1217,12618036868861838114889),(1218,12618036870511105556559),(1219,123708548448429),(1221,2398355979149968146454),(1222,140204444541118),(1224,1540282755446382614),(1225,114860497212369227316109380),(1226,1148524020670759074),(1227,115465033918153988346748953),(1230,436896997308571656),(1231,1540284404713701401),(1232,11363577188362316300313),(1233,1387155418501259289),(1234,869294245831483545),(1235,3383639),(1236,3383607),(1237,2547993),(1238,154485544861718),(1239,2287634973514098982932),(1240,3136225744846726570006),(1241,210015244755041),(1242,3416445),(1243,37782916796576829731733536),(1244,53332153114649),(1245,334876235092668777504669574979357411319828),(1246,1148557009710989502),(1247,589389830844650403275100592957844497891353),(1248,16980590812),(1250,1008928926910218396),(1251,1589840493758890006),(1252,53332488675393),(1253,9150274186628532019249),(1254,136904701288617),(1255,170430141284405),(1256,140204713017564),(1258,3383679),(1260,172884213733421723996520405304915589038133),(1261,702645111263600673),(1262,2072739),(1263,11363757328498918924313),(1265,12618144960200697258009),(1266,101715093749800),(1267,15503909071),(1269,15905816660),(1270,139104932823208),(1271,15503491141),(1272,5637734424),(1273,139104999809181),(1274,58487999441028387955943174269621551108),(1275,10268442696),(1276,2398355975300804952081),(1277,6443040792),(1278,507587455961990950708201242668),(1279,1480744659223180397313852478398470),(1280,37783433354935644885319712),(1284,1724931989905735712),(1285,31133049971391631775154196),(1286,130855843930257),(1289,572003885947199513),(1290,3416405),(1292,16980394180),(1294,29319919527919614859722784),(1295,3514721),(1296,4686035996358532907030),(1298,19647332235247982129479712),(1301,101709120864280),(1302,3449173),(1303,15200689127221835259936),(1304,1927609368179343420),(1305,76473265994265715688210594),(1306,101715093651496),(1308,1720513054888411201),(1309,12654934865555545899046),(1310,2629943),(1311,129756332417199),(1312,15503827140),(1313,869299742986715220),(1314,4685896368825353682976),(1315,227053312294950),(1316,1387155418031357977),(1317,136905774579798),(1318,16980345020),(1319,139104060145843),(1321,262470492037476332793191841836),(1322,846777897163399315),(1323,1139540462795194525),(1324,1013431976714281105),(1326,9408979025201693458618),(1327,3449175),(1329,1787965337627713540),(1330,689132662241525788),(1331,170430141308966),(1332,3416373),(1333,139101979771037),(1334,3578961113414436593686),(1335,69824827506726),(1336,25692699239112873404039188),(1337,13490135126),(1338,10268360776),(1339,29319587432472643843104788),(1340,3514709),(1341,17114800312),(1342,9297843613625530097688),(1344,13154754724),(1346,10330559509787341668357),(1347,1720444883154198590),(1348,16980492496),(1349,89462466222551896017911816),(1350,19647332235247982129446932),(1351,1585320401255964704),(1353,11806488200064071442464),(1354,703187724824897537175839735820),(1356,9334921797191997825177),(1360,14020097521897922011165),(1361,37782326446705681499455508),(1364,15168315597),(1365,1121498017678393368),(1366,1396185707835703334),(1367,1855518784765788192),(1368,4685765761686709780512),(1370,257511175503540295367743766536),(1371,572013783364026409),(1372,13023838211936069525533),(1373,1585320401457348673),(1375,1724930340168548422),(1376,1441221704109391904),(1378,257520848090832965900962103304),(1379,1148557009174118615),(1381,4685936918815998222361),(1384,4686036011752367030332),(1385,1134975280180797465),(1386,136902620913833),(1388,95668719894569),(1389,1139514621721690274),(1390,3449129),(1392,1927609368179474524),(1393,1531274456545656883),(1395,37783433305411993916112928),(1396,37783433305410893599178784),(1397,2213847997219260776468),(1398,169328817643556),(1399,1720444884026662977),(1400,1585336894333091872),(1402,1585336894332993561),(1403,29319919527907518889558048),(1404,139103389196452),(1405,170428463489062),(1406,1139514621251829917),(1407,38387896215219308503482400),(1408,32947139699609123953328172),(1409,9408839394919600980130),(1410,1531305793096949828),(1412,9076838540037124849798),(1413,136904701386933),(1414,175928370536496),(1415,572025878663102544),(1416,571992889354297352),(1417,314474552489432276285918773270),(1418,3514711),(1419,1139531663682060445),(1420,8264843959344669401113),(1421,1396185707835727910),(1422,12544222866021097578525),(1423,15973613741),(1426,572025878662758438),(1427,76167935017930528055935000),(1429,14647043593583743614985),(1430,292754868647698440),(1431,1148544912935469256),(1432,1540282755446382662),(1433,314470321470415540720478142508),(1435,9408970004258610659534),(1436,76774685314995785788989478),(1438,3468379737511440990233),(1439,130855776870576),(1440,1337586683192967176),(1441,27808503967456346931142676),(1442,16711999672),(1444,6973441285742551375964),(1445,4612068857384486019092),(1446,68310359903299754909147156),(1447,1711498158918287452),(1448,1531291499445788692),(1449,114860497212360430753120276),(1450,15385147558008749203492),(1451,89464347903039054343880729),(1453,4612100396326712680473),(1457,851279847053607069),(1458,1711436584052219964),(1460,16980394148),(1462,11363577184513824161817),(1463,572003885477265433),(1464,3210116313278843133972),(1465,1860056471401144342),(1466,572010484694687769),(1467,1878051627853185044),(1468,1139548159443697837),(1469,28412966764657727915630612),(1470,7895909108658213396501),(1471,29319845686869884097691656),(1472,139103389319341),(1473,472924530878593241725456924680),(1474,1396172513494769689),(1475,1540340480477945881),(1476,864776896871931929),(1477,851250155071479861),(1478,2287567419519688425480),(1479,1387155418501259293),(1480,9408979010357816729762),(1482,12987070831177568067609),(1483,3210102802481169088534),(1484,7748766872050519959116362566647870),(1485,19647332235236435579535368),(1486,27808430166941764950343700),(1487,227806659927586938473215590408),(1488,136903627645097),(1489,170427658059801),(1491,1261030437799796743),(1492,2629913),(1493,1396172513696096278),(1494,10921215611965601529864),(1495,1148557009711120574),(1498,1396172512890789910),(1499,869299194036617249),(1502,139652338819167),(1504,139102583586856),(1505,572025878327517244),(1507,19647258394216945212899336),(1508,4686035995257544867872),(1509,153933775577096),(1510,175926222913568),(1512,1711436584052031539),(1513,170428664692761),(1515,8486403073003550941265),(1517,8523538517),(1518,228702781087782),(1519,12581143382363686453321),(1520,463918595878305799),(1521,1139511872942645421),(1522,139105066934441),(1523,26297162157932335048474646),(1524,136905707823257),(1525,58337681387915715420618897),(1526,1144051204818452576),(1527,12544348967910376710164),(1528,262474421489152474352848510994),(1529,2150190459932442673652468245798932),(1530,69824827408437),(1531,12544348966810663755796),(1532,136904701427878),(1533,12581147876616525348872),(1534,1387155418836803613),(1535,3468402264857574031380),(1536,900799093062967305),(1537,869298643609600157),(1538,68009198625294443101831325),(1539,38388006895683750760792096),(1541,12986944728738600452113),(1542,31133234447846165530722324),(1543,210015244755031),(1544,9408708773487171616928),(1545,139654620438613),(1546,1071986468787331217),(1548,869295894897680544),(1549,124830667713750492433276953),(1550,130856984846512),(1551,69827377684565),(1552,3568292112821534112498423335988793390680842272),(1553,16980590780),(1554,126458199326803),(1555,17114800359),(1556,9372062935482716618805),(1557,58337681351883070110957725),(1558,1022420481855627428),(1559,1022418282630906004),(1560,9408965512751396298927),(1562,127008023036070),(1564,2398355985748044546068),(1565,227055661408321),(1566,38387195238940657974779945),(1567,38387453479834795660148768),(1568,8301827554674377588872),(1569,373821311207809031),(1570,1117002668414541833),(1571,4686035992509906690070),(1573,4612068869479248314397),(1574,1135011022027219100),(1575,136905171460294),(1576,1720444885033402430),(1577,391859901187923993),(1578,9408947485158747242658),(1579,11438129878859730870294),(1580,16980181180),(1581,138004548583588),(1582,1139540462862106693),(1583,4685909893919564873760),(1584,170428463259667),(1585,981897982156210240),(1586,12987079838376621940768),(1587,1148557008100319422),(1588,12544200348019940556805),(1589,139101375791268),(1590,1261054627055607827),(1591,314466089898014508338383159316),(1593,9408979024651467980990),(1595,3394583749617892139028),(1596,1720545490481061935),(1598,1589840494832894014),(1599,10330505466592283009046),(1600,170432825565209),(1601,12987070831176964505632),(1603,208915598762076),(1604,1711436584052031547),(1605,1720444884831576111),(1607,1720444882952527919),(1608,12618144960200697331785),(1609,32038895664264827462058000),(1610,1139542110049312935),(1611,17047216301),(1612,170427591024662),(1613,572024229797994543),(1615,1711436584052072507),(1616,10330559509787811454981),(1617,68725181423645),(1618,886471457437845056170932953120),(1620,2150175607069564678944540112306220),(1621,140204444229801),(1622,140203236393136),(1623,214020291254243630300654520572190951057104303491694596),(1624,1148557009710751906),(1625,37782141979249549630447638),(1626,905332389907144840),(1627,99135754491495030974652441),(1628,115465402853049207104331808),(1629,11806488233050628382752),(1630,108312969494662),(1631,10330505466592283009044),(1632,1441220604597854240),(1633,1585336894333091865),(1634,767597181818255697933941399602),(1635,10920940888539839766533),(1636,25577694894906750154112539950533017660213428428818),(1638,115465402853036562720612384),(1639,140203236532443),(1640,14093884496543492988990),(1643,210015244632123),(1644,10330613570575056158737),(1645,1585320400450560032),(1646,1117003217700716560),(1647,10920936402532599889945),(1649,14905446628855839596585),(1650,1711471770773463132),(1651,38387896273750158592942105),(1652,108202698242201285109817351),(1654,19647332235236435579551764),(1655,391859901523566642),(1656,1535794549719973938),(1657,1139547059999326365),(1658,1139540462862303419),(1659,15827729787694776238094),(1660,9408947485158948569250),(1661,3468379739161513762841),(1662,3800358069446904061959),(1663,38386973864499874327928857),(1664,14942245541958624911366),(1665,62871780364736985262334088),(1666,571978045544669192),(1667,15503827145),(1668,12987449133546267705376),(1671,869299193029853337),(1673,572025878662660121),(1674,16980082875),(1678,981897982156251301),(1680,2941239),(1681,122408425186410819356295234),(1682,119688342092277903713206338),(1683,66796287786463161051414536),(1684,1121520015158870080),(1685,1261089810957910024),(1687,12987070831177568526368),(1688,12987070831176427241489),(1689,106115355779234),(1693,2398355985747843219478),(1694,614076292537053566372701347893),(1695,29319919527918515347783700),(1696,15384998935374231478297),(1697,1720444885033402462),(1698,114852565098906733662429217),(1699,66498484090639526938181777),(1700,1148555360443285679),(1701,7564052382712339865754),(1702,12544348966810663755801),(1704,123314344747336099095494722),(1706,170428664791065),(1708,139103321890973),(1709,75864707303737255176667168),(1710,1396172513696170031),(1712,421967749342159459622477478531062644752388),(1713,11806479192864682352657),(1715,13208945174268498165798),(1718,4685864846377076596744),(1719,1261055728781828116),(1720,14020088505352483135548),(1721,93699130478919416346640409),(1722,1148544911525945506),(1723,13960323248),(1726,4686035996358868451388),(1727,38388006895683748747452445),(1729,3579082729299630096406),(1730,17114833084),(1731,11363757328498919055401),(1732,1139516821281841314),(1733,188025011888213),(1734,309514329740872988338164072470),(1736,12986944727637813633041),(1737,1139547060267884750),(1738,15168086189),(1740,28413151353713248545513494),(1741,15839584420),(1742,188022595969049),(1743,9076798001593970114583),(1744,15839584452),(1745,15503753325),(1748,136905171460193),(1749,1540300897388216345),(1752,1148557009912316094),(1753,38386604889075008240263193),(1755,1540353673946374166),(1756,4612122917624860639254),(1757,114859759342597481028755488),(1758,15717068780757343856017412),(1759,1540278906820018201),(1764,238046415101972),(1766,10330613566177009647636),(1768,3210116313278843166745),(1769,12544222866020157857817),(1771,136905708019893),(1772,12986944723789791436832),(1773,140202632265903),(1775,436899747228958749),(1777,10330613578271906013204),(1778,4612235510914549817373),(1779,1148544913740783817),(1781,846776247090618516),(1782,140204511650014),(1783,17114833116),(1785,140202833731774),(1786,11363577191111095369757),(1787,257519336601526065335468851208),(1788,1720444884026638383),(1789,139102986444957),(1790,1121489227089125521),(1791,1148554809681035464),(1792,1148557007965921437),(1793,1787976885251268612),(1795,17114652807),(1797,1540298698364862486),(1798,46733606690841),(1799,136904700387367),(1800,240186664340723270208700227606),(1801,4685909895569302102041),(1803,262470492295739760873408970758),(1804,9187347846801680384148),(1805,463918595274326057),(1806,11843246591219194896409),(1807,4611978786491584479254),(1808,3468379745757778223129),(1809,11806353092076256960529),(1810,4612077878327770497053),(1811,15680200877151237996552),(1812,16980574422),(1813,1878068121400131637),(1814,8302034753246813757597),(1816,11363757346092111798297),(1817,887308094182588581),(1818,1010196854899879905402200621122),(1819,139101979844796),(1820,31133308234798268361678855),(1822,5111632738773631978111855227928712),(1824,139102986338472),(1827,1121519464866627680),(1828,841883854657747412419073966085),(1830,102770058275970783923052564),(1832,479138343962291102634094280808997119688736),(1833,1950128462002274342),(1834,77078356160943125211398301),(1839,140202632405182),(1841,1441221704109490201),(1842,175926223011865),(1843,262463237744544753136515039236),(1844,1819512527936544812),(1845,1071986467646464175),(1846,15503753380),(1847,153933775577108),(1848,462804790350056340991316879557594156417028),(1851,200118431686700),(1853,76473265944715673285705885),(1855,11437553330685716373529),(1856,38387453493361538668937248),(1858,16980082852),(1859,1008928926910300366),(1860,15385147560759206117436),(1861,1860038328989499417),(1862,12986944728737795022865),(1865,37783433354946639397535773),(1866,123159665246233),(1869,563003285574426689),(1871,3800466176181677662233),(1873,1062184593451192374615928389652),(1874,1261061223655587860),(1875,16980386011),(1876,140204712763580),(1877,16980435108),(1878,11474370266987869519910),(1879,136904701288601),(1880,3468379744108309430294),(1881,139102986444973),(1882,139103388999853),(1883,572004987136352281),(1885,140204712976574),(1886,13023815693936053395461),(1887,124258237055125),(1889,15237506058024618049574),(1890,68310360011387797246804053),(1891,1148544913740849359),(1893,8301904132363334844569),(1895,436896998315434009),(1896,14093884498193632993367),(1897,136905708019881),(1898,140204444541154),(1901,139104932528281),(1902,74961702850860256047923352),(1903,31133234447846165530746900),(1904,572010483352510493),(1905,12618036865013211799574),(1906,136901546721364),(1907,68009198652320438912565405),(1909,15385147574503101579341),(1910,4686035998008135983121),(1912,85771571437601),(1914,1013431975707672733),(1916,11806208974137992618001),(1920,1585320401457225760),(1923,136894969708568),(1924,130855843766437),(1929,6247145584145743035067464222392326),(1930,16980181053),(1931,136905774579814),(1935,1335320),(1936,9335047910074916995096),(1937,122113314174702019414401056),(1940,16980246704),(1941,9335115473968086614172),(1942,55617266207344130883035289),(1943,85765463941141),(1944,16980435107),(1945,15503483004),(1946,16980148387),(1948,14647097636781151133702),(1949,119687567288493311217205314),(1950,170978420686877),(1951,1531274456545263635),(1952,12987070831177568526401),(1953,1396163717401845785),(1954,3800443658184346378260),(1955,1108016365720846471),(1956,869299194036486289),(1957,1396172513494868009),(1958,1950115267661439017),(1959,1261021640901402632),(1960,31132127436007019819221000),(1961,1148555360645005502),(1965,1860038328989302809),(1967,112163609419925),(1968,126455716831366),(1969,1062973768954380456),(1970,7121289991448763343008),(1971,10330613577174004998166),(1973,4685909891719535009814),(1974,17047683159),(1975,436899747228983361),(1976,1261061224729354257),(1977,15089914069593136472110),(1978,2150190453584401461496005454520324),(1979,4612122914324849532953),(1980,2576128492272046993798198600974340),(1981,2109610781212689651809977171755033),(1982,11806353092076257017881),(1983,1711436585126027349),(1984,10330568534581466963993),(1985,1396172513494843433),(1988,572025878662881333),(1989,15384967400829514850329),(1990,170436315299878),(1995,262463237744553761984097738756),(1996,170428463538214),(1997,14093884496543895789647),(1998,4021867631414518071340),(1999,2150098845719447346883892655210500),(2000,1000352269719158943043914375200),(2001,12130544221903226470881691335905116169),(2003,46525129998359798723265975957856714777),(2006,58337459990954185596313753),(2008,1711436584522055740),(2009,262474118076930293647676858374),(2012,15385147574503235821645),(2013,13208422760010325221414),(2015,12987070831176427577376),(2016,227055460081702),(2021,63475284052849770200481939),(2022,10330361342607443001351),(2024,945862663279975253389777682526),(2025,1720444884832075841),(2026,15168282820),(2027,732948758678933967724783665156),(2030,9335065917328211706009),(2032,227056332455986),(2034,11363487112520941248532),(2037,2398355985748044521497),(2039,17114652870),(2042,7121289988698641997972),(2047,140204511649982),(2048,17114652838),(2049,9371648620261259255829),(2051,1148556451766411303),(2054,1035947774888738918),(2066,869298094524989473),(2069,14020088505352482988085),(2070,114859316620739711664037924),(2072,14905446628856040955950),(2073,6198808639032118452264),(2074,8264952076524132671509),(2076,2150158272886700134584116373004294),(2077,2535563671855448907461402672087084),(2078,810733705034899477),(2079,4612122915425703338009),(2090,6678405983748827086872),(2093,9371648620262064889941),(2095,1139548706112372898),(2098,15089819494548301324294),(2106,1112499071472804004),(2109,1116978479696093205),(2110,9371648634557662142485),(2111,8264843990133075779605),(2113,1108012517094187174),(2116,29319845718424222372667412),(2124,188022998622293),(2126,436899747228958785),(2135,309514329408786528776199782420),(2137,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c186c30d013d 0xcb42e787fa832f 0x65c4348b45077e 0x193a1a1c029008a) (w 0x3c7c1a186a30d4a 0xcb475a84351b52 0x1141df8029168a 0xd0e2e7819710d2)) (q (w 0x2be46d082f91c6d 0x2d1419683430c56 0x21a402283bf0052 0x10d2022c5cf032e) (w 0x68c47543438dee 0x10d628a80448843 0x36842418eaf1c81 0xa447789450c56))) (q (q (w 0x10d41a18045032e 0x10d628e80448687 0x23bc203861f1b41 0x1a1c21a84270006) (w 0x117423181970052 0x11428a85cf0686 0x1160d78a768053 0x65e28e85110fdd)) (q (w 0x153c3588b950071 0x23dc40887c7075a 0x17c42c183171442 0x227a01cc1150d2e) (w 0xa840584343950a 0xa8681988d48163 0x230218bc317145d 0xd7443e42a18542)))) (q (q (q (w 0x1014736442791f2 0x12ac740440583ee 0x129402d8cc908ae 0xab4610443598be) (w 0x1dfc66b86d31efa 0x129438a871d13aa 0x10d222ec1b5073a 0xe7422e8c7f020e)) (q (w 0x43429c4435836a 0x1206413871f08bb 0x297c18a8e0f1b7d 0x3f4c41388230ede) (w 0x123e0148115073a 0x3f4c247814d104d 0x4341a1414d873a 0x1e043b7871f136a))) (q (q (w 0x24f47e988271042 0x2024465895111f2 0x5321a1c6970052 0x21ca0a6c029022a) (w 0x18cc1a1448f81ba 0x2d1476a809f0642 0xcd21a1c0250b9e 0xd0c2e786870a62)) (q (w 0x2d14190844d10de 0xa40948521004a 0x53634b814c8687 0x17e420481fb0d65) (w 0xe740a68633189e 0x104407b8ed5013e 0x145c49f88fb129a 0x173c01486870686))))) (q (q (q (q (w 0x17e40fd8b10829b 0x1ac2e78687042a 0x944e688cd1262 0x856014850d0a22) (w 0x27c34b84811fa5 0x21bc10a86331daa 0x2334498806b0b9e 0x14342888025139a)) (q (w 0x273447d844d0052 0x940a6850d0a22 0x8566cf8b8c829b 0x31845d38ca101a5) (w 0x1dbc38f8cbb1526 0x34e1ce84a50f02 0xe441ce898d013d 0x23ec28688f88687))) (q (q (w 0x13560ce8b8c8903 0x532273cb0b0049 0x24120a6c0251616 0x198415288b31a26) (w 0x2fe4242847b03f6 0x139c2128423001e 0xb84356863313ce 0x16ac01481290a42)) (q (w 0x9445c82590856 0x173c0a68da90c86 0xd1c7e544238d0e 0x2c24281850707e2) (w 0xb8435684050846 0x22e42e7868704b2 0x4a429089e7004a 0x190c21585ab0052)))) (q (q (q (w 0xeca202c14d1b52 0x101400381d703ba 0x11dc215844d0856 0x1a1c38443b3829a) (w 0x24321d9c3b3080b 0x309c1dc4423821a 0xa21d9c3b309ce 0x10ac0a685ab1d2a)) (q (w 0x12c444184348773 0xf2c2de835d0d56 0x209c4128781143e 0x2e2434b82371fa6) (w 0xfe421a4477873a 0x221c4b98949124e 0xecc186806b08ee 0x36a4319802909ce))) (q (q (w 0x10d6215844d029a 0x318c12c82e10d59 0x7cc32086431482 0x23dc49383f71cda) (w 0x36a421a889510ea 0x94343806b0b9e 0x53401484e70766 0x1a5c67343b98772)) (q (w 0x18cc46a82a1013e 0x173c6d4844d1daa 0x10ac43888c10052 0xee40a683b309ce) (w 0x17c449e42a1880a 0x20ec152860a8767 0xe442bc80a90836 0x27c31f80051126)))))) (q (q (q (q (q (w 0xa40a684a50be2 0x24b4288893d1286 0xa9420d40058542 0x18fc449865f0af2) (w 0x17f2054c14d0052 0x236c2a084090692 0x2a404f83171ed6 0xd0c4fc883b099e)) (q (w 0x24f408a80051292 0x1a1c464892d0a22 0x1014014814d036a 0x1615080a711ee) (w 0x417a054cdff013d 0x3ccc45c87fb0c86 0x1abc5a285cf1b52 0x24e218bc14d004a))) (q (q (w 0x209a1a1c8ef0a22 0x2f24367835b01a6 0xee604f839d0d2e 0x101476a86331196) (w 0x6d42a785cf1b52 0x1418b83430052 0x14444a882a1029a 0x1b4417b809e880b)) (q (w 0xa42a784d7100e 0xa8400283170686 0x18cc1dc42f7829a 0x231c2e78da91daa) (w 0xd0c01481b50a9e 0x24d40a68005062e 0xbde15082f7080a 0xc844478741013d)))) (q (q (q (w 0xd0c2a7802505ee 0x53400282a1062e 0x23e401c830c800b 0xd0c00288f50a22) (w 0x53401480a7062e 0xe6c63b40058542 0x254428889348073 0x3440708e70829b)) (q (w 0xbde288893c8543 0xe446d84317925a 0x31f42db43b98af2 0x29c70688f4880b) (w 0x4a41748271062e 0x9c628880050052 0x3684119844b17f1 0x2d141dd861f1d56))) (q (q (w 0x9c41fe800505d2 0xba401481290d5e 0xd547f54233800a 0xeee5ba88f684e3) (w 0x8cc215828d0899 0x1c7409b42339e62 0xd2c546428d8eda 0x10d64e38af487fb)) (q (w 0x1842226cfb31635 0x298c18984779356 0xb5c25287491cce 0x43423b8c80890b) (w 0xb9617284e488ef 0x306a272cf771279 0x268c3ac89a9198a 0x232a273c2d70dea))))) (q (q (q (q (w 0x13ea281c8c90dea 0x257453884ef08e2 0x40fc26b85a70a5a 0x26a407182d71c42) (w 0x1d8453c8759134e 0x247418944719492 0x209c411876f14be 0xf431985831da2)) (q (w 0xb5c49f88c91b52 0x8cc1a18517000a 0xf601481150856 0x139c1ab8ed311f5) (w 0xf481f88cd0b9e 0xd0c28b80290d0e 0xf6002842b0466 0x23e2273cb75013d))) (q (q (w 0x24f44658f77102a 0xa4002803d129a 0x8cc1a185110a2e 0x178c27944fb8856) (w 0x1d8437e8a791036 0xb5c5a681df05e2 0x24f42e780e30a9e 0x145c4a680050052)) (q (w 0x10ac11983430a22 0x3ddc05388f88a0b 0x145c014894d127a 0x10ac11983430a22) (w 0xfdc4dd4507800a 0x77c4ae8e6d0b9e 0x176c0718471207e 0x145c01480050d0e)))) (q (q (q (w 0x13ec21582330686 0x1c7475245318a0e 0x2fe40fd83130eda 0x45400282d70896) (w 0x145c49f80290a0e 0x382c6a245398a62 0x1c7440d8409026a 0x1bf458489a71836)) (q (w 0xbc400187590ec2 0x185c13b81df03f2 0x1a1c29c8da11cda 0x8cc1a182d705d2) (w 0x13ec10c80050856 0x24fc0148507022a 0x14e629885cf0a2e 0x1dbc37e82ed0625))) (q (q (w 0x2e1c58442ed85ae 0xba434381f90006 0x173c28b893f0432 0x37c0ef82ed0f7e) (w 0x14c44a18539019e 0xd0c27d8507022a 0x14014842b0466 0xb9c29981768ae3)) (q (w 0x2c24353800b018a 0x1e2c200844b1a3a 0x9dc139809f1b42 0x209c2b88ed104a2) (w 0x1a1c0ef827505da 0x8cc1a1851105d2 0x45427d82190856 0x173c43d89430a0e))))))) (q (q (q (q (q (q (w 0x145c49f8da90c66 0x37c06780cb0a62 0x27e01480050a72 0x1dbc4138ed10619) (w 0x112c5fc81fb0626 0x36a4319809f1cda 0x141c08a8531127e 0x145c014800505ae)) (q (w 0x27e21582330686 0x4dc49f821d08e1 0x45401e8de30626 0x26a406d85170bb6) (w 0x277c3b0871d0eb2 0x8cc1a182d7013e 0xf601480050856 0x24f4282866511cd))) (q (q (w 0x1d8453c803d129a 0xd0c04f80db13be 0xb5c21585170a22 0xf61198029000a) (w 0x39ba04fc0a711e9 0x3164ef87610e3a 0xa40d483d70009 0x13cc21c85bc82ef)) (q (w 0x29e450f82758276 0xf449c80290e3a 0xc9c16642e78466 0x1ac03388d5108a) (w 0xf449c802900aa 0x27bc49342cd8466 0x292448281df059a 0x154417387611bea)))) (q (q (q (w 0xb5c0d481771292 0x1401480db0466 0xfdc6d18e9282ef 0x157462584f30cca) (w 0x277c3b08a7901b6 0xb36014800505ae 0xb3449f850d1279 0x5de119817710de)) (q (w 0xa40028ed509cd 0xb362e782331292 0xeac26d81e10909 0x31dc5ce83d9074a) (w 0x153c071810d033e 0xbb61a4902485cf 0x174a1ebc1911cdd 0xf400282e90e22))) (q (q (w 0xdb418644398b9e 0xb3601482cd000a 0x112e01e850d1261 0x112c46684770619) (w 0x143440a80050052 0x112e286893e861b 0x73c49f430d861a 0xc3447d83570052)) (q (w 0xc36119886f000a 0x21443bc881b0791 0x15642a48a690dfa 0x1a5c1ab84a51346) (w 0x14341864471873a 0x188447642cd859a 0x3b4c19a843906ce 0xba434381c30b9e))))) (q (q (q (q (w 0xb3443e803d000a 0xd5c0e7417782ee 0xa4002823312ae 0xb340bb88f9127a) (w 0x73e1cd8e1e82ef 0xcd60da830d821a 0x255c002836d0151 0xa40bb894d0466)) (q (w 0x160b982cd007a 0x92014c5171259 0x54497403d8642 0x35ca054c50d125a) (w 0x9408a80e32166 0x24b449a890915aa 0x16ac4fd850d125e 0x15045ad41738a2e))) (q (q (w 0xb5c1ce8a8c82ef 0x545f780f68467 0xc861bb8024859b 0x136c37783610e99) (w 0x246c01183ab074a 0x26c48578cfd15d6 0x153c086819f07b2 0x1446788d11186)) (q (w 0x9407182d7014e 0xd9e46486851bae 0x2e4475485a30f2d 0x1a14446869d08be) (w 0x10e41b388d48873 0x14344668515109e 0x1d8438087ae86cf 0x282c751820907f6)))) (q (q (q (w 0x38c1a88361172e 0x2f0428184d70096 0xb5c46888c31192 0x12e465840f022a) (w 0xa8c7a980a1166d 0xdec6018cf90c8e 0xc4c1c881fb0a6a 0x45434282d71e86)) (q (w 0xc7416342a385a6 0x20bc0df82a3004a 0x1efc3b7871f19b2 0x233c207888d133e) (w 0x232c08a80a7000a 0x384401242a3919a 0xa8c43881a90f06 0x14467840f119a))) (q (q (w 0xa8e4658115014e 0x29c002804b119d 0x6446e888c88873 0x10e4012831d1822) (w 0x29c465840f111a 0x304221cc005119e 0x12c0124485863a 0x10e443881c3090a)) (q (w 0x14467888d0546 0x28ac34942a3814e 0xd9c34283bf0546 0xd9e18e80248547) (w 0x19cc7b181d30ba5 0x20ba21cc0050d26 0x6a40d68a2b1e92 0x232a273c3bf0322)))))) (q (q (q (q (q (w 0x235c3498689183e 0x2dbc01244fb8546 0x21c41bc8a2b09ce 0x232462c88b7053e) (w 0x127c3cb86530ace 0x1224330865908fa 0x223446a89ed0c3e 0x29c2158005077e)) (q (w 0xde646682a311ae 0x28ac18e836d0049 0xa8c46b83bf09f6 0xde64648379119a) (w 0x14467850d0095 0xefc5158379014e 0x1b52025c31d004a 0xa4c70c431d9666))) (q (q (w 0x9416a83770b7e 0x1efc38f821f03da 0x3adc4f1810f10e2 0x29c2158005119e) (w 0x232402582a311ae 0x1434465851b109e 0x64c1be404b86f2 0x1bbc39987a483db)) (q (w 0xa8e3b78afa8527 0x15bc2b3869d0f2d 0xde63118b0286ef 0x4da1bec5610561) (w 0x95a24fc06101be 0x234a12bc2090416 0x36241ee44e78096 0x145c46944fb87c2)))) (q (q (q (w 0x15240aa81868a07 0x98c05986b70136 0x1c841ad83c7054a 0xb7402a8b2b04ae) (w 0x299c6b78c6d0cce 0x674677839b0596 0x1c7c3b78781022a 0x35344da87bf0e5a)) (q (w 0x103c6df87b7142a 0x21c426881c109ae 0x28541978d4d105e 0x36fc3df87b70e3e) (w 0x230446888c3022a 0x14467840f0096 0x26e46588c909ae 0x61e3238e6b0db5))) (q (q (w 0xe6c63b825717a5 0x12c0d188c08597 0x12c84e88c08a0b 0x3ce2283c54f09ae) (w 0x3ec012453197c2 0x14ce1ab87ac81f7 0x1c5402489a90595 0x14e6086839b090e)) (q (w 0x1dbc4da8dbb0595 0x44c3e887c90f02 0xe6c08684870a72 0x233c46888c30a9e) (w 0x232402588c1000a 0x23544638515109e 0x92165c5110a0a 0x141c46442e385c6))))) (q (q (q (q (w 0x141650a87c0890f 0x235416584871195 0xc6e18d8024890f 0x141e3d9881b16a5) (w 0x1574283872702d5 0xe061c080248a73 0x920f4c1e90049 0x269401243238646)) (q (w 0xbfe17f80248ac3 0x92181c3030049 0xda401243018602 0xdd61ba802486d3) (w 0x92182c3050049 0x3d40124307860e 0xbee17d802481eb 0xe3a18cc3190049))) (q (q (w 0xb84012438f85d2 0xdbe1b7802485c3 0x921b8c3710049 0x7cc01241ef83de) (w 0x7de0fb802483e7 0x7e2196c2e90659 0xbe401241f985d2 0xe161c2802485f3)) (q (w 0x922b7cb630049 0x2f8c0124027804e 0x169e56d80248ae3 0x922dfcbeb0049) (w 0x30bc01245c3985a 0x17c61748c4c8bc7 0x922fecc950049 0x3864012460b9822)))) (q (q (q (w 0x19066f580248c57 0x92325c6f30049 0xba4719464f9ab2 0x1a1e3c180248cdf) (w 0x40d2361cfdd0049 0xba481e46cf85d2 0x1b6e82a80248da3 0x92297c52f0049)) (q (w 0x3cb401241bd837a 0x1bde83a80248de7 0x9217ec2fd0049 0x2b54012470194aa) (w 0x1cce45d80248e23 0xe22042c0850049 0x3fd4012438985d2 0x17d617485f48e6f))) (q (q (w 0x923a5c2e91019 0x365401247839bae 0x1d603a80248f17 0x9215ec2bd0049) (w 0x3f401243838706 0x17062e0802481fb 0x923c6c8b90049 0x121401242c7858e)) (q (w 0xba61748438804b 0x10e6278866d16d9 0x251c242c0051281 0x73e09081ce8f2f) (w 0x1e6649e88091485 0x3f323cecc1312a9 0x173c20147a58222 0x1ebe4188a4c8807)))))))) (q (q (q (q (q (q (q (w 0x1bbc1d283ab0e99 0xd607c80348fc7 0x3e5a07cc1e105e9 0x14ae16b83130a56) (w 0x25623f3c6690bd5 0x133461147fb9b0a 0x1f9e3f384ee899b 0x1762406c0e31279)) (q (w 0x11ee310866108f6 0x1db438e86111279 0x43410182d70626 0x29c1b38005129e) (w 0xc4a40ac3271196 0x37c2b5428d851a 0x2bec1d3852a8ad7 0x24f21d3c1e303c2))) (q (q (w 0x29c53d895908ee 0x64c4d7452b902a 0x21f45be810d075e 0x2da417ca4b0252) (w 0x203409b83d700aa 0x434640876d0e3a 0x14ac41788cb059e 0x2de5258815114a)) (q (w 0x2de05b88150d25 0xf5e3cb8015129d 0x1a0e35482e10d05 0x20be170836f0609) (w 0x22fa41cccbf126d 0x159452c483b869e 0x19946f245658b36 0x9c61cd82708b37)))) (q (q (q (w 0x1c4a422c51b128d 0x21363ed830f0cd6 0x1a3435385a30db1 0xc4c4d58c7e90a3) (w 0x24fc08682d7033e 0x1a4c2868f0706ce 0x29c5d088c90406 0x144a0868909ea)) (q (w 0x19ec7af830490cb 0x308c12f8c6b0906 0x3da439c831149a 0xc6c16340f7802a) (w 0x223e0cc8af0858f 0x39320adc25102b5 0x2bea128ca69142a 0x399c12581838306))) (q (q (w 0x59c135801d02a2 0x1d8439280e902d6 0xc42125c4db171e 0xc4a0bdc17b02fa) (w 0x1c1a0bec201023a 0x5f4135808f0dd2 0xfe40ca817b02d2 0x1adc279824b07f6)) (q (w 0x1d9c625866509b6 0xb5c2ae80e904a2 0x206c3b08a790e4a 0xc4a047cb8f0dfa) (w 0x13ba0b4c2d70306 0x1bf453c881b1ae2 0x10047ea41838ec2 0x2054194885c8497))))) (q (q (q (q (w 0x205615f83da8e0f 0x1d1a449c99504b2 0x16f42db84b10afe 0x21f44558956913b) (w 0x227e1a4835506ae 0x3eea451c51b12a9 0xe742e648a98fc2 0x3e244a645cd8406)) (q (w 0x255428e87111146 0x29ec4ac48ab91f2 0x255419588ab1163 0xcac53988b69157) (w 0x22ac4ab88b992aa 0x22ee5f489549157 0x3c1c13c854f0a7d 0x22941678d0f07c6))) (q (q (w 0xcac451894d0252 0x255445d8a4b1156 0x239229fc8b912ae 0x35fc2e048b9835a) (w 0x3b6c4ab45c1875e 0x21f45de85c1117f 0x292c342853f0376 0x255419588ab1176)) (q (w 0xba229fc8a3129a 0x1c1c29f83830c3e 0x51c45b42e992aa 0x25544ab8a750856) (w 0x25543838a7a8b83 0x22ee1918a7a9157 0x253c101839b0532 0x255429f88cb000a)))) (q (q (q (w 0x233e44e8ce29187 0x64445588c311f1 0x12d405348c38b82 0x21f441e85570b72) (w 0x6444aa81bb038a 0x26cc4128a1f177a 0x253446189590b82 0x6e421345b99146)) (q (w 0x23e40858a45107a 0x26cc41387810b72 0x230c4ac8bbd0406 0x2554002894f0b82) (w 0x14fc46588a3129a 0x9bc32c410b8322 0xee45464427975e 0x6bc14180e90b6e))) (q (q (w 0x109c3238afd10fa 0x187c1a485411e0e 0x1a844528c2313da 0x255409489591496) (w 0xb5c29f88a3129a 0x16e65c58c588773 0x228c4a683b914e6 0x3c1c1f58bdc8773)) (q (w 0x25341dc89570252 0x14fc46582031146 0xee64aa8005129e 0x25541dc8323117d) (w 0x4a42a78f068b83 0x22fe4aa88a3129a 0xee61dc88bb12a9 0x228c4a688bf0e81)))))) (q (q (q (q (q (w 0xee62e083b912b2 0x17061c280fb0601 0xe0e1dc838311f1 0x940538eed12b1) (w 0x42c451894d114a 0x20f41c18957117e 0xee447c895501fa 0x3f61708f64804b)) (q (w 0x42c012862b0e6e 0x25541dc88f90e0e 0x230e34b8ad0804b 0xd244ab838d12b2) (w 0x42c451894d057a 0x22fc4aa815d0e0e 0x22942ff838312ae 0x961dc88f9004a))) (q (q (w 0x22c215ec8a90ed5 0xd8c3d643838e0e 0x255a1c6c0e90aa2 0xe0c364838d05d2) (w 0x228c4a68025127a 0x964aa83b911f2 0xc841708d3307c5 0x2e0c1ee42e98ac2)) (q (w 0x34cc41e836b00d2 0x180445282a505a6 0x2ce44ab436b8406 0xba41b58a991216) (w 0x253c45280a70406 0x232c451894d000a 0x23e4383810b0a7e 0x9443e89550772)))) (q (q (q (w 0x42e1718300804b 0x2baa174c8ab11f1 0x16144aa436b822a 0x80c80089688707) (w 0x28fc2d3438d83f6 0x27425680aa8773 0x2ae01f86f0813b 0x3a32256c1f30609)) (q (w 0x151c082453f896a 0xb2c28688cc820b 0xd244d083848597 0x22a63668fd10cce) (w 0x234a0eac0e303a9 0x26c42748ab8a36 0x22c628b88c71156 0x10e245fc25d15d9))) (q (q (w 0x17442e983f703be 0x49c0a5443981c6 0x27b4165407380e6 0xfe4258843e8597) (w 0xb2e16588d291a3 0x234a46dccbd0ba5 0x26c07b48dd890e 0x231c455884f1192)) (q (w 0x2f0424388cd1196 0x232c45880f68137 0x234c24388cd1192 0x234a165c2cb1782) (w 0x26e469850d0136 0x22ae1d6820715f5 0x15d401684830e51 0x233435788dc8aeb))))) (q (q (q (q (w 0x191c21347298136 0x2234611861f0b4e 0x232c34688d50d42 0x2236464872901ee) (w 0x1de42bc884b1225 0xd5414182510b6e 0x230446481af01d2 0xddc438428389ce)) (q (w 0xb2c2a0888d0506 0x232c46a809b119a 0xa0e464872901ee 0x12c62c8b8b1181) (w 0x235404d88cd11a6 0xb2e14188d70e52 0x1a241658a350d25 0x232439480f71196))) (q (q (w 0x38743e6437791a6 0x139c1c2887089cf 0xd2417c85d907ee 0x213c30f88b718b2) (w 0x234c02588c106ee 0x235414188d70596 0x232404d88cd0e52 0x13cc235801a8097)) (q (w 0x121c2888bc08037 0xc1204dc8d30096 0x140c0254283960a 0x2bf2025c09b119a) (w 0x1894535809b830e 0x69c5a142cb898a 0x3dc2ae84d701ba 0x142c28b8e2886ef)))) (q (q (q (w 0x131600a88a2890f 0x219a192c3250095 0x1ca63f785038a1a 0x1ca428784c51089) (w 0x12c65585e8909f 0x2a405b801512f2 0x24b2054c84f090e 0x2a4714487192f2)) (q (w 0xe9e1d38a488153 0x2214421856d0981 0x2dbc0c881930336 0x25f442789470983) (w 0x167428688b509a6 0x134c260897c911b 0x2a644680a88983 0x54002850d129d))) (q (q (w 0x22d42ce84c0911b 0x2a43cb888d1c52 0x1480640a9909e 0x25e43f744c19002) (w 0x544968797108a 0x2dc42e48458096 0x211405bc9551146 0x202439a4845890e)) (q (w 0x2dc4228e29064e 0x16662cc8800816f 0x3a9c15f875f1001 0x2a445a8d9312e2) (w 0x216a054c0b70a1a 0x1e6205bcf2f0da2 0xc6c36183dd0ae2 0x20c428781c7098a))))))) (q (q (q (q (q (q (w 0x6f42f444c58152 0x24f43cb89790096 0x24b4262885b0152 0x14344a341bd890e) (w 0xebc63b41bd837a 0x25f483d85e98326 0x193a361c867110a 0x2a43d747358152)) (q (w 0x134c2a086c28f33 0x22d439a87991b26 0x134e26281bd0a1a 0x12c1d7806b1ea1) (w 0x24bc41887110ff6 0x434002894f090e 0x1fbc38188e90326 0x2a47148367098a))) (q (q (w 0x134c0de8015114a 0x4341d789ae837b 0x1bbc3174487833e 0x336c65444a18942) (w 0x6405544c59ca2 0x3b2055c447087e 0x111c21f8019007e 0x41c08886e48033)) (q (w 0x8dc46c8886807f 0x252c00a895881db 0x6b60d689b6887f 0x264a0bcc57502f1) (w 0x2762223ca15136a 0x2e72269c4d706ae 0x35043bc45758cda 0x2ac41e588e90cda)))) (q (q (q (w 0xe740da8349070a 0x150434a858c8d87 0x1b9610c89ed1846 0x3a144f685410d85) (w 0x145c45b4703927a 0x1cd610c83bf065a 0x27b441684bf0771 0x1cd4452861f1d0a)) (q (w 0x19223ccc219004a 0xee40e98a891a2a 0x20b439a8799097e 0x2294364861f13da) (w 0x8640de88f9004a 0x17144ac4649800a 0x83441e45c58c92 0x268c3b0871d03aa))) (q (q (w 0x187c49e8711113e 0x171402581730856 0x9442e81bd11f2 0x13340e9866e841b) (w 0xd240028d851d0a 0x17c43641d38432 0x203442e44cd81be 0xffc53845c5804a)) (q (w 0x30426d87890a9a 0x1334250862f05b6 0x29e4436806b00b2 0x1c7409a8a690ef2) (w 0x1660da82f50ec2 0x1644ac832d14f5 0x2544436806b062e 0x8344a681b51222))))) (q (q (q (q (w 0x941df821910ba 0x195a02cc5c503a6 0x1f74113821d1ace 0x1484128891f08a2) (w 0x15041fb85cb127a 0x187c4f685d90ba6 0x74c2e2805903be 0x25340da8005129e)) (q (w 0x9442e8219041a 0x1c0c042895880b3 0x9442e88a50a42 0x80c10c820d129a) (w 0x306002894f00b2 0x74e0358b4119bd 0x2144ac86c30dc9 0x27b42a088a505ee))) (q (q (w 0x8344a6802510ba 0x253c02c82030432 0xbe445b42db800a 0x30416d82f798b2) (w 0x184082405980b2 0x287c09d81350aaa 0x7bc02540c18e3a 0x2f941258952820b)) (q (w 0x308c62c86770d46 0x7be02c804b0692 0x174468e84010a41 0x19dc3518be516d2) (w 0x8e4349424b8c3e 0x1e1c2e88d770ce6 0xb6e30f848308fa 0x5ac6e980170675)))) (q (q (q (w 0x10ac3928a790276 0x1d8438b8111020e 0x268c1288a6d0a42 0xcee06e81b50e12) (w 0x17441ffc3f709cd 0x253419d86731496 0xcee49e802510ba 0x21f41b9856712a5)) (q (w 0x27042a082db0676 0x834012861f0496 0x1660f780590096 0x7be22c84630ae5) (w 0x10ac012820d0a41 0x16602c88f9014e 0x914025420d92aa 0x92e28a8960848b))) (q (q (w 0xb6e012850f004a 0x92a085c0f50215 0x19fc180433b8a1e 0x3ec190873686e7) (w 0x3d417183028803 0x24b42a8887888a3 0x118e34b852888b3 0x1c4a250c5510a51)) (q (w 0x128444244e79a42 0x12246118a990d2a 0x25f44a388b50636 0x3f42b0452985b6) (w 0x3f618d81bb0802 0x221434b84a1128d 0x210a07ec0fd0803 0x3f41f344a19dda)))))) (q (q (q (q (q (w 0x3f64be82db0a52 0xc8444285571185 0x25f41a4883107ce 0x248a07ec2db01fa) (w 0x3f2092c125024e 0x2c0a07ec0250a2a 0x14a628a88b506ea 0x6642bc85571ab5)) (q (w 0x22144ca85291a92 0xc841ba85ff07ce 0x1a3416d83491062 0x9407e8515116a) (w 0x7cc341889285b7 0x1a3439b83730a02 0x22d418f81410636 0x7cc58143738a2a))) (q (q (w 0xc7c0a0873706e6 0x3f40128515116a 0xd7457b40fd85b6 0x6e4711884285b7) (w 0xb6c3e888850f02 0xf9a1b9c1911e82 0xe6c1b945299b0a 0x272c348884286e7)) (q (w 0x1e045868e23054a 0x3d0416d87d1110a 0xe6c294854f06e6 0x23842bc89030346) (w 0xdcc320804a86e7 0x8b44ff8d3e86e7 0xe6c16d81ab062a 0x381c4b486010406)))) (q (q (q (w 0x68c34680370252 0x1f443a1876f0a9e 0x240c7a087c70fb6 0x1bbc6638c688357) (w 0x89410d8315022e 0x6ac1cd8b0d19c6 0x26d464f86410096 0x1e043b78743142a)) (q (w 0x153c7a087d10f92 0xdc4b78903094a 0x14e407380d48357 0x2214057835d0112) (w 0x12a442181b902e2 0x37642de8d9108ae 0x2262a7896f094a 0x1dbc3208f830095))) (q (q (w 0x25a40a580890fa2 0x1424212804f00a2 0xc0416a868105c2 0x1252027c127006e) (w 0x26a44da8a1f0eee 0x1462a787670eda 0x1ba4031801f0451 0x25a2044c315022e)) (q (w 0x2b7404482031c0e 0x12543cd8ce30ef6 0x1441cd8dd9113a 0x25bc50a82b10346) (w 0x153c4da8c9f006e 0xc3c11180188113 0x1f041fc866d017a 0x338c1ae8747115e))))) (q (q (q (q (w 0x1e043c98b0d0796 0x327c04487d10f96 0x129450a89b50562 0x1441cd854f006e) (w 0x2c3200cc96f0346 0x1de43e48cc1119e 0xe6c0278a350032 0x68c0d585890afe)) (q (w 0x25bc0948f1f094a 0x240c294854f0d1a 0x143c4b0894706e6 0x6607e802514ea) (w 0x2b1a027c79f01ed 0x19ec180405191c2 0x2be18d83008113 0x265412c8c3107b5))) (q (q (w 0xc6c044852f03e6 0x2bc170873703ae 0x2be2c2893e8113 0x147a05ec79d128d) (w 0x3f206ac0fd09ea 0x3b457f40e79012 0x3520d5c697177a 0x35618d852f0d26)) (q (w 0x3f410dc80912c9 0x1474073897c8447 0xc02044c08901aa 0x2240e38f6505c2) (w 0x252a044c31b0e6e 0x71c4508809063e 0xc7c3ce40d581fa 0x146c0e380d5116a)))) (q (q (q (w 0x99206ac0fd09ea 0xf840c881c50b0a 0x265415f831b01fa 0x22d449b82370bfe) (w 0xf9c1ba832112c2 0x89606a80891062 0x896112831b14f5 0x269c3e387b10b69)) (q (w 0x376c0c885792132 0x2654699831f0c8e 0x258445a82370bfe 0xda41ba832101fa) (w 0x89428e883107ce 0x1a1c4a380d50112 0x155c0908d8c844b 0x21fc0ca883e8453))) (q (q (w 0x15745e141959de2 0x2222132c96510fe 0x153c5de8d7d1bbe 0x99613284d709ea) (w 0x21ec4a581990355 0x16fc111839109ea 0xc8407e831b1142 0x354044883107ce)) (q (w 0x9920d5c1c5044a 0xc6c16983e10722 0x20c41f383210692 0x71411280d50112) (w 0x22220d5c0fd0356 0x13d45de80e70452 0xf9c190834901fa 0x65411282231062))))))))) (q (q (q (q (q (q (q (q (w 0x22419080d50356 0x32c0b689608113 0x35421584ed0112 0x10ac276894701fa) (w 0x5b418d88b682db 0x3b42314195928e 0x299407d819507ce 0x65604480d5127e)) (q (w 0x252c0d5c141063d 0x4a478f8089032a 0x3dc11b875c832b 0x1ea44d38c908447) (w 0x32c111887f059a 0x65426b808901f6 0x3f4276840f01aa 0x2240d589648447))) (q (q (w 0x6ae06a81291e3e 0x6ac112cbdf0a45 0x135c04480cb0446 0x6ae27680fd032a) (w 0x88e0d5816d126d 0x135c04480cb0449 0x258411180fd032a 0x12a0cac0d50356)) (q (w 0xc7c609407780ee 0x6ae45a80fd038e 0x269c0d5909912c1 0x32c44282cd0f52) (w 0x1e5c07e808901f6 0xabc42041ab832a 0x25b40a082c717ae 0x1f2406a895b01ce)))) (q (q (q (w 0x15740b682cd142a 0xf5c4a0888107ce 0x6540d580051e3e 0x13d404480cb01f6) (w 0x29ea044c12901fa 0xaac02540d58652 0x12a460540e785ae 0xf8c6fe8279108e)) (q (w 0x3eb40dd8c191a1e 0x30343e382cf2006 0x260c09089a701ce 0x4a478f8329177a) (w 0x25b426b84f50112 0x153c276800517b6 0x3545f640e781aa 0x17745cc40d581ce))) (q (q (w 0x38ac3f088250bca 0x39e3db87bb162a 0x35606a821f0111 0x92047c363011d) (w 0x35606a80fd8a2a 0x35606a80f701f9 0x25b207ec51511dd 0xf0c27641419012)) (q (w 0x9207ec32901fa 0x303a0b6c0d510ca 0x24fc2c1812109fe 0x103c53d894b0a36) (w 0x3f419484ed02da 0x12a06ac0d50f2e 0x35d459f40fd8482 0x5b67f7863f165e))))) (q (q (q (q (w 0x169476386771bd9 0x1b043528d32832b 0xab43a741ab8cc2 0x3dcc1e583cf072e) (w 0x33dc3b642239526 0x8962c289cf0242 0xf7a114c2c904f9 0x237c49b4241932a)) (q (w 0x148c01b89550a26 0x221450a8a1f01e6 0x26cc6bf8821104a 0x162c06a896f075e) (w 0x9962a780890196 0x217a00fc01f0171 0x217a05cc1a3033a 0x20fa13cc9db1632))) (q (q (w 0x217a13ec829036a 0x219a0dbc1b1036e 0x2a220d3c885034e 0x236c50c42af8996) (w 0x22d215fc3f50c3e 0x248a163c3ef0a22 0x1e844bc88ad000a 0x22d2166c3ef0096)) (q (w 0xfbc3ea82cd0a2e 0xb6e2868922859b 0x101c21581730599 0xb6c45a8f1f03ba) (w 0xb1c3ea417387de 0x1ac4410881900e2 0x101c30b8b4d088e 0xfdc78f81dd0ba6)))) (q (q (q (w 0x1e8c2a7869707de 0x2da43e781730fd2 0x26fa038c3f5197a 0xf440c804b0d36) (w 0x6d47bb87b314f2 0x29c3ea8895009e 0x1e8c203842b0a22 0x1fa41fb83e508ce)) (q (w 0x3c7c5b487cf02e6 0x1c445e8a7b03ba 0xfbc45a85d30c2e 0x3cd4038ccbd07ea) (w 0x1a3465841738f9e 0xb1e769804a83bb 0x5ca15fc2bf0f9d 0x167c44841738022))) (q (q (w 0x6de0db827c859b 0x97a13ec7b901ed 0x1ec01a425f93ba 0x1ee1da8814806b) (w 0x3e72180cfb901ed 0x6745e6431b8c0e 0xca63038b00863f 0x42204cc29d0131)) (q (w 0x32cc07b41098b06 0xda624780f6853b 0x3da1b9c6bd0771 0x12943f14097812e) (w 0xcae195804a872f 0x12a161c2c30095 0x7a402542c5858a 0xae615c804a83d3)))))) (q (q (q (q (q (w 0x12a167c2cf0095 0xc640254327864e 0xb46168804a8633 0x12a15dc2bb0095) (w 0x2040254235846a 0x20e041804a8103 0x12a03ec07d0095 0x83c025407980f2)) (q (w 0x846108804a841f 0x12a109c2130095 0x7c402541eb83d6 0x1fe03f804a83e3) (w 0x12a11cc2390095 0x8f4025403d807a 0x8ee11d804a847b 0x12a121c2430095))) (q (q (w 0x8640fc404b847e 0x8fe10c833083f3 0xcb2043c219010d 0xb747cf42198432) (w 0xe6c18a830f022e 0xcc608285d4865b 0x248a1dccf770f89 0x1e8c30e87d90a2a)) (q (w 0xf0e15f83e508ce 0xb6e1e182db0fd1 0x7ec61a8cdf0fad 0x17540ef83f1045a) (w 0x1f64035807107ea 0xf0e16d87c50112 0x2e140fd8c350fad 0x2243ec83af103a)))) (q (q (q (w 0x1f4c3438922879f 0xf0c39c89a9079e 0xb6e1f882db0f8a 0x17442ea827703f1) (w 0x1c41fa82db04ef 0xf0e192890a85b7 0x29ec3d183270771 0x1f6415f89230773)) (q (w 0xf3e1fa80710662 0x142408183d90f45 0x1a241f983f1057e 0x40c1e785a88207) (w 0x67c49185d503be 0x16ac23084650fb2 0xb6c1fa80710662 0x40c1dc85a885b7))) (q (q (w 0xb6c0cf86010662 0x257c26082bf0fb2 0x116c23084650a1a 0x14443d085d503be) (w 0x1454038892307ea 0x155c0d641039246 0xa5c56c41ad86c6 0xb6e5ed87d2852f)) (q (w 0x103c13e8a7b0fa5 0x145428e87d50f42 0xcac28d87e90f46 0x1406a87c50fae) (w 0x9dc19143b99246 0x103c13e87d314f6 0x1f543f487a10f46 0x1c428a851b0a3a))))) (q (q (q (q (w 0x1f1400287d707ea 0x9f61dc892301aa 0x1c408181d70ba9 0xfc42fb410387ea) (w 0x1f4c1fa863f0312 0x75e1ab8bc88313 0x1bd20c4c68b0311 0x29c2078b7105da)) (q (w 0x40c3ea82cf064e 0x9f43ec87a301c6 0x1e8a176c0050fae 0x1f1413e87d91c1a) (w 0x1c4491827705da 0x25e43ec427787ea 0x1f5c28b87a104fa 0xfd40388331000a))) (q (q (w 0x29ec16d407184ee 0x1f644bc8277007a 0xb6e00287d704fa 0x36fc641846b03c9) (w 0x1ecc3df87d1009e 0x42bc4df80d101c2 0x4546dc84d70782 0x1f4c53d803d036a)) (q (w 0xb6c05387c51596 0x119c1f280710fd2 0x9dc13e87d9057e 0x248c3d180050fae) (w 0x1c408187d480e3 0x40e645875080e3 0x31020c4c1890fa5 0x1bba0e0c2d10382)))) (q (q (q (w 0x259a13bcd011e7e 0x23d213ec96f000a 0xafe05388f90a22 0x354216dc58b1c25) (w 0xbb62de85bb0b0e 0x1443080d511f9 0xb1415d82588663 0xf3e2a7902a8773)) (q (w 0x29e437e88192059 0x16742cc43e58f66 0x1884167866087cf 0x55c06443ef898e) (w 0x55e1a483068193 0x1c4a1f8c39b1871 0x1bf43ed881b1f62 0x84c2fd43f38eb2))) (q (q (w 0x139c7a543f5883e 0x10961ae8308883f 0x3f222dc1df0095 0x391a230c2451ec2) (w 0x35447d8121188e 0x24fc26b80f70656 0x119626980f688c7 0x126430b870f0d6d)) (q (w 0x172c59885ef0ba6 0x28ec4da87e10cc6 0x77c3b3876b083e 0x361c57687631cd2) (w 0xd5c16b820300ae 0x14dc2f7441f81ee 0x269c3ed8d5d1662 0x107c16b87591352))))))) (q (q (q (q (q (q (w 0x380c08d87f90dde 0xb5c36582ab0a7a 0x103c300895d122a 0x22ec26b800512b6) (w 0x24c406a88fb127e 0x86c36484630a3a 0xd240ef8e848237 0x15c17782f112c6)) (q (w 0xae412c405785ae 0x46e08d89608437 0xab46718e691f31 0xe8431b8c50883f) (w 0x118e24d84a28743 0x2a62233c4a70a11 0x117a247c2cf064a 0x11f40c3445f8d1a))) (q (q (w 0x189475486bf0b4e 0x159c3c741878d42 0x214224ac68d0b46 0x340b944998c8e) (w 0x18fc1fa4173800e 0x9640f4824487eb 0x3f020f4c20f009a 0xe4429a420f8b0a)) (q (w 0x2e8c4d584228937 0x128e2f8807a8847 0x28cc526825f1201 0x1422253c4890c3e) (w 0x19dc5b4449d893a 0x119e231846689a7 0x1c2273c2112105 0x26004800f0026)))) (q (q (q (w 0x1bfa007c5690ac6 0xee42e88b690ebe 0x29344e0833d0cee 0x4e30f86af02e6) (w 0xac219ec1bd11ed 0xdcc74244ed8416 0x5ce3578173020a 0x1d227fc03303f1)) (q (w 0xb14330451f8c3e 0x4142ec42c58c46 0x32b458f82908a47 0x25e44b542918c7e) (w 0xc940e383e28a53 0xc961928eca838f 0x30aa297c1c31de9 0x7a411e45378386))) (q (q (w 0x11fc25f800883d3 0x18fc66782cf195a 0x158e16489868ac3 0x159e31681eb0ba5) (w 0x2aa2b4c11b1299 0x5e2055c0d709d2 0x3a2427983490196 0x153c50a83f7005a)) (q (w 0x91403e807082f3 0x1bcc41782bb03d2 0x41451a845101f6 0x39544f982cc8ae7) (w 0x189400445998d42 0x24622ddc4950b53 0x41423d8009097e 0x1c00680708b7f))))) (q (q (q (q (w 0xb0c10d40078022 0x3636e83df0d52 0x22008c2090635 0x1a8434e84950596) (w 0x19fc141421b8d1a 0xa0e2ec85d307ee 0x28544da8b6511cd 0x14c23042cb8a9e)) (q (w 0x168c004405381fa 0xf8415c8ee681fb 0x4347b342b98386 0x307426781c887c3) (w 0x182c2ff86470cbe 0x217a0e4c3210112 0x24046f745698ad2 0x21440ca80088b8b))) (q (q (w 0x214400441958c7e 0x61e34e81870bbb 0x3afc12c82e10605 0x173c3c6810509ce) (w 0xb8417f45f7800e 0x185c1fb84468bf7 0xaec10882428bff 0x96417281888423)) (q (w 0x341c20184e71bce 0x1b242e7878d020a 0x6520c4c3f50d16 0xb3c0cac63f08fe) (w 0x62411a85f685cb 0x1a2c00390010b7e 0x15fc1be4235999e 0xfd60dc8d4686fb)))) (q (q (q (w 0x114c1d283ab0e91 0xe061c084ac874b 0x214a201c5c31d7d 0x1ab2229c8611756) (w 0x3efc26244ad85c2 0x4b43978fd6898b 0x1d1a01fccc7007e 0x4b65478dd919b6)) (q (w 0x15fe1338133079d 0x1ae2239c4730635 0x153c4da8e891cee 0x1ae401081328c0f) (w 0x153c4da82cb1d12 0xb2c0108e888c17 0x188c04982288043 0x400470382968c5b))) (q (q (w 0x18be16b8d86852f 0xe561ca812d0e99 0xf3c7448c9f08e5 0xf3e1ab89b50a9e) (w 0x1ac2239c3511911 0x191c2d3431b8636 0x61e3468d85030e 0x1bbc68081071b99)) (q (w 0x168c3fb4641894a 0x1d431080090d4e 0x192631f89e7052e 0x2232bc0931c79) (w 0x198e31f8ccf101e 0x12a337c0671f45 0x7c41224681820a 0x1234004407f80fe)))))) (q (q (q (q (q (w 0x12360dc869083e3 0x552341c06b1795 0x2fe0c6818b017e 0x3f4a0aad05b1295) (w 0x39ea0c5c60d0c12 0x5845b4418d8ace 0x159e1118d5082c3 0x115a2d7c5870b5e)) (q (w 0x15f425885b10446 0x2ccc6fc8a528447 0x174102822c8c13 0x81616c83fc80bb) (w 0x1dec3bf871909c1 0xb64494839485b3 0x29a41cf81b501c6 0xe5638f87d10e2e))) (q (q (w 0x193461f84af0ea1 0xe7e1ce85871d02 0x1c34e85bb13a1 0x29ac0f88a5287fb) (w 0x57a0f8c34906a6 0x7c20afc1b51e2a 0x9fc1a4834b067e 0x218c0208007162e)) (q (w 0x1454288839d02be 0x3834435415f85ae 0x12941fe815f03e3 0xa04151415f8a2a) (w 0x18e43698c3f104e 0x1132140c39d0b0e 0x271c562876f0076 0xbb459984970fa2)))) (q (q (q (w 0x294c69184ab1d02 0xe741028f732062 0x326a151c23306a6 0x2ccc6ae8209057a) (w 0x173c0c642bd85ae 0x1daa0c6c0070c3e 0x22ac01d80471c4e 0xaf40c689688077)) (q (w 0x8141a982a304fe 0x57c490896f0466 0xe742a085430a9a 0x12ac3e882ec808f) (w 0xd4c7b98a5301fe 0x16b464740ff8696 0x262c3ca88270156 0x81c01d876b0ede))) (q (q (w 0xa046a881cd1156 0x13a402082eb01fe 0x24844b7804701ae 0x15042a1854d02be) (w 0x2ccc1cf403b873a 0x68c01d8a74808f 0x57c27a8b7510ce 0xee2a085430a9a)) (q (w 0xec055cdef12f9 0x15042a1854d02be 0xfdc0ef87868077 0x29a4071892b05ea) (w 0x6361e5877902bf 0x209c142872d017d 0x91c31b8609187e 0x3a02103c58b017f))))) (q (q (q (q (w 0x91e2c384ab0c6a 0x3292151c67b0d89 0x1f443f28827199a 0x14541fe81f0857b) (w 0x1fb4023860283e3 0x8141a98f7314a6 0xb5c490896f0466 0xbac07f4205873a)) (q (w 0x25bc10280d70082 0x187c73d40ff9242 0x2bf464d869516f2 0x1fac301800704fe) (w 0x150c07f82810e8e 0x68c490896f0a9a 0x150401d8def12fa 0x1fb4023860481ff))) (q (q (w 0x15342a18f7314a6 0xd4c16b892112de 0x1932023c0410696 0x1d1c3f586050b16) (w 0xb5c4be80470502 0x25bc2a685430436 0x24dc01d81a31242 0x7c201dc00701fe)) (q (w 0x150401d85110b72 0xd4c1a587508077 0x287c1e583cd0a7e 0x2a1c41388250f02) (w 0x43421a40478afa 0xec4a340ff8b16 0x11c23680fe83e3 0x250c0da839d048e)))) (q (q (q (w 0x12941fe87971296 0x2c5c18b8f0704fe 0x574357854109ea 0xee00381f10076) (w 0x6bc3e680c10efd 0x30630f865a808f 0x3fe4428551128d 0x383442441f18076)) (q (w 0x168c2d442058aa2 0x1c34e89d1118a 0x8cc023894a8467 0x250c42d83551e5e) (w 0xcac252820510f6 0x1504288869308b2 0xee01d81f10d12 0x58a023c0ef12f5))) (q (q (w 0xcd40234163821a 0xec4bd854f0aae 0x7c61ab83f0808f 0x11c27a83351e0d) (w 0x145443442058a9e 0x1c8c103428195a6 0xd2c1238d5114a6 0x150c02083a306a6)) (q (w 0x81414042078a9a 0x29ea01dc03b008e 0xcd407740478432 0x10e2077c54f0aae) (w 0x29a450a85cf0c3e 0x38c0da88390e2e 0x86e003821a840b 0x81410d8b7512f9)))))))) (q (q (q (q (q (q (w 0x251c2a8888512d2 0x81601d80ef12f6 0x25f459985af1151 0x37bc30f87711fca) (w 0x1c7453489d50efe 0x150441c87170e2a 0x150c0da892112de 0x154444280e30a9a)) (q (w 0x209c37c87488503 0x2ccc4598aef054e 0x6d402083530696 0xec140821b12fa) (w 0x3bc4bd892112de 0x1544442854d0a86 0x22ca102c205128e 0x3c2442186330566))) (q (q (w 0x7e41a483f51552 0x25f40198041080e 0x3aac6f7861f1b42 0x144c065897b0b9e) (w 0x219c077803b0a82 0x251c2a88885040a 0x2de42d78a38840b 0x7e43bc8821070e)) (q (w 0x25f41fb80330eb6 0x37bc30f8da103be 0x25bc01d85411d56 0x2214077897b1242) (w 0x25a410289470aa2 0x68c10380aa8067 0x25ec490896f0a82 0xcc4a3855101de)))) (q (q (q (w 0x2bbc7a688268157 0xe8c1a9834b1666 0x86c4be89210082 0x25ec01d80ab126e) (w 0x22142a6854301de 0xce01989470aa2 0x19dc5b484ff0ba1 0x93c055c61f1382)) (q (w 0x154444081f9962e 0xec2a0896b0f2e 0x1c019800501de 0x1dfc15e8566840b) (w 0x81e0da871d0e3e 0xa064a482331295 0xa044a485110b71 0xa062a080ef0066))) (q (q (w 0x7e6003854103f1 0x180403582070275 0xe540ed4207836a 0x1c743bf81b5025a) (w 0x29a43b8871f0fa2 0xd0c035813b0e2e 0x25cc3a58869036a 0x7e628a81f9124a)) (q (w 0x21dc36882071091 0x116428a85511106 0x3b4119851102aa 0xcc102828103f2) (w 0xce2a0803b01de 0x145442f403b8896 0x1f0a076c50d1c1a 0x3b401d40ef8af2))))) (q (q (q (q (w 0x2ea477c403b8066 0x19dc5c040ed83aa 0x55605586270d7e 0x3e2a0fcc03b128d) (w 0x21b438b81df18ba 0x187c1a484bb0276 0x142c49b806b149a 0x4a102c86701c6)) (q (w 0x2dba102c2050a16 0xec43381f90976 0x1a3427a8598840f 0x7c60f8897a8503) (w 0x2584103828112f9 0x7c4003803b0066 0x219c0fc80e30976 0xcc4b0850f0076))) (q (q (w 0x9c443341f18076 0x7c601d81f1110a 0x7c20fcc2a50ffd 0xcc01d89610a1e) (w 0x23ec2a789048067 0x23dc5ba88528077 0x3acc05541f191f6 0x7c40aa82c68157)) (q (w 0x55634480330a82 0x25220f8c03b11ed 0x81e27a8f0706da 0x81c2a78b7510d1) (w 0x217c23b893e840f 0x5540f880a7040e 0x5540f882c70066 0x25020aac6890066)))) (q (q (q (w 0x216a103c96b0a9e 0xd8407c427194fa 0x8cc055890681f3 0x241a055c0330a82) (w 0x2ac3448233058e 0x108a055c0330a82 0xb5c10188650a9e 0x1410380a70856)) (q (w 0xa06086828c840f 0x81c16342bd80d6 0x2ac138868903e2 0x24c2055c1550066) (w 0xb5c1018511057a 0x217c071800512b6 0x23ec49f82c702ab 0x2ae01986890156))) (q (q (w 0xcc2a08dfb1205 0x36c2438960840f 0x2ac4338207110a 0x222c4708b02840f) (w 0x25f215ec0071d66 0x154444282071c02 0x240c4b08541128e 0x3e6a103c0ab0066)) (q (w 0x251a175c4ab1412 0x81c4bd82ed8a9e 0x124a055c0ab12c2 0x15744a3420787f6) (w 0x2ac0de897b110a 0x2dba17ac0331206 0x296442189470336 0x2ac433854105ea)))))) (q (q (q (q (q (w 0xfbc1f3433592fa 0x2ac0198903066a 0x66c08689b0866b 0x296429b88430722) (w 0x2c0c17a824f128e 0x219c2a083350b3e 0xcc48182cf0156 0x298c3d5424f800e)) (q (w 0x1c3c52981ff0552 0x3641038445081a 0x1c6c534879501f2 0x210c0cd88390e2e) (w 0x15047168a590952 0x38c035892112de 0x251c2ac854910ce 0x18040de897b05ea))) (q (q (w 0x240c2858937049e 0x350a0ffc0ab0066 0x275407c80d91666 0x20e438b871514d2) (w 0x15642a480e31242 0x254058865281b3 0x66c4218c1505a6 0x25f4263862101b2)) (q (w 0x15e42ce859f07ce 0x6f44bd896903fe 0x93c17a81c3128e 0xcc481850b10ce) (w 0x11dc4be40958156 0x219c4a389e70cc6 0x142c1278095126e 0x256055850d0156)))) (q (q (q (w 0x1504526837f01fd 0x2584019897b1206 0x252019c96105da 0x25428a80330a1e) (w 0x6a46e487d08067 0x13645f8409581b6 0x12a479440ab89b6 0xcc04a81a90b7a)) (q (w 0xfec0308926812b 0x221416780948163 0x254062897a812b 0xb5c44280db0352) (w 0x31ca04ac86712c2 0x121c4d7897d0722 0x251a062c10d033e 0x222c06240d981c6))) (q (q (w 0x219c4b0809501b2 0x311425a8b7e812b 0x1d22062c9371086 0x349207cc35106c2) (w 0x3e45738ae90962 0xb5c64d8cfd0dd2 0x8c13b40ff8d2e 0x12c02a8947123e)) (q (w 0x2e8c0ef81fb0416 0x28544d4874d05e2 0x1c5c38a83ab14d2 0x4d44d7835106c2) (w 0x24844b7803315d6 0x4340cf82d7059e 0xdb44be82e512d2 0x25ec4b0886701b2))))) (q (q (q (w 0xe8c1a0404b812a 0x25f42bc884a812b 0xcc77085b7031a 0x25ec1aa8ab9036a) (w 0x22140c6c9471eee 0x2584433804b1206 0x287c25885bc83ff 0x2bdc531877f1a4a)) (q (w 0xe740da8d3b0796 0x29ac264809a849f 0x1a8424a88010c4a 0x2dd44be868d0d3a) (w 0x38c7bb80c512f6 0x240c0da8033128e 0x37ba04dc00712c2 0x3164bd869d19e6))) (q (q (w 0x219c025809b03fd 0x124453c801a8137 0x16dc2de87610e2e 0x251c55c8bfd04a2) (w 0xd540da896f0066 0x25f200dc0db1206 0x25ec04ac21b012a 0xcc4a380e31eee)) (q (w 0x6c4428903036a 0x12c4b088670136 0x12ac111897c8037 0x11cc649822e8097) (w 0x1d9c3b589b50e7e 0x80c5da8c9b0c02 0x26e34b82d70262 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,2040039),(3,163),(4,14631420108),(6,5172623582533008652813464696520744),(7,139103322218702),(8,4021854120615635943463),(9,1139534415548448808),(10,16979255381),(12,631424380373024951038085087284),(13,9150593985084169560104),(15,25388807397082652425232390),(16,15385147560759206051845),(18,14362550358),(19,846777894210412596),(20,136904297840712),(22,13423386765),(25,14429167669),(26,7231862353554964619397),(28,3394583751267159580692),(29,9298167925025503092800),(30,136901613223976),(31,6003850754158260474279089695547413),(32,572010483352567861),(34,29319587432472646057697300),(35,9408960979462403825705),(36,10367633169960086642720),(37,3568464999857909421064055447588805570107711529),(39,1531277205459083332),(40,9408979024653011574988),(41,8486398591398317195304),(43,11364203208502535430164),(44,139104932773974),(45,123622995615123215392964633),(46,89464348038160787060326407),(56,9798992004),(57,64986551926765506207555719),(58,1071986469190164532),(59,84121834545192),(60,110510113611816),(61,1148524020469530799),(62,84121834528808),(63,905324691983474728),(64,84122371432488),(65,110510650499112),(66,1148557006690598964),(67,7379382251952721133609),(68,12953264180),(71,309517049491840147988773412893),(74,344406965753074821551814487361380679942164),(75,32039744336102603455168565),(76,477902587829124472164515381380),(77,1416267478904515298861593721785889275747893256),(78,82209870648138796114214920),(79,136902620020800),(81,572025878663045185),(83,16711688264),(84,139103321989173),(85,32040334631918460255920197),(86,7047444454062500708488),(87,123151678365780),(88,3579051196402100281349),(91,85772107948053),(92,123155503390753),(93,423374100778622995),(94,17047683286),(95,1728750012462785400515650242660890895220494952491670306844),(96,139104194527408),(97,9408979025199747293346),(98,1148554258851012732),(99,46525130010744942251767835077227315225),(100,7748474770410060284051),(102,12986944728737727979552),(105,71947041447395284874866505534908137497),(106,16711688345),(108,136342998818837),(114,17614096561584327188257083269163991089),(115,56993226487386434706739652300976332839),(118,210471871973069588414983249937),(119,67402300209277263400869908),(120,108210298305266003730644999),(121,1116979029519540358),(122,84122639949876),(123,8322211925),(124,14610384314609596538926),(125,86321931657268),(126,1148540514956067020),(127,11602063187185789429733268229183965044634946781188),(128,572025878461456409),(129,7748194942241065057763209997778960),(130,11073388584),(132,1062190941012775680964485652501),(133,846777895284269108),(137,871594416375427377095636434969),(140,14648255077280830267396),(141,123155570753623),(143,3468379737510031597588),(145,1396172514904227881),(146,1117010915356762244),(150,1002837821204430749560088313888),(151,1117016417478754461),(153,490931946432856068),(160,139653412601943),(166,136896379011144),(170,616561847342802347754277740585),(171,828752501322260532),(173,58337054090517623159799948),(175,15385724014912761929753),(176,1139540462862303396),(177,292766964483620889),(180,170427859386395),(182,9408879926766961434786),(183,1540284404982276118),(184,102266460979345),(185,9335047911177783246888),(186,309517049491786097645614063637),(187,8154023877266649817113),(188,69291121002166451255626699639974797397),(189,170427658018843),(190,170427658084359),(192,2576128492271751832375075084115988),(193,93394131737687874129592340),(195,1148557007630123060),(196,9408879919617584562216),(197,210015244607553),(198,74961333352943605478826009),(199,47525620721578902731620965680362438670),(202,140203236450480),(203,139104932667416),(210,16912449560),(211,1116978479695929377),(213,9335115465171255394466),(214,37782916796570230849773585),(219,1008889889078911009),(222,16980385985),(224,8301741978034784763944),(227,8301904131263286157352),(228,631410175679274069262924529716),(229,126455515504777),(230,15089819494550180372486),(231,562997786539630624),(232,4612122914324513988633),(233,31132533264378840922398740),(234,84627943648315083336130577),(235,4686035995257544810528),(236,9334921797191997907104),(237,8194885793540530675556662273974297),(238,1148557007630377122),(242,262474421489161483201370275844),(243,1315079681783144452),(244,460569311695856328558663598120),(245,11611185192),(246,562979092425809942),(247,123160135065756),(248,1135030264285339712),(249,11611185204),(251,11074052148),(252,53498103757207935801098269),(258,5132063715993553054947816294064181),(259,99135754514016877603397637),(262,16980295766),(263,227055661408294),(264,1040432680737505320),(265,127004801294376),(266,40878264097695866566059366890449608712),(267,126455515504774),(268,864792843481686057),(271,69824827531317),(272,1116994422614433833),(274,3579060197555651739662),(276,8707732500884695056524),(280,31434469571377318393446417),(281,1148557009912299735),(282,1148544913672405032),(283,85770296369245),(284,101716705189928),(285,6789194543930004275240),(286,828759099600830504),(287,1116998273120534569),(288,77076142290418560287391904),(289,828759099600601128),(290,828759099466383400),(291,38387195238936259928244256),(293,123159731970144),(294,99135754568056224505733137),(295,172881056634402424161482288064028362350596),(296,15384998935372755279892),(297,4686036000755102949417),(298,28412966809682178847457300),(299,2150190459327278751536607739977749),(300,102266259734690),(303,139101711376572),(306,58336316171198584658337877),(307,15385147558008279416877),(310,76774168810668620150808601),(311,105016045478050),(312,1134990675491397656),(314,58492928527077281821234017083974688788),(316,1008892088639037473),(317,71636972226331059244212378),(318,876646),(320,225200873767337992),(321,102767402377213166832230452),(323,1648378493358686257),(324,32039744336102602649706521),(325,1121532111935307928),(326,1844845557902167146504),(328,1148555909192614050),(329,6247192627680624563893411040509956),(331,140203236253737),(332,4611978786491584528416),(334,3210116292387920879638),(336,462804790350056340991316879557594626301958),(337,1139540462862303411),(341,3800421132487279058966),(343,139104194666697),(344,841831266642862133021270769670),(347,11216408561937858002960),(348,68009198652320438107217960),(349,11879702568),(350,77078356169947575217561757),(351,136894969610304),(353,106114751766568),(354,13960060968),(355,136905708019752),(357,15385147560759206051860),(358,1148541615004549206),(359,12953460776),(360,11879456808),(364,97020208170713515693719577),(365,572010485164548121),(368,12550823988),(369,12013690932),(370,1148544913002471464),(371,2535563673064374704550885743337476),(372,140202094542912),(373,314473646016451016044577366048),(379,1139547608345518132),(380,103916265316404),(381,101715899752500),(382,9334881253798960111668),(383,846777896962129972),(384,1878068120661958733),(385,828760198978109492),(386,846774597487591476),(387,846777896022474804),(388,38388006841624610166013981),(389,15237560097920201842711),(390,562985691106246681),(395,136894969708616),(396,106115287646248),(397,940872213290171893021227204652),(398,519972560624336073418192845337930704044076),(399,175926222913561),(400,106115556941876),(401,136901614051380),(402,8301904132362797785128),(403,136902151184424),(404,4021795574921199894572),(405,136901614051368),(406,6287809440370020653111814417072132),(407,10330505479785952755729),(408,136896043286552),(409,32945590051500394952376348),(413,14429659232),(414,139103321096256),(418,38387896201692564689485856),(419,1108009767241474203),(428,11806208965891655467037),(434,38387305766268417840873500),(435,136902151184436),(436,3210116314928714588185),(437,3210003713942310035476),(439,103916399468596),(440,139100906020916),(441,76472712488368409553420340),(442,106115557072948),(443,391859901187727385),(444,9408906952763778801826),(446,3791270979592596917580692225043878778885283846),(448,801735851965055028),(449,136353803935839),(450,139100905775156),(452,7084410015748688412725),(453,11806353092076122742801),(454,140204375875623),(455,9298010295745312423989),(459,3910993494593413103620),(464,14093884498193162969135),(466,119695093600579740726640644),(467,51513832133292224438463236082606850073),(473,64682217385380668445827097),(475,12886466733),(476,102266460979240),(477,7084121734787753222169),(480,562985691508899862),(481,77076142236367667170844712),(484,114859759342613973703311405),(487,1032479775274921298433243725868),(489,4686035998007800348697),(491,139103657705574),(492,309514329408655926586499080214),(496,1261061227682373657),(498,12581242458804897357860),(500,3468379719917845553172),(501,15385147560759206092853),(502,136904297840664),(505,765084727047614655724807225385),(506,66498484090637877402304657),(511,487786762452263784792686043161),(512,1116978478018699361),(513,7379544407379843129396),(514,38387453493361539474243616),(515,112163609419908),(520,139103255052384),(524,3468379745757778149401),(525,29319919505389520752607257),(526,140203236450505),(527,122112945239820544485171238),(528,572010484359241776),(530,4686035991409253941277),(531,77078356160950272976724130),(532,1035941177416278150),(536,255041944922882352690147565590),(541,138555177050236),(542,240188780772654411993527296020),(543,139654957023358),(547,15385147566806989971524),(548,29319845686869884097708052),(551,4612235510912603635741),(552,828752501658509364),(553,93700237387182361523978262),(554,936859236699774985),(555,15053020595190753755202),(557,792724803009445925),(558,153935990169608),(559,9408979006508049604770),(560,8486331026406911295528),(561,129756265242800),(562,314468809722822692427899871285),(563,609137833884810180351634047126),(568,314474552821478172111464210457),(571,4685855840826284122137),(572,126034501605920164077404172),(573,13758759076),(575,15973589168),(576,1121501866774675520),(578,16710942804),(580,139101174374562),(581,106390084249001693230407705),(582,7563957790077264994440),(583,1139516819134160936),(588,140202431144111),(589,869298092712796223),(590,74356870952122223957688470),(591,10330505473188882989061),(592,74958714050426115845750857),(593,77078319028741654399123509),(594,67),(595,139103724642466),(598,9076816018191838306356),(603,262470492148165809933201719312),(605,136349642924065),(606,113812943798447),(608,119860593524838),(610,58488567378209362339718681320772436000),(614,18135842833758628912242693),(617,16980598948),(618,2398355973651537510408),(622,1261048029516038151),(623,1540282755445891091),(626,64682143472297535452127257),(627,1108012517094187048),(630,6896281739663130883595462037004308),(636,8376949633909195151592244694401028),(637,9334921800491069620384),(638,1148544913673674942),(641,123709487775768),(642,15385021453372368724041),(643,15938549880221713530900),(655,1139541563112349748),(657,129755525840936),(660,76170812696489731849265177),(661,75263528346716224453156889),(662,1531276106215890964),(663,1013431975707943069),(664,8052371654595078839085860039049237),(665,4612100396326712680468),(666,869299194304897169),(667,68009198652316040866054301),(668,37782068079683264107937804),(670,3210102804130436554759),(675,12987079838376621506589),(682,12986944719391476154397),(687,154484739457046),(688,1148544913673560104),(689,123708548587693),(690,1148541614735728785),(692,123159664394264),(693,11363433067675876794373),(695,851275997957562420),(696,1139511872674177076),(697,729669461564882984),(698,27808430027330176501858324),(699,13758963888),(703,4650222623862509807152185874222300039483899908),(710,572024229395660865),(717,4612122919273859915805),(723,1139514621251829812),(732,9334953291048005673013),(735,9408852907366608699432),(736,9334881261495541506100),(737,1022420481855488052),(738,140204712976584),(742,38387896273771601955659817),(750,1148548761293275340),(751,1387177410411536413),(753,1022418281489924148),(756,4685887372619134738452),(759,13208364209916567142441),(760,1135011021691519029),(761,11806479192864883712025),(762,1135043456008626226),(763,9076838525742533214248),(765,846779546632224820),(766,1139542110049198132),(767,15385652018895737552981),(771,126043946487514037456699436),(773,126035128817739416782471212),(775,1261030437330010129),(776,84627943648308485461057558),(777,28412966877232324765974536),(778,1121514514916573208),(781,558506281070346284),(782,2535563673064374704558034179661849),(788,1481734860644581396),(789,9187347846801478811700),(790,7121289984300595519633),(791,1387177408263987241),(792,1860034479557951510),(797,1648378493358686254),(798,1648386740299874350),(800,1002816060207582238714305232900),(804,1148544913001316393),(805,7748326147773932134452),(807,139103321694260),(808,163285999861785),(809,1144045712428351662),(810,2576140869556192473976843096408108),(811,5111632738774111606973518562074760),(817,140203236532430),(823,1480779323962796200058800211902473),(832,792724803009544232),(833,1261048030589878297),(835,140204444229684),(840,7563957791726800871560),(846,140204712845519),(847,1139547607807819828),(853,864776898751397949),(857,3210116313280856506393),(861,1139534415615606868),(869,25692699261630871540932613),(871,8264825944947502260245),(877,5608481308422950846488),(879,140203706269886),(880,126456656355462),(881,4686022485558174384160),(883,1769950938648330244),(884,1787965337157812228),(885,869298093920936096),(886,126033542186047456325828627),(887,1823994134176776196),(888,1842008532686258180),(891,1112499071472664628),(893,7895931612912454901785),(894,3547445),(896,846777895552704564),(899,1121513967912951894),(901,3481873),(902,1769972931565568044),(903,119688268305299409180672066),(908,3449113),(910,3514649),(911,3547417),(913,3350811),(914,3514653),(915,3547421),(916,139103321653272),(917,3514655),(918,3547423),(920,3252517),(921,1139511871331786804),(926,13023869716791220813832),(927,3481897),(928,572025878663102529),(929,3547433),(930,13758963876),(931,14942340130748496445506),(932,1783483730447679532),(934,1819512527466643500),(939,139103322054832),(945,421967749342159461738097653846165642330116),(946,67402226679026490905428000),(948,69952773394358380187920401386791182358),(951,3547447),(953,262470492369558262365773406226),(954,27381252195),(960,3547457),(961,136905708019764),(962,31435871731112847163596822),(965,15168020532),(966,15503564852),(969,3449161),(970,3481929),(971,835668),(973,14610298737421724516418),(978,1261030437329993735),(981,257506036793998641153001570312),(982,4612100396326377136148),(986,3210012724991264759828),(990,9408879932814342496418),(992,12544222866021097775177),(998,11806488217657465602077),(1005,3383655),(1007,4685765755087962161160),(1011,7261944470583309496451026114625556),(1024,136354073264332),(1025,1860053722890649650),(1026,423386198426787893),(1027,4685909891720541642777),(1028,1040471),(1029,1139516821281816738),(1033,15385147558010427047996),(1038,170432825442329),(1039,38386973855493776128262164),(1045,702640713217089569),(1047,842263300809064500),(1048,139101174472756),(1050,140201625723056),(1051,1139534415614607388),(1052,84633957858827069777190932),(1053,15089999660526313381934),(1062,1022632168038130917407990292518),(1066,9335047910077265846336),(1067,12987079838376689000521),(1074,136903627645012),(1078,18135842811238431282331656),(1079,138555176222816),(1080,7379161548079833096217),(1081,1139516819603996724),(1095,1585336894333091869),(1099,1176501089039917271056484411686916),(1100,765073241551257452059516149780),(1101,1148555360644874430),(1107,1148544912331382946),(1111,14021056788617746849869),(1115,139104932659384),(1116,37782510914157413711192081),(1119,1387141674136117293),(1128,99135754568062822179741766),(1136,1148554259388358860),(1139,12544348973407935283220),(1143,16913186940),(1145,122113314174702018139258909),(1152,139103724871880),(1157,77076142272404161106780313),(1159,11843278096073809510436),(1161,11806353092076257116189),(1163,32039670540121858879045636),(1165,27808430103891370167156756),(1167,27808430103891370167140360),(1172,96725429056282854917668884),(1210,1544803399852851260),(1212,463918595274252313),(1216,175926223011869),(1217,12618036868861838114889),(1218,12618036870511105556559),(1219,123708548448429),(1221,2398355979149968146454),(1224,1540282755446382614),(1226,1148524020670759074),(1227,115465033918153988346748953),(1230,436896997308571656),(1231,1540284404713701401),(1233,1387155418501259289),(1235,3383639),(1236,3383607),(1237,2547993),(1238,154485544861718),(1239,2287634973514098982932),(1241,210015244755041),(1242,3416445),(1244,53332153114649),(1246,1148557009710989502),(1248,16980590812),(1250,1008928926910218396),(1251,1589840493758890006),(1252,53332488675393),(1258,3383679),(1261,702645111263600673),(1266,101715093749800),(1267,15503909071),(1269,15905816660),(1272,5637734424),(1274,58487999441028387955943174269621551108),(1275,10268442696),(1276,2398355975300804952081),(1277,6443040792),(1278,507587455961990950708201242668),(1280,37783433354935644885319712),(1285,31133049971391631775154196),(1286,130855843930257),(1289,572003885947199513),(1290,3416405),(1294,29319919527919614859722784),(1295,3514721),(1298,19647332235247982129479712),(1301,101709120864280),(1302,3449173),(1304,1927609368179343420),(1306,101715093651496),(1310,2629943),(1312,15503827140),(1315,227053312294950),(1318,16980345020),(1319,139104060145843),(1321,262470492037476332793191841836),(1323,1139540462795194525),(1324,1013431976714281105),(1326,9408979025201693458618),(1332,3416373),(1333,139101979771037),(1335,69824827506726),(1340,3514709),(1341,17114800312),(1344,13154754724),(1346,10330559509787341668357),(1347,1720444883154198590),(1349,89462466222551896017911816),(1350,19647332235247982129446932),(1351,1585320401255964704),(1353,11806488200064071442464),(1354,703187724824897537175839735820),(1360,14020097521897922011165),(1361,37782326446705681499455508),(1365,1121498017678393368),(1366,1396185707835703334),(1367,1855518784765788192),(1368,4685765761686709780512),(1370,257511175503540295367743766536),(1371,572013783364026409),(1372,13023838211936069525533),(1373,1585320401457348673),(1375,1724930340168548422),(1376,1441221704109391904),(1381,4685936918815998222361),(1385,1134975280180797465),(1388,95668719894569),(1390,3449129),(1392,1927609368179474524),(1393,1531274456545656883),(1397,2213847997219260776468),(1398,169328817643556),(1406,1139514621251829917),(1409,9408839394919600980130),(1414,175928370536496),(1415,572025878663102544),(1416,571992889354297352),(1417,314474552489432276285918773270),(1418,3514711),(1422,12544222866021097578525),(1426,572025878662758438),(1427,76167935017930528055935000),(1429,14647043593583743614985),(1430,292754868647698440),(1431,1148544912935469256),(1432,1540282755446382662),(1433,314470321470415540720478142508),(1438,3468379737511440990233),(1444,6973441285742551375964),(1445,4612068857384486019092),(1447,1711498158918287452),(1448,1531291499445788692),(1450,15385147558008749203492),(1451,89464347903039054343880729),(1453,4612100396326712680473),(1460,16980394148),(1462,11363577184513824161817),(1464,3210116313278843133972),(1465,1860056471401144342),(1467,1878051627853185044),(1469,28412966764657727915630612),(1471,29319845686869884097691656),(1474,1396172513494769689),(1476,864776896871931929),(1478,2287567419519688425480),(1479,1387155418501259293),(1485,19647332235236435579535368),(1486,27808430166941764950343700),(1487,227806659927586938473215590408),(1491,1261030437799796743),(1494,10921215611965601529864),(1498,1396172512890789910),(1499,869299194036617249),(1502,139652338819167),(1507,19647258394216945212899336),(1508,4686035995257544867872),(1512,1711436584052031539),(1513,170428664692761),(1517,8523538517),(1520,463918595878305799),(1523,26297162157932335048474646),(1529,2150190459932442673652468245798932),(1530,69824827408437),(1531,12544348966810663755796),(1533,12581147876616525348872),(1534,1387155418836803613),(1535,3468402264857574031380),(1536,900799093062967305),(1537,869298643609600157),(1538,68009198625294443101831325),(1539,38388006895683750760792096),(1542,31133234447846165530722324),(1545,139654620438613),(1548,869295894897680544),(1550,130856984846512),(1553,16980590780),(1554,126458199326803),(1556,9372062935482716618805),(1565,227055661408321),(1566,38387195238940657974779945),(1569,373821311207809031),(1570,1117002668414541833),(1576,1720444885033402430),(1577,391859901187923993),(1578,9408947485158747242658),(1579,11438129878859730870294),(1580,16980181180),(1581,138004548583588),(1583,4685909893919564873760),(1584,170428463259667),(1586,12987079838376621940768),(1587,1148557008100319422),(1589,139101375791268),(1591,314466089898014508338383159316),(1595,3394583749617892139028),(1596,1720545490481061935),(1599,10330505466592283009046),(1600,170432825565209),(1601,12987070831176964505632),(1603,208915598762076),(1611,17047216301),(1612,170427591024662),(1615,1711436584052072507),(1617,68725181423645),(1622,140203236393136),(1623,214020291254243630300654520572190951057104303491694596),(1626,905332389907144840),(1627,99135754491495030974652441),(1628,115465402853049207104331808),(1632,1441220604597854240),(1633,1585336894333091865),(1640,14093884496543492988990),(1643,210015244632123),(1646,1117003217700716560),(1647,10920936402532599889945),(1649,14905446628855839596585),(1650,1711471770773463132),(1652,108202698242201285109817351),(1654,19647332235236435579551764),(1656,1535794549719973938),(1657,1139547059999326365),(1658,1139540462862303419),(1660,9408947485158948569250),(1661,3468379739161513762841),(1662,3800358069446904061959),(1663,38386973864499874327928857),(1664,14942245541958624911366),(1665,62871780364736985262334088),(1666,571978045544669192),(1668,12987449133546267705376),(1674,16980082875),(1681,122408425186410819356295234),(1683,66796287786463161051414536),(1684,1121520015158870080),(1685,1261089810957910024),(1687,12987070831177568526368),(1688,12987070831176427241489),(1693,2398355985747843219478),(1694,614076292537053566372701347893),(1695,29319919527918515347783700),(1701,7564052382712339865754),(1704,123314344747336099095494722),(1706,170428664791065),(1710,1396172513696170031),(1712,421967749342159459622477478531062644752388),(1713,11806479192864682352657),(1718,4685864846377076596744),(1722,1148544911525945506),(1723,13960323248),(1729,3579082729299630096406),(1730,17114833084),(1731,11363757328498919055401),(1733,188025011888213),(1736,12986944727637813633041),(1737,1139547060267884750),(1740,28413151353713248545513494),(1741,15839584420),(1742,188022595969049),(1749,1540300897388216345),(1752,1148557009912316094),(1753,38386604889075008240263193),(1755,1540353673946374166),(1757,114859759342597481028755488),(1758,15717068780757343856017412),(1766,10330613566177009647636),(1772,12986944723789791436832),(1773,140202632265903),(1782,140204511650014),(1785,140202833731774),(1787,257519336601526065335468851208),(1793,1787976885251268612),(1798,46733606690841),(1803,262470492295739760873408970758),(1805,463918595274326057),(1807,4611978786491584479254),(1810,4612077878327770497053),(1812,16980574422),(1814,8302034753246813757597),(1816,11363757346092111798297),(1818,1010196854899879905402200621122),(1820,31133308234798268361678855),(1822,5111632738773631978111855227928712),(1828,841883854657747412419073966085),(1833,1950128462002274342),(1839,140202632405182),(1841,1441221704109490201),(1842,175926223011865),(1844,1819512527936544812),(1848,462804790350056340991316879557594156417028),(1853,76473265944715673285705885),(1855,11437553330685716373529),(1858,16980082852),(1859,1008928926910300366),(1861,1860038328989499417),(1869,563003285574426689),(1871,3800466176181677662233),(1873,1062184593451192374615928389652),(1876,140204712763580),(1877,16980435108),(1878,11474370266987869519910),(1880,3468379744108309430294),(1885,140204712976574),(1886,13023815693936053395461),(1887,124258237055125),(1889,15237506058024618049574),(1890,68310360011387797246804053),(1895,436896998315434009),(1902,74961702850860256047923352),(1903,31133234447846165530746900),(1905,12618036865013211799574),(1906,136901546721364),(1909,15385147574503101579341),(1920,1585320401457225760),(1929,6247145584145743035067464222392326),(1930,16980181053),(1931,136905774579814),(1936,9335047910074916995096),(1937,122113314174702019414401056),(1940,16980246704),(1941,9335115473968086614172),(1943,85765463941141),(1948,14647097636781151133702),(1949,119687567288493311217205314),(1950,170978420686877),(1954,3800443658184346378260),(1955,1108016365720846471),(1957,1396172513494868009),(1959,1261021640901402632),(1965,1860038328989302809),(1974,17047683159),(1975,436899747228983361),(1976,1261061224729354257),(1978,2150190453584401461496005454520324),(1979,4612122914324849532953),(1980,2576128492272046993798198600974340),(1981,2109610781212689651809977171755033),(1983,1711436585126027349),(1984,10330568534581466963993),(1989,15384967400829514850329),(1990,170436315299878),(2000,1000352269719158943043914375200),(2003,46525129998359798723265975957856714777),(2015,12987070831176427577376),(2025,1720444884832075841),(2027,732948758678933967724783665156),(2032,227056332455986),(2047,140204511649982),(2051,1148556451766411303),(2076,2150158272886700134584116373004294),(2077,2535563671855448907461402672087084),(2098,15089819494548301324294),(2109,1116978479696093205),(2110,9371648634557662142485),(2111,8264843990133075779605),(2116,29319845718424222372667412),(2126,436899747228958785),(2137,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2579618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e9a098ccc11f41 0xea41d8871f06be 0x223c67f87d11572 0x25f20ffc1a90b16) (w 0xcc48181ff03ba 0x328c4bd892112de 0x251c00d886712c2 0x219c4b0818d000e)) (q (w 0xca4358897a831b 0x2db40ef81e118d6 0x16f433686650956 0x1f44277852d0692) (w 0x29a450a89b504a2 0x1c5c38f83f707f2 0x248441c843d123e 0x77649b806b01c6))) (q (q (w 0x1ac426c83f90651 0x28544da84ef09e6 0xcc0cf81dc83ff 0x219c4a389610036) (w 0x19b42b5813283bb 0x26d427784f30d62 0x4ce0718a69142a 0x4ca10dc37f04bd)) (q (w 0x1c5c0718a1516a2 0x25ec0e8836107c2 0x240c0ee842b0436 0x251c4b0801b0066) (w 0x4ce0c6888510ce 0xd242de8d850095 0x1c7c128877f0fa2 0x20e421e87170e3a)))) (q (q (q (w 0x38c490896f126e 0x2547bb897b036a 0x4cc0da8f7712f6 0x251c071818d110a) (w 0x6c4b088670066 0x198447083788037 0x397a025c0070aee 0x18a410340958b4a)) (q (w 0x31147a7413387f6 0x4444d6418d9086 0xfec00682930722 0x13bc279834909b6) (w 0x1c5c5348a1504a2 0x3600380e305ae 0xf7430883911359 0x219c11082d7021a))) (q (q (w 0x7441a4825083a3 0x221430881c30e2e 0x24844b7808f021a 0x219c07181bd12f6) (w 0x7460038994811f 0x2bf20eec00704b1 0x1c2b74207800e 0x8860038c028437)) (q (w 0x169a111c0071015 0x1c62a4259800e 0xaa600388a684ef 0x35d2176c00719f1) (w 0x1c73d42f5800e 0xcfe0038c04866b 0x30a042c0070109 0x1c48540c3800e))))) (q (q (q (q (w 0xd0e0038b028683 0x9ba1a8c0070911 0x1c0b8426f800e 0xd7e00387bc82e3) (w 0x21ca1b6c00709f5 0x1c2134379800e 0xdce0038372870f 0x5b2120c0070481)) (q (w 0x1c0d5416d800e 0xe5600385728357 0x72215cc0070571 0x1c29b41c9800e) (w 0xea600383c2873f 0x7a21d5c0070771 0x1c14841e9800e 0xec6003845e8523))) (q (q (w 0x6221dcc007094d 0x1c0c34189800e 0x61e6518946800f 0x17d21e1cf75045d) (w 0xb5c00d8903037a 0x1d9c2cb81fe87bb 0x248434b8c810202 0x38c49b87ad06c2)) (q (w 0x1540e04101928e 0x6340868093026e 0x1a342cf8241001a 0x1eb41a4810112fa) (w 0xf740e1894701c6 0x6f44bd89210066 0x24dc48182cf0036 0x3600d850b10ce)))) (q (q (q (w 0x240c019808f128d 0x3649b800d0036 0x32047c2c90095 0x251a006c01b0a16) (w 0xb44421410196b6 0x1c5c25f81d50cc2 0x251c009815f1b26 0x219c006801b0c3e)) (q (w 0x4044bd4137926e 0x219c01981370203 0x4de006888506aa 0xcc080856d0025) (w 0x4dc433800d0036 0x20e41288716826f 0x69c06d8355128e 0x4dc0068033110a))) (q (q (w 0x8144a340db90ce 0x36c006801b0ada 0x219c00680330202 0xc3a006c01b0a16) (w 0x1d9c2558a7909da 0x2e3c12885b50ec2 0x6e07482d71572 0x11d404686650639)) (q (w 0x13cc58e815302a2 0x28544ea816702d6 0x1f443e487c70e4e 0x66407484b50b6a) (w 0xbc04c408d8b16 0xf8c0a5823b0446 0x71404081d906da 0x11f40d5402f859e)))))) (q (q (q (q (q (w 0xd2430f8a4d1e56 0xac05640999206 0xf8c092823b0446 0x20401781d906da) (w 0x232017c2cf038a 0xebc01788430132 0x221448189210066 0xbe00689e512c2)) (q (w 0x10dc04088b91085 0x82c20985ed048a 0x13cc58e82b10cd2 0x1f740ef8a2d10ae) (w 0xb2c55188170f92 0xbc4bd83631542 0x25bc01989e5059e 0x22140748903001a))) (q (q (w 0x103448b402f92c2 0xfe433480f10bda 0x29e42798b1d07f6 0x2e3c3b387dd0ec2) (w 0x23607482d704a2 0xa7c1ed814707bd 0x7bc23e865d0ca6 0xd4430f8a4d1e56)) (q (w 0x2641b1897a8133 0x80c300808d0692 0xcc3648947005e 0x24dc442800d12de) (w 0xbe4b489611206 0x5a204cc3b11b09 0x11d413581510022 0x29e454a816709e6)))) (q (q (q (w 0x1d840c187670e4a 0x66407485df04a2 0x1dc10b401186c6 0x35da056c23d048a) (w 0x15e44708a1f1a12 0x7ac17983430ec2 0x3401980ad03be 0x128c1b182cf05ae)) (q (w 0x27940cc809912f6 0x22140748903001a 0xd8c6c2897a8133 0x80c300808d0692) (w 0xbc4be89470132 0x22144b7803312d2 0x240a017c961126e 0x61c4bd40998772))) (q (q (w 0x143c442802f0132 0x15e400d402f801a 0x7ac1c48c670736 0x25bc6c2861f0bb2) (w 0x1f344be81af077e 0xfdc1aa82510ef2 0x2ff43b08a7909e6 0x251c0748033126e)) (q (w 0x17d200dc885005e 0x1804046409985ae 0x251c04c801b0406 0xd5449b896f0066) (w 0x258200dc02f110a 0x25a4006801b0a1e 0xe440fc847e8037 0x18fc75d894700a2))))) (q (q (q (q (w 0x6bc00d83551852 0x264017888512c2 0x6c287800c8037 0x1ba404582b48037) (w 0x98438687490ea6 0x5440a7820b078e 0x35741aa81690736 0xbe0b3816b05ae)) (q (w 0x6e00685130035 0x2d40a580910249 0x12a425a88430102 0xcc4a38265161e) (w 0x25ec16781bb126e 0x22e006801b091e 0xb3c04583a912f9 0x6c00681291456))) (q (q (w 0x1274233408b9206 0x4fc338867908c6 0x29341f18c2319e6 0x25ec1bf83510c3e) (w 0x25a410182d7164a 0x3400d89030376 0x33cc15e40918116 0xdec32b40998d3a)) (q (w 0xb4c24688e105da 0x51404c868d0376 0x10341be40b58292 0x11142da83f90826) (w 0x28543ca8a1f049a 0x18043b3876b0eda 0x36e0d084b500d2 0x8b431781e3072d)))) (q (q (q (w 0x16d43e887430dfa 0x2ed40be8185022e 0x12d40d080db1e96 0xb5c101860100d2) (w 0xb4c05a834081b7 0xcc4a380db1086 0x25ec006896f1242 0x2444be801b0132)) (q (w 0x24dc4b489030116 0x18dc2828a528117 0xd2c12386650f92 0x317c2db840506a6) (w 0x162c02083a30b1a 0xcc4a380918346 0x25f449b896f1242 0xf3a04cc08b12d2))) (q (q (w 0xa643bc820904ce 0x68c16b839b0796 0x31606280b586ae 0x3a65aa81e10c0d) (w 0x1fcc07487790261 0x251a078c3570346 0x25a400d8033018a 0x22e4b080990116)) (q (w 0x22a04cc64703b9 0x295a045c00d0a26 0x143c04540c58c3e 0x84c121408b801a) (w 0x1282079c14301e6 0x6ec019814b0102 0xb944be848f12f6 0x28ac48182cf01e6))))))) (q (q (q (q (q (q (w 0x3400d808b0252 0x12d471e88428103 0x91458782210056 0x204092813d0422) (w 0xb944bd897d01e6 0x28ac0dd82cf091e 0x6c09480331206 0x2c32015c08b001a)) (q (w 0x4743c0872d195e 0xd2c3e880eb01ae 0x16dc63789c706a6 0x25f42c5804118be) (w 0xe6c0d1896f1242 0x29ac137847e8103 0x14631f8ebb00a2 0x5740198081128d))) (q (q (w 0x3ce49b802b0036 0x387c08e83eb003d 0x2a341e58a250ef2 0x25ec1ab81a30736) (w 0x57409480f300a2 0x258401582d70036 0x7e045800d126e 0x1ad2015c3b90115)) (q (w 0x28544da82b102ea 0x1a5c10084ab1042 0xb5c5928b0f1366 0x25f417a819480a3) (w 0x22c4b7803300a2 0x240c4a3802b12f6 0xae49b8961003e 0x251c0ae86c90101)))) (q (q (q (w 0xfac3e4812c80a3 0x25f42e2897b01e2 0x24dc4b7892100a2 0x6c01989470346) (w 0xac00f89610116 0x34289800d0a1e 0x136c2098f78801b 0x1f442778cb70b6a)) (q (w 0x1c6c38f8a150f2a 0x247c09d83f90e2e 0x33a200dc13300d6 0x7e27782b10cd2) (w 0x1c542558a150fb6 0x4ec00d842d0e2e 0x6e0cf806b123e 0x32da015cbfb09e5))) (q (q (w 0x28543ca84ef0156 0x1ac01587170e36 0x1dbc10183a68057 0x136c14940518dfa) (w 0x43438b8b9d14d2 0x1a24163408187c2 0x2ae706893e8117 0x2361a4808d1091)) (q (w 0x1f9a078cb5b127d 0x14410187b30fca 0x6d41868ad281e7 0x1a2416383ba8203) (w 0x23ec34482c7120e 0x1a2428682c710a6 0x1416388fc822f 0x45e08b800c825b))))) (q (q (q (q (w 0xb5c67e80b10101 0x38c42a88751712 0x241447b869d0466 0x4b4163885311e2) (w 0x2c634484f5057e 0xf6448d80230101 0x38c0cf810d19fa 0x8f40e582448047)) (q (w 0x23d416b80228103 0x214c47e88f711e2 0x8e00280b10116 0x45c011808b0901) (w 0x8e006803309ea 0x144b684771281 0x1ecc158408b814e 0x3cc02886350163))) (q (q (w 0xa340888601094a 0x14610182d700d6 0x29c03582d70501 0x3162079c08b0406) (w 0x4ac04d411786fe 0x45c4a480ff0366 0x3cbc06789431296 0x22c07980e301be)) (q (w 0x22e25280a700d6 0x29c62c81170119 0x216c002886110c6 0x21ac3008203164e) (w 0x29c002808b10c2 0x34011803305ae 0x24fc36780508117 0x14344ad896512ba)))) (q (q (q (w 0x22c30a80a7000a 0x146011800d0066 0xcc47b80e30035 0x180442988ff11e2) (w 0x23f448388f50046 0x6e006800500a2 0x14400d850d11f5 0xec462c401b801a)) (q (w 0xb9c1fd891e80a3 0x2504071896b033e 0xa02045c06b12ce 0xb5c101886501c6) (w 0x14404580a700d6 0x3f2028c0a7000a 0xec4061889b1d52 0x902045c69d0d42))) (q (q (w 0xd240ef83f71502 0x285412882f109e6 0x5fc684408d94d2 0x14d411086470cbe) (w 0x3d2c5da8391030a 0x26e16987670f92 0x6fc169862d0481 0x25432385dc8187)) (q (w 0x11ec06183d10442 0x2c043409585a6 0x24c0fa815b1c7a 0x77c57683490482) (w 0x29a404680cb012a 0x20a416981bf0136 0xb5c00880db1092 0x218c25280a714f6)))))) (q (q (q (q (q (w 0x22c434800510c2 0x8c019805110b6 0x2192005c00d0036 0x34005850d02aa) (w 0x10b400f400b8046 0xac50a87db0956 0x247c09d87170e2a 0x120447b80e3033e)) (q (w 0x214c03588ff09ea 0x23d400288fd0c02 0x3401980230016 0x10478a896a8017) (w 0x46002896d03ae 0xe7412780611735 0x12940da89431296 0x1f2453c82748037))) (q (q (w 0x268c12887610e2e 0x6e16b81b50036 0x37c4a1824f1295 0x129416b801b01c6) (w 0x25fc4b980908037 0x31641ab84a51292 0x6d4008801b0692 0x3ddc2dc89388023)) (q (w 0x46008893b125a 0xac433286351fa5 0x1c7453c84dd09de 0x15c3ac876113aa) (w 0x14286895b12ba 0x2594498893f0d9e 0x216a008c50d0022 0x2164435885f0122)))) (q (q (q (w 0x44252886310c2 0x3401980050a1a 0xedc1c440118016 0x3ca411c85d88037) (w 0x319c4e2847d0906 0xe1c32382070036 0x1a241198c590c3e 0x6e53d85ab077e)) (q (w 0x6d44a4835702c5 0x6c080401f85ae 0x6c1df80468037 0x6e006800b0022) (w 0x2c00d850d0155 0x1c94017401b801a 0xbbc3bc87670ec2 0x2dc4ed884904a2))) (q (q (w 0x8cc62c8f210692 0x218443184a50d3a 0x8e16b885b000a 0x218401180b510d1) (w 0xefc023885b000a 0x2c008801b0c2a 0x34288800d0066 0x46129896a8017)) (q (w 0x2e00685150015 0x2c006c80912a9 0x2c1c1401b92fa 0x3b744d38db68047) (w 0x12f44d1812f0eb2 0x4541ef839f0692 0xb5c7128885059e 0x219c0058955128e))))) (q (q (q (q (w 0x251a015c1bd12f6 0x1614433819f0832 0x1492017c00b12aa 0xa3c0c740338016) (w 0x1c843fc863b0492 0x367426f86d50232 0x1cac58a8827093e 0x3a2c3b6876f0e2a)) (q (w 0x7b41d78c810816 0x165434b810f17ea 0x1b5c0978e2c80a3 0xb3c015865f106a) (w 0x258448181c30996 0x87c4be8bf3005e 0x7b4442894701c6 0x2554087896f1242))) (q (q (w 0x6f44bd88670016 0xcc481802f12c2 0x87c4a3402b92d2 0xcc015835f12fa) (w 0xbc4b0800b12aa 0x38a44bd402b9206 0x2552030c00b00af 0x15c1ab886706d6)) (q (w 0x219c071802b0016 0x5dc2e44087928e 0xac00580570322 0xbc4b089470996) (w 0x21c43380330af2 0x255425d8b7a805f 0xd5c01788670016 0x219c06c802b00c2)))) (q (q (q (w 0xbe16783a88057 0x251c2a789751321 0x25542c2897d0d2e 0x36644a340338016) (w 0xcc01788850aae 0xac00589550b0a 0x25f2019c0611206 0x25a202bc54f1626)) (q (w 0x255416b82ab02da 0x3db4043c9370016 0x251a045c00b12aa 0x1d9c534862f0c16) (w 0x25a4045842b176a 0x14ec13d8884811b 0x7441e883d51d0e 0x210c7ff8ded035a))) (q (q (w 0x12a426786170d4e 0x32b441a86591002 0x25f431f82f50552 0x2c4aa808d1012) (w 0x251a046c08b0b56 0x25541018eb109ae 0x210a048c2d70016 0x133c30b8885035a)) (q (w 0x32b432c83410952 0x24e015863f05ea 0x6c049809112d1 0xcc011808b011a) (w 0x2552011c90300c2 0x8e011800b0242 0x3ac2019cabf0d99 0x153c0908bff02ea)))))))) (q (q (q (q (q (q (q (w 0x161416b894709ae 0xd8c442801b005e 0x25bc481802300c2 0x8e015800b12aa) (w 0xbe25a82b30841 0x6bc2ab859b1439 0x38a40e7897a80c3 0x68c011800b12aa)) (q (w 0x15fc40940238046 0x14cc0758357136a 0x3a6c07b408b8a9e 0xb0c0e8408d928e) (w 0x24660983a90572 0xc9419c8c97071d 0xac16781c7037a 0x24e481802312c2))) (q (q (w 0x9cc04985610159 0x6f44f285f1071e 0xb3c0e383250672 0x240c01189610056) (w 0x24c04889468127 0x2c4aa890313ca 0x24601189610056 0x251c07b8357012d)) (q (w 0x2c4aa896f126e 0x258401585190122 0x48400d80870046 0x3dc69e800b12aa) (w 0x2c4aa896f128e 0x18cc628401b926e 0xac28c801a810f 0xcc200dc02312c2)))) (q (q (q (w 0x78c2664023822a 0x241c06a886a8057 0x216c06a88f68123 0x256012885c8127) (w 0x201202cc05912ad 0x103c6b6409b881e 0x216406a88f48157 0x2de16b8e1a815b)) (q (w 0x23e2061c3270571 0x35600d800b0a56 0x259206cc26d12d9 0x303206dc94b1d9e) (w 0x135c16b8e030a62 0x3f6272894c81e7 0x385c03684b10881 0x26146c8857b1e76))) (q (q (w 0x1e443db87c91306 0x1b6373870509ae 0x1fd403682670c0d 0xb5c5f081cd1e72) (w 0x35c7bb835709ae 0x1d9a036c53301d6 0x361c3b187f101d2 0x2f8410183f301e6)) (q (w 0x3ac1ab84d705ae 0x1bc54540f38a66 0x1c141c58763083e 0x1b9c3bc87670e76) (w 0x2f84101808b0dde 0x3ddc1ab84d705ae 0xcfa037c0eb01ae 0x22e0e883b50586))))) (q (q (q (q (w 0x30a075c0b70661 0xbaa045c3270116 0x2c49e40c38b0e 0xba4509895881ff) (w 0xf8a080c0ff0016 0x256408083490df6 0x23e4167870705d2 0x3fc706801b0016)) (q (w 0x296206ac0d50203 0x21f42a0883d01de 0x38c6518b5b01da 0x16406a80fd06ae) (w 0x6c07f800b0202 0x1cfc1e182ee81db 0x1c5c38d81e114d2 0xacc0ea82310056))) (q (q (w 0x1ac30080e30362 0x18841668a588057 0x15042ae85d910fa 0x77c7c5825107ee) (w 0x67409d886d0e2e 0x3b44ac802b107a 0x253c4a8891100d6 0xd5c08080e3000a)) (q (w 0x16407f80d501fa 0x24ba015c00b0036 0x35407e802b0a2e 0xae00d800b00b2) (w 0x26ba06ac40f17e9 0x10ac29040ed822a 0x3f6005812901df 0x3f407fc0a711ed)))) (q (q (q (w 0xcf421d40fd8036 0xaa07ec01b01fa 0xe445db410180a2 0x40208bc7b506d6) (w 0x6c07f802b01aa 0xc9c772410181fa 0x67c08f41198036 0xb4422d411f8b0a)) (q (w 0x1bf441980f915da 0x19c59581fb0412 0x267459e87bf00aa 0x47c0678585133e) (w 0x23ec47e88ff081e 0xac00284a50232 0x3fc08080fd0036 0x3544a040678036))) (q (q (w 0x6c053802b000a 0x21ec1b1811681f3 0x3e44a5808b1e5e 0x6c01582cf064e) (w 0x19e07e806711ee 0xf6c0c88391135d 0x38c08b834907c6 0x6c1678327021e)) (q (w 0x422447d408b8056 0x38c26b80150076 0xee033808b0056 0xfec0bd86ed0525) (w 0x2dc43db876d0ec2 0x103c7718ea31416 0xb5c5f0811501c6 0x23c40158d2909ae)))))) (q (q (q (q (q (w 0x23fc00d800511fa 0xee01d80670116 0x2c544138997127d 0xec73f876d0ede) (w 0xf5c4b540678056 0x22e00d80050016 0x25cc35389fd0011 0x36c436e864504b6)) (q (w 0x15ec2c086df04ee 0xe441c983990af2 0x12940da80ed04aa 0x3e601581150036) (w 0x294a07ec4d31381 0x5bc49485791e02 0x269c3bf87d1137a 0xe441c9839914d2))) (q (q (w 0x1c5438e871f082a 0x373407c80ed0e2e 0x6d40158115094a 0x4e2076c01b0d0a) (w 0x10c1428897014a 0x1c541a9834b100a 0x30ec0b182250836 0x37c06780af0736)) (q (w 0x24fc4a581b501da 0xec04589491286 0xac033811505ae 0x18c43ac8f128087) (w 0x33f420781151cd2 0x7c49f406785ae 0x7e01d80430d5e 0xf5c0098431106d)))) (q (q (q (w 0xec00d80050016 0x4e215802b022a 0x1ddc3ac88bf078d 0x1bbc033839b0c62) (w 0x33f457580df019e 0x250c1ab811505ae 0x21bc4a0819d081e 0x14252803b0026)) (q (w 0xac00f85ab0036 0x7c014801a8027 0xd5c6d940138026 0x2264718401f81ee) (w 0x3dc07184d705ae 0xec62980128087 0x13e438a40138056 0x8c0c08c7f01be))) (q (q (w 0x4c00d800512ce 0x3a7c0158583094a 0x8e0cf802b0026 0x8c0538ecf11ed) (w 0x23f2011c02b0036 0x6c002895b0152 0xee009802b12f2 0x8c01d80510a51)) (q (w 0x4c00d80050056 0xee015801312f2 0x29c47a851711f5 0x8e00d80230076) (w 0xefc10c88b70021 0x4c011842b0252 0x1ac055801b000a 0xee00980230056))))) (q (q (q (q (w 0x1400583d70021 0x2b2c01540118036 0x4600980230022 0x3dc43780290821) (w 0x24fc23880f080a3 0x7c496406792ba 0x4402880670a2e 0x6c00580230076)) (q (w 0xa244a040118056 0x6c002802b12ce 0x4c01589790026 0x4453d8906803f) (w 0x6c00f80a70432 0x36a011c1290026 0x864008802b14f6 0x4c00d801f014e))) (q (q (w 0x10c49640118252 0x7c01180110a2e 0x46015801b094a 0x4e00a833d0821) (w 0x164431a84150065 0xcc406a8090803f 0x6c0058011012a 0x26c00281408047)) (q (w 0x2540118bbd0036 0x6a011c00b0022 0x30f44a0402b81d6 0xcac53d4033800a) (w 0x6c008802310b6 0xee242801a8047 0x10e1df80470035 0x25401180b70075)))) (q (q (q (w 0x444f8800b0022 0x8c1f685688047 0x8e00580110036 0xee00585ab01dd) (w 0x25b44bb840f00d9 0x129400d80050122 0x2545ed80f70a9e 0x29ec011800b0022)) (q (w 0xee01d801b0656 0x25dc207860101e5 0x6c002809112da 0x2f6c07b854f094a) (w 0x11e0058011012a 0x2c04a802b0075 0x8741f2402b8022 0x1dcc3e08df70626))) (q (q (w 0x15ec79d85b109ee 0x1de479187671e72 0x14cc06b86ef06ae 0x14f425286cb0a9e) (w 0xac26b82d70076 0x4404a802301ee 0x1a6467840518016 0x12c4216879b009e)) (q (w 0x3ce420580510b66 0xac07b854f0a66 0xb5c01d853d094a 0x4404a802309ae) (w 0x3cea028c7c90016 0x3ce40288b3111a2 0xac07b854f0a66 0xb5c01d853d094a))))))) (q (q (q (q (q (q (w 0x4404a802309ae 0x1463db87910016 0x13dc3d48c571005 0x10bc2d9804f0af2) (w 0x3dc2a784d70866 0x110411383e480cf 0x3cec2d88e170f82 0x19c598857b0b02)) (q (w 0x1edc3e48f2300a2 0x1dd43bc87670f22 0xd5c023868501d2 0x1b2c06b86ef039a) (w 0x153c2998f390fe2 0x14f4252802b01ee 0x8c26b82d70076 0x259c0058011012a))) (q (q (w 0x17ba023c01b000a 0x18046ae89850c7a 0x1d9c3db87dd081e 0x1fc43fc80e9008e) (w 0xac1ab85331e72 0xb5c5ed803b0a7a 0x3dc2a784d7094a 0x8c0058011012a)) (q (w 0x362c0738be68057 0x48416b8595075e 0x3dc53d80910d2e 0x2184207802309ae) (w 0x146c5158095000a 0x6c005802b0ad2 0x218c04b403b8022 0x6c01585690a36)))) (q (q (q (w 0x8c07b803b06ae 0xee0058011012a 0x2c01d80b70129 0x11e00d80110662) (w 0x218c021846510d5 0x2c0088095094a 0x8c01d80470a36 0x4401585690036)) (q (w 0x153c05a402b8016 0x25401180f713f6 0x214c00288610016 0x6c008802b014e) (w 0xac28e80ac8077 0x10e008803b0036 0xd5c01580411275 0x2c008809501ee))) (q (q (w 0xec00d851d0046 0xec00d832b14f6 0x1428e89328083 0x3f844088c86808f) (w 0x14cc02382d700de 0x129400d80430082 0x46c2a7802b09ae 0x4404a80f70076)) (q (w 0xec28d80230016 0x8344ab400b8036 0x6e17489588023 0x151c69180cd0e8d) (w 0x13f2011c1af0aaa 0x38d2015cb2f052e 0xb3c32f403b8aa6 0x16841488dec8083))))) (q (q (q (q (w 0x2c32021c663097e 0x2c2564047921e 0x19e0358b1080a3 0x1b6005810501f9) (w 0x1be00583711a29 0x22e005803d0d25 0x2132015c02b12d1 0x3cf45e940979352)) (q (w 0x311416886808137 0x2aba052c00b00aa 0x11bc19440a98c62 0x1ac1018b2c8157) (w 0x2d62c586e2815b 0xd3c39180bf1075 0x2d42a985450076 0x1a5c2c583a30b1a))) (q (q (w 0xdbc15d81e88077 0x1e1205ac00b0436 0x2de3008121081e 0x2fe0058a3510cd) (w 0x216c36d84a90089 0x1c42fe80f50182 0xc415d81e9047a 0xfdc12c83710196)) (q (w 0x2da429185c30bc6 0xc600581050c3e 0x3afc33e87650a11 0xb8417f83030692) (w 0x14c16883ab1056 0x8dc03b8127048a 0x144c08286f70bee 0x1160058697072a)))) (q (q (q (w 0x14e038807d08c1 0x17dc029804512f9 0x41422885130dee 0xc40d288670016) (w 0xb2a022c095017e 0x364418187c90196 0xb441d5884305c2 0x17dc0298077048a)) (q (w 0x2214289835d126e 0x219c2a7839508a2 0x694022868d128e 0x25408280bf0062) (w 0x28c4be40318016 0x23ca022c1a5128e 0xcb203ec1af0046 0x772031c22d00c6))) (q (q (w 0x190c17c80a399ea 0x240428f8eab0f1a 0xc1205fc00b0c3e 0x187c07d8385149e) (w 0x394c3e840c18016 0x163444780cd8cce 0x1f241fc8b76819f 0x1544479807d0e8e)) (q (w 0x3561ce81af18be 0x3044428551019d 0x2ca060c203128e 0xb0405084c30292) (w 0x6e41fa83350012 0x163406685b68143 0xbc42180a10a82 0x80c49b81a30b16)))))) (q (q (q (q (q (w 0x7cc30f80c512d2 0x25a406082f905f6 0xbe005897d017e 0x5941fc84b108f1) (w 0xd343a3861b0f92 0xd6403e8a9301aa 0x317c2a887cd11e6 0x107a03ec39d035e)) (q (w 0x2b7450f822b0046 0x1ddc3bd877f1352 0x22140d7824700fa 0x180406081df005e) (w 0x2fc49b89690406 0x25bc4be839d0a26 0x129402286af128e 0x1cf46c840238062))) (q (q (w 0xd2017c0690566 0xc3c038876702f2 0xc1400c82d505c6 0x6e407d89470b56) (w 0x2f4418740358016 0x1ddc3bc89a9136a 0xe6c01a83490796 0x1c4a3854f0346)) (q (w 0x199c52340358016 0xe6c4c0844f0eee 0x1a6442804586ba 0x130c681407d806a) (w 0x7740a486910012 0x3240dc815902e2 0x1a400584e30c96 0xbe4092801900e2)))) (q (q (q (w 0x1f40f981f705f6 0x24dc300802f1086 0x153c4b482030a26 0x1c4a381a50c92) (w 0x6600580310046 0x8e32182590145 0xe6c39f877d0795 0x1541a4822d0346)) (q (w 0x494038814b0216 0x6e40ef81f700e6 0x1d044be80fb006a 0x153c49b802f1086) (w 0x1804034800b128e 0x25f432489690406 0x24dc0d2854f0e82 0xc400c89470a26))) (q (q (w 0x6e403940358016 0x80c300802f1086 0x1c42a0890112d2 0x170439981f70546) (w 0x24dc07d82fd070a 0x33a017c00b0c3e 0x1544003897d0406 0x2c0178885128e)) (q (w 0x147c3c68022805f 0x187c01789691202 0xc400c8513006a 0x6643389550016) (w 0x240a011c83104bd 0x64017c8670112 0x19fc1c040198016 0x62018c00b0f16))))) (q (q (q (q (w 0x66005802f011a 0x335c1018cb9050d 0xf2c671841f066e 0x6d41ce818b1582) (w 0x15f4055402f8ffa 0xd665c85b70b7a 0xc84380802700e1 0x319406340278016)) (q (w 0x187c1c2816080d3 0x251c2a0854f12f6 0xa0a039c00b020a 0x2c50a89b5169e) (w 0x40c259865480fb 0x2b042458fd318f2 0x1de43b387c91042 0x301c62f858700fa))) (q (q (w 0xe741a4834f06b6 0x1a5c08281b51792 0x170c76240898016 0xc8418c808d860e) (w 0x251c34b80891206 0x2c039810512de 0x4194105898a8143 0xf0463b845701ca)) (q (w 0x1244086839b151e 0x28e0da85b70916 0x6d44a3896f1a62 0x24dc0c4896900e6) (w 0x2ae00580a112fa 0x11bc23584470ecd 0x1a040fd80a317a6 0x2ac4218cdd05a2)))) (q (q (q (w 0x25bc49b818912d2 0x122c050897d00e6 0x294a051c00b128e 0x12466089a91932) (w 0xb6454783cd0e2a 0x1244086839b0226 0x6d47df85b70916 0x1cc4b789470146)) (q (w 0x358406888e68093 0x1f433386651aba 0x182c0c4834912d2 0x2854082896f126e) (w 0x2c4a389b5193e 0x1f43338d548147 0x16c3fa86070692 0x1c7c4da8dbb0146))) (q (q (w 0x1f2475e87810ede 0x4140da80490fa2 0x2844be894700e6 0x1e475f40498016) (w 0xc1c2e18245004e 0x41419082cf0632 0xb6c4be40278016 0x25ec4aa8079800e)) (q (w 0x9c481804901ee 0x126005894700e6 0x25ec30f83850d8d 0x2c4a385410a9e) (w 0x209c01a86b080e7 0xd6c06987d11036 0xd60da86971792 0x2cb2046c00b0119))))))))) (q (q (q (q (q (q (q (q (w 0x6d44be838d00ca 0x26d445740a18032 0x2a3c3b384b7142a 0x28e24581b517a6) (w 0x122c2db84910142 0xd44be838d036a 0x1244a3896f00e6 0xd621584a50032)) (q (w 0x327c6dd8e6903b5 0x1c7c4da8ba70c82 0x1f443e48ebd0f02 0x187449b40a1836a) (w 0x25bc4a380a1006a 0x64252804900e6 0x1e60058078806b 0x26a44ea877f005d))) (q (q (w 0x1a469187150e3a 0x6d42db88571bb2 0x25ec03c8954805f 0x251c039803501ee) (w 0x29344bd40358032 0x1a64a385410a9e 0xeb4199810915c1 0x4541e98057103e)) (q (w 0x2c34b86c912de 0xc840348cc280af 0xd0a039c00b1206 0x16142548955011e) (w 0x251c2db8c830af2 0x210c0f9862c80f3 0x24dc4aa84b50686 0x320c03c85790b0a)))) (q (q (q (w 0x1cc4be819f0b6e 0x240c1908069128e 0x25a2039c00b12f6 0xca403a8eeb0246) (w 0x2a1c6288cd10c66 0x255430b826906ca 0x1a5c02b86b10d6a 0xc84034815d12de)) (q (w 0x1dbc4a3897b1206 0x27543e489b50fa2 0x12401a80730f8e 0x15e00584a50032) (w 0x3dc45c2849b1085 0x2c190841d12d2 0x45426b8d8280f3 0x24da047c19f12aa))) (q (q (w 0x67c04780790d06 0x1dbc38f805712fa 0x1244a380730fa2 0xc840348019094a) (w 0x12600580351206 0x2c190825f0a4d 0x1d1439f8bac80af 0x1947b888e10e36)) (q (w 0xb4c16488430686 0x122032c38d054a 0x16ac01a890300ae 0xb6a01ac0190252) (w 0x3582024c9470aa2 0xe4c1308107002e 0x4d409d89690732 0x1c5c20e89130be6))))) (q (q (q (q (w 0x2d2c4aa87790ece 0xd741bb82cb0a72 0x25bc4a3808512f6 0x255200bc00b0352) (w 0x251c07b897b000e 0x20e433740578016 0x4ec1cc8261020e 0x1c5c48985f3026a)) (q (w 0xd7416585390ef2 0x25f400b893700ae 0x5e0d489470092 0x25ea011c00b0045) (w 0x240c01180498802 0x41ec44284a5002e 0x251c00c8129006a 0x4140e989688047))) (q (q (w 0x2c1bc83b903be 0x6a401189370092 0x251c83d80171206 0x6401a88850252) (w 0x72403d4023894a 0x62416783190102 0x12a024c00b020a 0x43403284490952)) (q (w 0x255408a829c8097 0x6a42a880490096 0x4a483d80171206 0x129400c8035110a) (w 0x1264a3802312fa 0x3b7c6ed88e112a9 0x17dc4b480810dc2 0x91411e86f7009a)))) (q (q (q (w 0x414167831908f6 0x12e0058937128e 0x28545fb8c430561 0x10f45bf87170922) (w 0x24dc025883900d6 0x8c4be80570092 0x240c0d4855112de 0x4a44a3907b002e)) (q (w 0x129400c8035110a 0x4d42ba855e802f 0x17542ff85d28033 0xd60cb81a48047) (w 0x2c0d2803d116e 0x12e28e885a8093 0xd40d28aab116d 0x2854571404d8016))) (q (q (w 0x80c2a887791562 0x21243e689db07ee 0x1764430885310d6 0xbdc3c18349070a) (w 0x3164003861f0a2a 0x6940058689000a 0x3dc04a80350092 0x24201ac017009a)) (q (w 0x942a788091392 0x12c191851514f6 0x1260058017006a 0x214c2888f6f0129) (w 0x153c21580a70092 0x12601a80170096 0x160c1ca806110f5 0x24b44a58033081e)))))) (q (q (q (q (q (w 0x145401287970126 0xce005832314f6 0x29ec5ed909d0121 0x12401984d70a9e) (w 0xc8c28a8025006a 0x214a012c00b002e 0x25434487830e82 0x1abc138801717b6)) (q (w 0x2c01a802510b6 0xc143b38f8c8067 0x2c32011c00b0046 0x1e043b7874300c6) (w 0x13143e8874300ba 0x18041018047054e 0x8a023c35b069e 0x199403e40239d7e))) (q (q (w 0x12e55d8d3f0f92 0xac43198ec30f51 0x12c2bc85890db2 0xc1406586db006e) (w 0x8c33b867f0b96 0x218c1a4804703be 0x80c42d86af04e2 0xe6c0d188590c02)) (q (w 0x4746de40238016 0x26a401082cb08a6 0x8c1e587770ef2 0x216c43081a30736) (w 0x860ae800b10a6 0x80c01080451091 0x29ec343803d10a6 0x2184019886b0d0a)))) (q (q (q (w 0x5c00284a5004a 0x860058049006a 0x21402c8acb087d 0x1e5c47b89490a22) (w 0x8e005842b014e 0x8c07b851100b1 0x852011c021002e 0xc4a58429073a)) (q (w 0x271449e840714ba 0x19cc33e81ef0906 0x2e24101897900d6 0x2da407e85d911ee) (w 0xbdc4188385007a 0x252462c88b700de 0x16ac3cb89eb125a 0x17ea001c00b000a))) (q (q (w 0xc1a012c00b06de 0x1a2404540338806 0xd600180f700b2 0x176449d83ff10f1) (w 0xbdc0038349070a 0x16449c8c590c3e 0x107a01bc00b01ee 0x35443a3805b1356)) (q (w 0xfa022c1b50a9a 0xbc48f87d10e86 0x41c0888e17008a 0x18041238b8d1ef6) (w 0x1ac4b589730406 0x2c1ce81b518be 0x220c50f802e807f 0x2e6c1e580dd0efe))))) (q (q (q (q (w 0x3f41c283490a82 0xe7401f8c5905ee 0xdc03581b5000a 0xfdc48f402f8016) (w 0xe142ec854120fa 0x316430f82f701fa 0xfe005812912fe 0xfc00390071659)) (q (w 0x16401b806b005e 0xd40da800301ee 0x1a7c48240078016 0x1643448783000e) (w 0x8c005800301ee 0xe00b8021094a 0x29ec28883b31295 0x2003c00b007a))) (q (q (w 0x38e459680bb00be 0x2c10180af07d2 0x60da85ab02ba 0x443d86ab0135) (w 0x23dc0038203062e 0x222000c42b0f2e 0x1e2a7880712a2 0x1fc0f482e300e1)) (q (w 0x9406583ab0606 0xddc26b8889173a 0x14440038959022a 0x153c082803d14f6) (w 0x6d421580a70002 0x27e405140078016 0x122c248810d0736 0x6d42a780a11a5e)))) (q (q (q (w 0x5344a780238406 0x10ac0538001000a 0x44dc8511000e 0x28c2003c42b014e) (w 0x2345ff83490212 0x23e434b8583022a 0xf453d8511120e 0x2c47f854f020a)) (q (w 0x3444fa804e805f 0x38e43d487c701c2 0x67c2c2820f0032 0x80c28888f9022a) (w 0x153c00388fd005e 0x10ac05380050002 0x1e1a4808c8003 0x5c01084a50001))) (q (q (w 0x155c01d40018006 0x1a5c06187411286 0x6d401e8a7b1296 0x2b4005892d0f2e) (w 0xbe0da8797125a 0x153c49a80891275 0x1a5c0038bc8806b 0x39940658156800f)) (q (w 0x6d416c839b18ee 0xd400389770016 0x6d4082803d14f6 0xd6005802f0a9e) (w 0x1449a80231265 0x9f2011c02f006a 0x6d430e8b2d0406 0xbc01a802300d6))))))) (q (q (q (q (q (q (w 0x2c14587828047 0x1a5c5a4808c805f 0x41401e8a7b120e 0xbc47b86af03e2) (w 0x2c2d580170252 0x28b43d282b0806b 0x1ad428388170e3e 0x97439883a4806f)) (q (w 0x26a439f8cdf1fae 0x1eac38a871b01c2 0x1ac0868c7f0032 0x67c00586010406) (w 0x23fc47e81f1006a 0x1294011809f11ee 0xbc00186af000a 0x5c01081290002))) (q (q (w 0x2c01940018b56 0xe0058105007a 0x251a00bc0f700b1 0x86000893f07da) (w 0xd9a011c00b0605 0x2c1ba40338016 0xee00582e0806b 0x7da01fc00b03e5)) (q (w 0x2c1c240458016 0x126005821a808f 0x18aa025c00b0ae1 0x2c327404d8016) (w 0x16600581e6809f 0x1c0202dc00b0ded 0x2c03a405d8016 0x18e005878280c3)))) (q (q (q (w 0xc82032c00b0f19 0x2c41740698016 0x1d6005837280e7 0xf203cc00b05ed) (w 0x2c082403d8016 0x1fe0058a3480f7 0x1142042c00b0631 0x2c1ca40898016)) (q (w 0x23e00585be811b 0x5ca048c00b0a45 0x2c11a40938016 0x3dc19d80108017) (w 0x217a008c0010042 0x69400080110e52 0x26e12585688023 0x157428c8f45126d))) (q (q (w 0x146c2878095110a 0xec01180cb0136 0x14c03b82450756 0x403f808d0112) (w 0x16a011c07b0bb6 0x219c01e808b0a2e 0x403d802310be 0x26a008c0110042)) (q (w 0x2dc4fb40238002 0x1d9c4da8c9e8077 0x25a029c41f19c6 0x401d40778406) (w 0x44011850f012a 0x8c281885e8047 0x2dc4fd403b8002 0x44011803b10ba))))) (q (q (q (q (w 0x144b040118002 0x8e008800112b6 0x194030864303b9 0x25a40218c128077) (w 0x8428780950a36 0x2b62010c0230022 0x8e2fc8f470dd6 0x84430800510cd)) (q (w 0xfdc69340118022 0x176407e907f04f2 0x316403c806b008e 0x187c288808b1262) (w 0x18c47d893f0252 0x98c81d40218d12 0x280402a8bc70b2e 0x4341e083451792))) (q (q (w 0x12405c846104fe 0x257409484a5016a 0xe7403d8001127e 0xc22023c3490d2e) (w 0xd24023887f04f2 0x29ec28889650006 0x258c0028129007a 0x1a2403188fb0042)) (q (w 0x2e12001c001127e 0x20ec1ce8e63147a 0x152431b863508ae 0x77c03e40218ab2) (w 0x1cfc35a8cdf0692 0x11e3b3876b136a 0x3bac3be83c90635 0x12639d873f136a)))) (q (q (q (w 0x18609480b91659 0x80c288893100d6 0x1a2403188fb0006 0x2584002895b0022) (w 0x20c49840038002 0x2e3435981b7081e 0x91411e805503f6 0x944b283ab073a)) (q (w 0x4a403d803d14f6 0x454002895b127e 0xfdc65a883e804b 0x184275860f00aa) (w 0x3840688e710ab2 0x105420b8a150e3a 0x1d9c3b690b30812 0x24c41cd83150d66))) (q (q (w 0x21fc012820312f2 0x256c4ae84a506ee 0x24fc26b8115000a 0x10ac01740258002) (w 0x253401288fb014e 0x24fc4b08003002e 0xe00881290002 0x1b435d84bf0125)) (q (w 0x12fc03a40179292 0x1ec0368e85001e 0x3e001850d12f6 0x18d422b883b1cc9) (w 0x8243b440258c6e 0xe74086819d103a 0x208c3b789b50792 0x9462888271042)))))) (q (q (q (q (q (w 0x1a5c25285590a92 0x142c49b894712de 0x1434008800f073a 0x95c58840258006) (w 0x33041ad80d10cde 0x6745e48c77063e 0x339403e402f873a 0xcba030c697136a)) (q (w 0x3dfc25c88110616 0x1bc448b86170f4e 0xfec1fc8e170122 0x294221844507ee) (w 0x82c2f085e70bca 0x25bc00084a503f6 0x1b649b89470022 0x25bc25283a1005d))) (q (q (w 0xc2868947126e 0x1844108011001e 0x3c4a3850b004a 0x96001850d00f6) (w 0x314431a806d1039 0x27543c9871918c2 0x943bb877b1352 0x3c34b839d0a16)) (q (w 0x96001850d0022 0xbe44281a70849 0x274377801d09e1 0x358c81d874d04ae) (w 0x82c104810d0782 0x1c5c50a81b1165a 0x1c743bf871b0e16 0x1c544d48d550cda)))) (q (q (q (w 0x1c544d48c6108ba 0x2964622884308ba 0x251c2cf896f0a82 0x76286850b126e) (w 0xeac0ee8499011d 0xc603d803100e6 0xe6c065801d18ed 0x251c09484bb0062)) (q (w 0x157401c401d8a1a 0x74442907b034e 0x1294012894712fa 0xc28680110252) (w 0x144260400f801e 0x139c6cd81dd0c42 0x173c03289e70d1e 0x3c00ec07b12d2))) (q (q (w 0x772007c0030a1a 0xabc3ab804b052a 0x156c599402580de 0xac415685eb0a96) (w 0x1034117866b05ba 0x1dc39f8111155a 0x2e3450a89a90fb6 0x180438b87150e36)) (q (w 0x9449b883900d6 0x13c442907b034e 0x80c4a3896f12f6 0xefc286823f094a) (w 0xea012c39d0252 0x25a44bd861f00de 0x25f2012c50d004a 0x96286802500ae))))) (q (q (q (q (w 0x4440698d010161 0x2ad45c682ad00a6 0x2d5a018c06b073a 0xb7401b8049078a) (w 0xc54556812b0cda 0x24da01bc697073a 0x3c101850b00ce 0xe600880030a1a)) (q (w 0x1c5481d859716e5 0x11741e081fd055a 0x6740868b110fbe 0x944a3896f094a) (w 0x1434285893700d6 0x209c0438f468077 0x11402e80d300e2 0x2f24003834906b6))) (q (q (w 0xec25d85cf073a 0xbc01c89690d1e 0x143411f894712de 0x3c0128129077e) (w 0x2cb2003c0110006 0x1ac012c1290976 0x25f41c6850b126e 0xc286800f000e)) (q (w 0x25e401440078022 0x38a400a80170f2e 0xa82007c8ef041a 0x1d9c8598a150602) (w 0x4543598315082e 0x1b2428b80bc802b 0xf402d808a802f 0x5c006802980f6)))) (q (q (q (w 0x5200bc003000e 0x1c00640158406 0x24f2017c0030a2e 0xdc018403990e2) (w 0x18dc31a8021008e 0x254449786010b9a 0xe41018697094a 0x24d400a40218022)) (q (w 0x8426b8979003e 0xe7400884a50072 0x2f6c3cb40158d2e 0x340028015129e) (w 0x1c0078017005e 0x1ba2006c0110006 0xf243a482571c92 0x3184188866705ba))) (q (q (w 0x1c543d487bf0ede 0x3a2c4c887771022 0x82c10484d7022a 0x42cc1ad8256802b) (w 0x4541e083111a76 0x95c81d8b9c802f 0x18640f2401f8412 0x33b450080a901c2)) (q (w 0x163c2c9801f06b6 0x199c16f84d7022a 0xf041cd8015002e 0x1cc04c4015822a) (w 0x42cc15280cb183a 0x45400a83151316 0x25a444284bb0736 0x25f40058377058a)))))))) (q (q (q (q (w 0x145c4a3896f12aa 0x1ec00781290996 0xb442b2808e802b 0x1efc38f832f1086) (w 0xddc4b488851dc6 0x25f408a84d70016 0xa44a38955126e 0x1154275400b802a)) (q (w 0x344374870f004a 0x1d9c8598a1501c2 0xc542048415082e 0x10c4b4839b0d66) (w 0x25f408a84d7071a 0x3c4a3896f12aa 0x5628b84cb0016 0x24dc4be89790055))) (q (q (w 0x43426a401792aa 0x253c03582030736 0x5c200fc005125e 0x191436c865f0d52) (w 0x264423485790012 0x34426885651ce2 0x300402f8a15162a 0x1db48598415082e)) (q (w 0x2e143598b8d0ece 0xddc43c839b033a 0x80c01c8979126a 0x40e2004c115094a) (w 0x1dcc27584f10ab2 0x26a4318820118c2 0x2e342c9858f142a 0x67467d87170e2a)))) (q (q (w 0x24cc0358f810736 0x2413e8c250f2e 0x7c08a80d90d0a 0x2c00a8017000a) (w 0x1294003800f001a 0x8f2003c0030022 0xb3c02080810536 0x171c60c4009810a)) (w 0x176c11e80810012 0x240c00e8085059e 0xc286800700f6 0x13)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,97),(1,224),(2,2040039),(3,65),(4,1761320),(8,24),(9,1139528359912071232),(11,74961702814820458006126617),(12,27808429968783381346041876),(13,117656200593472),(17,609138438938087847371352571945),(19,12953296936),(20,16711745576),(22,13423386765),(25,16711688377),(26,12953559213),(31,1417381),(33,17114652897),(38,1121502422705258644),(40,1108009767845683387),(44,160531986292740),(45,135803109310628),(49,16712122561),(50,1892525),(52,12953559197),(57,102815344337044),(61,1351720),(66,12953526312),(79,136902620020800),(83,16711688264),(151,1117016417478754461),(222,16980385985),(232,140200686117036),(238,12483674284),(276,8707732500884695056524),(290,828759099466383400),(347,11216408561937858002960),(359,12953460776),(417,1148539965200146604),(419,1108009767241474203),(436,3210116314928714588185),(454,140204375875623),(608,119860593524838),(663,1013431975707943069),(666,869299194304897169),(689,123708548587693),(756,4685887372619134738452),(775,1261030437330010129),(777,28412966877232324765974536),(808,163285999861785),(910,3514649),(920,3252517),(927,3481897),(971,835668),(1038,170432825442329),(1143,16913186940),(1212,463918595274252313),(1219,123708548448429),(1267,15503909071),(1286,130855843930257),(1312,15503827140),(1335,69824827506726),(1346,10330559509787341668357),(1371,572013783364026409),(1418,3514711),(1474,1396172513494769689),(1487,227806659927586938473215590408),(1581,138004548583588),(1647,10920936402532599889945),(1666,571978045544669192),(1685,1261089810957910024),(1701,7564052382712339865754),(1749,1540300897388216345),(1785,140202833731774),(1861,1860038328989499417),(1878,11474370266987869519910),(1902,74961702850860256047923352),(1931,136905774579814),(1965,1860038328989302809),(2109,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2579618 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1cc41de8755056d 0x16412e853500e6 0x2a140348d2b03be 0x22144218cdf045e) (w 0x64c0cd873f0e3a 0x2074682876b0eda 0x1ac4a386c9021a 0x142c49b86010406)) (q (w 0x143400880071206 0xd1a005c0090006 0x29042978d4b0a02 0x190c0ee80510982) (w 0x173c03481c30046 0x25a434789e700ca 0x15742f4400d8a1a 0x2c006888520f6))) (q (q (w 0x25ec00880090252 0x251c0038903037a 0x2e12005c0030a1a 0x1b641c886331d5a) (w 0x316c30085cb0dba 0x261c01689370bae 0x188c01a822912d2 0xd0c01f80650592)) (q (w 0x25f4346838d0b3e 0x143400489030016 0x2600380030022 0x2adc005c5170051) (w 0x23dc48188f909ae 0x15740c98b9e801b 0x221483d84d700aa 0x25544a38121048a)))) (q (q (q (w 0x2c04282cf004e 0x6f4477812900f6 0x251c26b8a6e801f 0x5621580a712aa) (w 0x764aa8979126d 0x16c0ef865119bd 0x740198063014e 0x340078203002a)) (q (w 0x4400180070012 0x23f40028902801b 0x18cc2688a0c802b 0x209430786d51086) (w 0x36ac7458b150e2a 0x135c08a83af0b2a 0x6f4477869712aa 0x32c026401d8f2e))) (q (q (w 0x22042ca80690c26 0x19d40358369022a 0x1403180a7129e 0x1e5c00a800f003a) (w 0xc0038009001a 0x145c04f40058022 0x6c481800b12f2 0x183c7ad87148017)) (q (w 0x14d476e88430af2 0x4a403481c3025e 0x64c00c400d822a 0x34442907b0aba) (w 0x37cc4a381150252 0x24dc4be856303a2 0x3c1018979014e 0x23bc00880030016))))) (q (w 0x1c002801b0026 0x25f2000c0090002 0x10ac05389690086 0x5c78b80628017) (w 0x400a800b001e 0x440038009000a 0x6 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h106 h108 h114 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2579618 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z944 27),(R u114 Z1750 114),Z2657⟩,⟨⟨Z184,Z3954,Z184,Z184⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R Z507 u106 106),Z4074,(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1337 u122 122),(R u108 Z2197 108),Z3345⟩,⟨(R u15 Z734 15),Z1543,Z2387,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,Z1808,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z336,(R Z3996 u106 106),Z336,Z336⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),(R Z4097 u60 60),(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1435,(R u108 (R Z2271 u106 106) 108),Z3445⟩,⟨(R u15 Z786 15),Z1562,Z2416,Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1039 u116 116),(R Z1840 u44 44),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z421 1),Z4019,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1218 120),Z2046,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u108 Z604 108),(R Z4117 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,(R u85 Z1487 85),Z2329,Z3514⟩,⟨Z818,Z1608,(R u108 Z2466 108),Z3742⟩⟩,⟨⟨⟨Z156,Z3933,Z156,Z156⟩,(R u21 Z1079 21),(R u101 Z1894 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z474,(R Z4039 u106 106),Z474,Z474⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R Z3262 u128 128)⟩,⟨⟨Z683,(R Z4138 u60 60),Z683,Z683⟩,Z1518,Z2354,Z3569⟩,⟨Z894,(R Z1657 u128 128),Z2601,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z954 27),Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z247,Z3960,Z247,Z247⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z3028 121)⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,(R u27 Z1352 27),Z2222,Z3390⟩,⟨(R u15 Z747 15),Z1547,(R u15 Z2391 15),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),Z1814,(R u120 Z2795 120)⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,Z1188,Z2011,(R u121 Z3144 121)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,Z1439,(R u37 Z2278 37),Z3460⟩,⟨Z790,(R u15 Z1569 15),(R Z2432 u79 79),Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),Z1845,(R u120 Z2842 120)⟩,⟨⟨Z455,(R Z4023 u106 106),Z455,Z455⟩,(R u120 Z1223 120),(R u120 Z2053 120),Z3211⟩,⟨⟨(R u108 Z611 108),(R Z4122 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1500,Z2335,Z3521⟩,⟨(R Z825 u79 79),(R (R Z1628 u28 28) u64 64),(R Z2485 u128 128),Z3759⟩⟩,⟨⟨⟨Z160,Z3938,Z160,Z160⟩,(R u21 Z1085 21),Z1905,(R u57 Z2926 57)⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1288,Z2135,Z3321⟩,⟨⟨Z696,(R Z4151 u60 60),Z696,Z696⟩,Z1527,Z2369,Z3575⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R Z2615 u59 59),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z1774,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u108 Z3088 108)⟩,⟨⟨(R u27 Z520 27),Z4083,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u108 Z2257 108),Z3412⟩,⟨Z777,Z1553,Z2399,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),Z1822,Z2799⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,Z1196,Z2022,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4105,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1445 u91 91),(R u101 Z2304 101),Z3491⟩,⟨Z794,(R u15 Z1573 15),Z2444,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u108 Z1855 108),Z2852⟩,⟨⟨Z463,Z4028,Z463,Z463⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u15 Z621 15),Z4127,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1507,Z2342,Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),Z1633,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3764⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨Z484,Z4065,Z484,Z484⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨⟨Z719,(R Z4157 u60 60),Z719,Z719⟩,Z1533,(R Z2376 u106 106),Z3598⟩,⟨(R u114 Z925 114),(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,Z1788,Z2773⟩,⟨⟨(R Z298 u69 69),Z3991,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z525 15),Z4089,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1431,(R u108 Z2267 108),Z3434⟩,⟨(R u15 Z781 15),(R u27 Z1558 27),Z2409,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3906,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1026,Z1831,Z2826⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R Z2035 u56 56),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4112,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1475 85),(R u101 Z2313 101),Z3508⟩,⟨Z814,(R (R Z1602 u79 79) u91 91),(R Z2459 u64 64),Z3719⟩⟩,⟨⟨⟨Z149,Z3928,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R Z3258 u128 128)⟩,⟨⟨Z651,Z4132,Z651,Z651⟩,Z1514,Z2346,Z3563⟩,⟨(R u85 (R u65 Z868 65) 85),Z1644,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3774⟩⟩,⟨⟨⟨Z177,Z3949,Z177,Z177⟩,(R u85 Z1111 85),Z1931,(R u121 Z2940 121)⟩,⟨⟨Z496,Z4069,Z496,Z496⟩,Z1325,(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1539,Z2382,Z3615⟩,⟨Z930,Z1723,(R Z2642 u116 116),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z945 27),(R u114 Z1754 114),(R (R (R Z2669 u50 50) u56 56) u60 60)⟩,⟨⟨Z186,Z3955,Z186,Z186⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z512,(R Z4076 u60 60),Z512,Z512⟩,(R Z1338 u122 122),(R u108 Z2198 108),Z3351⟩,⟨(R u15 Z736 15),Z1544,Z2388,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,Z996,Z1810,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,Z1180,(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨(R u27 Z532 27),(R Z4098 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1436,(R u108 (R Z2272 u106 106) 108),Z3449⟩,⟨(R u15 Z787 15),(R u15 Z1563 15),Z2420,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3915 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1040 u116 116),(R Z1842 u44 44),(R u120 Z2839 120)⟩,⟨⟨Z429,Z4020,Z429,Z429⟩,Z1219,(R u120 Z2047 120),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u108 Z606 108),(R Z4118 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u85 Z1488 85),Z2330,Z3515⟩,⟨Z819,Z1609,(R u108 Z2472 108),Z3746⟩⟩,⟨⟨⟨Z157,Z3934,Z157,Z157⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3317⟩,⟨⟨Z687,Z4139,Z687,Z687⟩,Z1519,Z2358,Z3570⟩,⟨Z897,(R Z1658 u128 128),Z2604,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z956 27),Z1770,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z258,Z3981,Z258,Z258⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨⟨(R u15 Z517 15),Z4080,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u27 Z1355 27),(R u108 Z2254 108),Z3395⟩,⟨(R u15 Z748 15),Z1548,(R u15 Z2392 15),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),Z1818,(R u114 Z2796 114)⟩,⟨⟨Z375,Z4003,Z375,Z375⟩,Z1190,Z2016,(R u121 Z3150 121)⟩,⟨⟨Z566,Z4102,Z566,Z566⟩,Z1440,(R u37 Z2285 37),Z3465⟩,⟨Z791,(R u27 (R u15 Z1570 15) 27),Z2435,Z3708⟩⟩,⟨⟨⟨Z113,Z3920,Z113,Z113⟩,(R u21 Z1052 21),(R u108 Z1846 108),Z2849⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u120 Z1224 120),(R u120 Z2054 120),Z3227⟩,⟨⟨Z612,(R Z4123 u106 106),Z612,Z612⟩,Z1501,Z2336,Z3522⟩,⟨(R Z828 u79 79),(R (R Z1629 u28 28) u64 64),Z2488,Z3760⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4047 u60 60),Z479,Z479⟩,Z1305,(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,Z1529,Z2370,Z3577⟩,⟨(R u114 Z922 114),(R u37 (R u1 Z1677 1) 37),(R Z2616 u59 59),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1775,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,Z3987,Z287,Z287⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z521,Z4084,Z521,Z521⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u108 Z2258 108),Z3417⟩,⟨(R u15 Z778 15),(R u27 Z1554 27),(R u15 Z2400 15),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,Z1824,Z2806⟩,⟨⟨Z404,(R Z4011 u60 60),Z404,Z404⟩,Z1199,Z2026,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4107,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u21 Z1449 21),(R u101 Z2307 101),Z3495⟩,⟨Z795,Z1583,(R (R Z2456 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u108 Z1862 108),Z2858⟩,⟨⟨Z465,(R Z4031 u60 60),Z465,Z465⟩,(R u120 Z1228 120),Z2059,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u15 Z622 15),Z4128,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1511,Z2343,Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3767⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,(R Z1313 u58 58),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨⟨Z720,Z4158,Z720,Z720⟩,Z1536,(R Z2377 u106 106),Z3602⟩,⟨(R u114 Z927 114),(R u101 (R u65 Z1703 65) 101),Z2636,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,Z1797,(R (R Z2775 u50 50) u56 56)⟩,⟨⟨Z300,Z3993,Z300,Z300⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z528 27),Z4090,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1432,(R u108 Z2268 108),Z3436⟩,⟨(R u15 Z782 15),(R u27 (R u15 Z1559 15) 27),Z2411,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3907 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,Z1834,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1215 120),Z2042,Z3194⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4113,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3509⟩,⟨Z815,(R (R Z1604 u79 79) u91 91),(R (R Z2460 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨Z150,(R Z3929 u106 106),Z150,Z150⟩,Z1076,(R u101 Z1890 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z471,Z4036,Z471,Z471⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R Z3259 u128 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4134,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1515,Z2347,Z3564⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1654 u128 128),Z2594,Z3784⟩⟩,⟨⟨⟨Z178,(R Z3950 u106 106),Z178,Z178⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4070,Z497,Z497⟩,Z1328,(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨⟨(R u15 Z725 15),(R Z4165 u60 60),(R u15 Z725 15),(R u15 Z725 15)⟩,Z1540,Z2383,Z3616⟩,⟨Z936,Z1727,(R Z2643 u116 116),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,(R u114 Z1757 114),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z187,(R Z3958 u60 60),Z187,Z187⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u121 Z3026 121)⟩,⟨⟨(R u15 Z513 15),Z4077,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1339 u122 122),(R u108 Z2201 108),Z3352⟩,⟨(R u15 Z743 15),Z1545,(R u15 Z2389 15),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1002,Z1811,(R u120 Z2793 120)⟩,⟨⟨Z359,Z3998,Z359,Z359⟩,Z1182,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,Z1437,(R u108 (R Z2273 u106 106) 108),Z3456⟩,⟨Z788,(R u27 (R u15 Z1565 15) 27),Z2425,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u116 116),(R Z1843 u44 44),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z449 65),Z4021,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1221 120),(R u120 Z2049 120),(R Z3209 u122 122)⟩,⟨⟨(R u108 Z607 108),(R Z4119 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u85 Z1490 85),Z2332,Z3517⟩,⟨Z820,Z1620,(R u108 Z2474 108),Z3756⟩⟩,⟨⟨⟨Z158,Z3935,Z158,Z158⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3318⟩,⟨⟨Z688,Z4140,Z688,Z688⟩,Z1521,Z2359,Z3572⟩,⟨(R Z906 u50 50),Z1659,Z2607,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,Z1771,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z261,Z3982,Z261,Z261⟩,(R u21 Z1144 21),Z1958,(R u121 Z3037 121)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R Z4081 u106 106),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R u27 Z1358 27),(R u108 Z2255 108),Z3403⟩,⟨(R u15 Z749 15),Z1550,Z2394,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),Z1819,(R u114 Z2797 114)⟩,⟨⟨Z400,Z4004,Z400,Z400⟩,Z1193,Z2018,Z3155⟩,⟨⟨Z567,(R Z4103 u106 106),Z567,Z567⟩,(R Z1441 u91 91),(R u37 Z2287 37),Z3467⟩,⟨Z792,(R u27 Z1571 27),Z2437,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1849 108),Z2850⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,Z1225,Z2055,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1503,Z2340,Z3524⟩,⟨Z830,(R (R Z1631 u28 28) u64 64),(R Z2511 u50 50),Z3762⟩⟩,⟨⟨⟨Z162,Z3941,Z162,Z162⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,(R (R Z1310 u28 28) u58 58),(R Z2139 u44 44),Z3323⟩,⟨⟨Z710,Z4153,Z710,Z710⟩,Z1530,Z2371,Z3578⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),(R Z2618 u59 59),Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),Z1782,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z3988,Z288,Z288⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z3105⟩,⟨⟨(R u27 Z522 27),Z4085,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u108 Z2259 108),Z3432⟩,⟨(R u15 Z779 15),(R u15 Z1556 15),(R u15 Z2401 15),Z3656⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,Z1020,Z1825,Z2823⟩,⟨⟨Z405,(R Z4012 u60 60),Z405,Z405⟩,(R Z1205 u56 56),Z2029,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4108,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1455 21),(R u101 Z2310 101),Z3500⟩,⟨Z796,Z1588,(R Z2457 u44 44),Z3716⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u85 Z1066 85),(R Z1867 u116 116),(R u120 Z2889 120)⟩,⟨⟨Z466,Z4032,Z466,Z466⟩,Z1235,Z2064,(R Z3237 u59 59)⟩,⟨⟨(R Z643 u5 5),(R Z4130 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1512,Z2344,Z3547⟩,⟨(R u21 (R u1 Z849 1) 21),Z1638,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3769⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R u121 Z2938 121)⟩,⟨⟨Z488,Z4067,Z488,Z488⟩,(R (R Z1314 u28 28) u58 58),Z2170,Z3331⟩,⟨⟨Z721,Z4159,Z721,Z721⟩,Z1537,(R Z2378 u106 106),Z3613⟩,⟨(R u114 Z928 114),(R u101 (R u65 Z1704 65) 101),Z2639,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,Z1799,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u15 Z309 15),Z3994,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4091,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1433,(R u108 Z2269 108),Z3437⟩,⟨(R u15 Z783 15),(R u27 Z1560 27),Z2413,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u116 116),Z1837,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z415 1),Z4016,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,(R u120 Z2043 120),Z3204⟩,⟨⟨(R u108 Z600 108),(R Z4114 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u85 Z1482 85),(R u101 Z2320 101),Z3510⟩,⟨Z816,(R (R Z1605 u79 79) u91 91),(R (R Z2461 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨Z151,Z3930,Z151,Z151⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2076 57),(R Z3260 u128 128)⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1516,Z2348,Z3566⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1655 u128 128),Z2598,Z3786⟩⟩,⟨⟨⟨Z181,Z3951,Z181,Z181⟩,Z1128,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,Z1331,(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨⟨(R u15 Z727 15),(R Z4166 u60 60),(R u15 Z727 15),(R u15 Z727 15)⟩,Z1541,Z2385,Z3617⟩,⟨(R u27 Z941 27),Z1730,(R Z2644 u116 116),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z953 27),(R Z1760 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z191,Z3959,Z191,Z191⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z3027 121)⟩,⟨⟨(R u27 Z515 27),Z4078,(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1340 u122 122),(R u108 Z2205 108),Z3375⟩,⟨(R u15 Z745 15),Z1546,Z2390,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1005,Z1813,(R u120 Z2794 120)⟩,⟨⟨Z360,Z3999,Z360,Z360⟩,Z1187,(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨⟨Z547,Z4100,Z547,Z547⟩,Z1438,(R u108 (R Z2275 u106 106) 108),Z3458⟩,⟨Z789,(R u27 Z1566 27),(R Z2430 u79 79),Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3917,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R Z1844 u44 44),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u120 Z2051 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4121 u60 60) u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u85 Z1493 85),Z2333,Z3519⟩,⟨Z822,(R Z1627 u28 28),(R u108 Z2479 108),Z3758⟩⟩,⟨⟨⟨Z159,(R Z3937 u60 60),Z159,Z159⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R Z1282 u91 91),(R Z2112 u106 106),Z3319⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,Z1524,Z2365,Z3574⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1666 1) 37),Z2613,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,Z1773,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1145 21),(R u37 Z1959 37),(R u121 Z3039 121)⟩,⟨⟨(R u15 Z519 15),(R Z4082 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u108 Z2256 108),Z3410⟩,⟨(R u15 Z750 15),Z1551,(R u15 Z2395 15),Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),Z1821,(R u114 Z2798 114)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,Z1194,Z2020,Z3158⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,(R Z1444 u91 91),(R u37 Z2291 37),Z3488⟩,⟨Z793,(R u27 (R u15 Z1572 15) 27),Z2439,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u108 Z1853 108),Z2851⟩,⟨⟨Z462,Z4027,Z462,Z462⟩,(R u120 Z1226 120),(R u120 Z2056 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u15 Z619 15),Z4126,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1504,Z2341,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1632 u28 28) u64 64),(R u121 (R u114 Z2516 114) 121),Z3763⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z481,Z4049,Z481,Z481⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨⟨Z718,(R Z4156 u60 60),Z718,Z718⟩,Z1532,Z2375,Z3579⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z988 u91 91),Z1785,Z2753⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4086,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R (R u27 Z1367 27) u59 59),(R u108 Z2266 108),Z3433⟩,⟨(R u15 Z780 15),Z1557,(R u15 Z2402 15),Z3661⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z1023,Z1830,Z2824⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,(R Z1206 u56 56),(R Z2034 u56 56),(R Z3183 u58 58)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4111 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1456 21),(R u101 Z2311 101),Z3505⟩,⟨Z797,(R (R Z1600 u79 79) u91 91),(R (R Z2458 u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨Z146,Z3927,Z146,Z146⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z469,Z4033,Z469,Z469⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2067 57),Z3257⟩,⟨⟨Z650,Z4131,Z650,Z650⟩,Z1513,Z2345,Z3550⟩,⟨(R u85 (R u65 Z862 65) 85),Z1643,(R (R u114 Z2592 114) u122 122),Z3773⟩⟩,⟨⟨⟨Z175,Z3947,Z175,Z175⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z491,(R Z4068 u106 106),Z491,Z491⟩,Z1316,Z2188,Z3333⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1538,(R Z2381 u106 106),Z3614⟩,⟨(R u114 Z929 114),Z1712,(R Z2641 u116 116),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z993,Z1801,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R Z323 u5 5),(R Z3995 u106 106),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z530 15),Z4093,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1434,(R u108 (R Z2270 u106 106) 108),Z3439⟩,⟨(R u15 Z784 15),(R u15 Z1561 15),Z2414,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1038 u116 116),(R Z1839 u44 44),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z417 1),Z4017,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1217 120),(R u120 Z2045 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u108 Z601 108),(R Z4115 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u85 Z1484 85),(R u101 Z2322 101),Z3512⟩,⟨Z817,Z1606,(R u108 Z2462 108),Z3724⟩⟩,⟨⟨⟨Z155,Z3931,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,(R u57 (R u27 Z1251 27) 57),(R u57 Z2080 57),(R Z3261 u128 128)⟩,⟨⟨Z678,Z4136,Z678,Z678⟩,Z1517,Z2353,Z3568⟩,⟨Z883,(R Z1656 u128 128),Z2600,Z3787⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,Z1129,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,(R Z1336 u122 122),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨(R u15 Z730 15),Z4167,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1542,(R u15 Z2386 15),Z3618⟩,⟨Z943,(R Z1735 u50 50),(R Z2645 u116 116),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
