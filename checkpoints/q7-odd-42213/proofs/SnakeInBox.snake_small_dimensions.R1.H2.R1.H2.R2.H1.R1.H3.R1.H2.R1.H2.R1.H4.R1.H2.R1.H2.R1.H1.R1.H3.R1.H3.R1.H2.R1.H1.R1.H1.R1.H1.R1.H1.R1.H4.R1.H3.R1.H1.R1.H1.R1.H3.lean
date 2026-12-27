import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2612082 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1532083) (lf 139103053717661) (lf 1835104)) (node (lf 10035389090457605750792) (lf 139100905906333) (lf 139654017433774) (lf 10035389090457605750792)) (node (lf 1261021641035644936) (lf 1794253) (lf 3514795) (lf 1261021641035644936)) (node (lf 3154436103) (lf 990910679573217428) (lf 3457359) (lf 3154436103))) (node (node (lf 13221798021) (lf 101167016493206) (lf 8523604055) (lf 13221798021)) (node (lf 46731190509587) (lf 17114341567) (lf 2056315) (lf 46731190509587)) (node (lf 6107144219) (lf 5436465223) (lf 3440925) (lf 6107144219)) (node (lf 4094042157) (lf 999917328870719638) (lf 3277149) (lf 4094042157))) (node (node (lf 73735) (lf 9224227824150620029082) (lf 193520556818512) (lf 73735)) (node (lf 117108525670547) (lf 869299194305118384) (lf 1711436586065559612) (lf 117108525670547)) (node (lf 8117288054694580748428) (lf 6510223439) (lf 3440943) (lf 8117288054694580748428)) (node (lf 7449485359) (lf 1810525) (lf 3178861) (lf 7449485359))) (node (node (lf 86321394720901) (lf 95509714816837451367415836) (lf 200118431744044) (lf 86321394720901)) (node (lf 1677910023) (lf 647239) (lf 140203773386943) (lf 1677910023)) (node (lf 123708011454621) (lf 6107603027) (lf 3522881) (lf 123708011454621)) (node (lf 3288702993) (lf 105181121531399715726917660) (lf 3408255) (lf 3288702993)))) (node (node (node (lf 9798992004) (lf 1387141674136125476) (lf 1826911) (lf 9798992004)) (node (lf 7674638256168252850316) (lf 9298010295745849426076) (lf 1007699) (lf 7674638256168252850316)) (node (lf 119309428007061) (lf 5436448837) (lf 3457297) (lf 119309428007061)) (node (lf 11678310534) (lf 1761367) (lf 3391829) (lf 11678310534))) (node (node (lf 9597689991) (lf 12416622745) (lf 123710025162959) (lf 9597689991)) (node (lf 46731190542357) (lf 1144019871287689390) (lf 8523833435) (lf 46731190542357)) (node (lf 1286173) (lf 6375989319) (lf 3227941) (lf 1286173)) (node (lf 12685025453) (lf 123709622493337) (lf 3375457) (lf 12685025453))) (node (node (lf 73733) (lf 68723839311931) (lf 8302034753247350751392) (lf 73733)) (node (lf 99516071190661) (lf 869298094524989600) (lf 139105067049149) (lf 99516071190661)) (node (lf 4228046863) (lf 6510223377) (lf 3424565) (lf 4228046863)) (node (lf 11879702695) (lf 68725718605909) (lf 3482023) (lf 11879702695))) (node (node (lf 112711552868493) (lf 103916399665309) (lf 16980484301) (lf 112711552868493)) (node (lf 5838659591) (lf 118211393151111) (lf 140203706269886) (lf 5838659591)) (node (lf 123708011454609) (lf 14430150867) (lf 3342661) (lf 123708011454609)) (node (lf 12953460911) (lf 123709890977949) (lf 3539327) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 103915996881045) (lf 69825498701911) (lf 4630814725)) (node (lf 1812127763) (lf 4362592303) (lf 679987) (lf 1812127763)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 3408153) (lf 7969714099905612644488)) (node (lf 162730942431240) (lf 1540282755446259734) (lf 3539285) (lf 162730942431240))) (node (node (lf 11208351879) (lf 1531963) (lf 140202699579599) (lf 11208351879)) (node (lf 29139004465157) (lf 1441187619047702576) (lf 16980598971) (lf 29139004465157)) (node (lf 103914654638235) (lf 14027448519) (lf 3457321) (lf 103914654638235)) (node (lf 12684992653) (lf 123159866671256) (lf 3514795) (lf 12684992653))) (node (node (lf 204809) (lf 35738221977629) (lf 1013430876934635680) (lf 204809)) (node (lf 117110136348821) (lf 1459212463857246212) (lf 1139548160517701820) (lf 117110136348821)) (node (lf 1288081174635429910) (lf 14027448465) (lf 3391803) (lf 1288081174635429910)) (node (lf 11745419407) (lf 53332555767837) (lf 3375485) (lf 11745419407))) (node (node (lf 1140973575) (lf 106115557138589) (lf 16980484269) (lf 1140973575)) (node (lf 118207768879239) (lf 1477224662940811272) (lf 3227907) (lf 118207768879239)) (node (lf 3557138469) (lf 14430134419) (lf 3457353) (lf 3557138469)) (node (lf 11879686289) (lf 123709890928845) (lf 1277980) (lf 11879686289)))) (node (node (node (lf 11074117765) (lf 846776247694688404) (lf 8523620447) (lf 11074117765)) (node (lf 15944596496403) (lf 8523341871) (lf 1859795) (lf 15944596496403)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 3522841) (lf 7969822190145161560200)) (node (lf 1532077) (lf 999917878962176198) (lf 3473751) (lf 1532077))) (node (node (lf 13356032135) (lf 12819341499) (lf 1585320401457348688) (lf 13356032135)) (node (lf 83418980732527781374738436) (lf 106115691421873) (lf 1144052860663316666) (lf 83418980732527781374738436)) (node (lf 121506840682645) (lf 13893165199) (lf 3244331) (lf 121506840682645)) (node (lf 1433647) (lf 14967087323) (lf 3424615) (lf 1433647))) (node (node (lf 83572078723204) (lf 68723839311901) (lf 129757540286628) (lf 83572078723204)) (node (lf 7822230220957683957892) (lf 14295801989) (lf 1720444884832075838) (lf 7822230220957683957892)) (node (lf 106113677893785) (lf 15101206673) (lf 3408193) (lf 106113677893785)) (node (lf 1450033) (lf 68725718556749) (lf 3506557) (lf 1450033))) (node (node (lf 113811198713999) (lf 139101174472861) (lf 8523735087) (lf 113811198713999)) (node (lf 1253401) (lf 647245) (lf 3326211) (lf 1253401)) (node (lf 11611185285) (lf 1531270608053633044) (lf 3244363) (lf 11611185285)) (node (lf 3959857203) (lf 123709890863261) (lf 1736788) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 1466515) (lf 139103053652125) (lf 2064508)) (node (lf 6493974569610265067656) (lf 7084401006900703232156) (lf 1958065) (lf 6493974569610265067656)) (node (lf 153933305790472) (lf 1794255) (lf 3547567) (lf 153933305790472)) (node (lf 385063) (lf 972894631594852500) (lf 3178833) (lf 385063))) (node (node (lf 1105927) (lf 104465954029718) (lf 8523604047) (lf 1105927)) (node (lf 46732801122323) (lf 140200686117039) (lf 8523849851) (lf 46732801122323)) (node (lf 10404369013426366930962) (lf 6376005711) (lf 3490077) (lf 10404369013426366930962)) (node (lf 7315267629) (lf 123709622509781) (lf 3293533) (lf 7315267629))) (node (node (lf 13745036271621) (lf 1548349) (lf 193520556802128) (lf 13745036271621)) (node (lf 86321931657349) (lf 869299194305118368) (lf 14020088513050138345532) (lf 86321931657349)) (node (lf 8117414157133615939732) (lf 5436465169) (lf 3178801) (lf 8117414157133615939732)) (node (lf 7449600047) (lf 53332555817045) (lf 3244397) (lf 7449600047))) (node (node (lf 112709673787525) (lf 106115557187765) (lf 2072813) (lf 112709673787525)) (node (lf 5838675991) (lf 712775) (lf 140204511707358) (lf 5838675991)) (node (lf 106113677861009) (lf 5704933395) (lf 3547567) (lf 106113677861009)) (node (lf 4362477585) (lf 105181121517887267174711324) (lf 3441023) (lf 4362477585)))) (node (node (node (lf 1089541) (lf 1387141674136125460) (lf 69825498701915) (lf 1089541)) (node (lf 7674638256168252850312) (lf 1564735) (lf 1007667) (lf 7674638256168252850312)) (node (lf 119309428072601) (lf 6241787981) (lf 3522833) (lf 119309428072601)) (node (lf 1333091880531165192) (lf 1540282755446358086) (lf 3424597) (lf 1333091880531165192))) (node (node (lf 10134560903) (lf 12953526425) (lf 140202833862871) (lf 10134560903)) (node (lf 29138736029701) (lf 1581121) (lf 8523833403) (lf 29138736029701)) (node (lf 51129237069845) (lf 7449862223) (lf 3375401) (lf 51129237069845)) (node (lf 15906250925) (lf 123159866687700) (lf 3408225) (lf 15906250925))) (node (node (lf 1677860873) (lf 33539064504349) (lf 1013431976714764448) (lf 1677860873)) (node (lf 117110136316053) (lf 1613893) (lf 139105000063196) (lf 117110136316053)) (node (lf 6375530511) (lf 12396644407632502292496) (lf 3506485) (lf 6375530511)) (node (lf 12819243183) (lf 68725718605853) (lf 3252619) (lf 12819243183))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 16980484269) (lf 112711552966797)) (node (lf 10268893331) (lf 13826056326) (lf 1148555359906676926) (lf 10268893331)) (node (lf 864779649611399312) (lf 14698586323) (lf 3375433) (lf 864779649611399312)) (node (lf 11879702673) (lf 139103053766869) (lf 1179664) (lf 11879702673)))) (node (node (node (lf 9463472261) (lf 846777897163571364) (lf 6510338135) (lf 9463472261)) (node (lf 10134659219) (lf 69823350956079) (lf 2056419) (lf 10134659219)) (node (lf 7969822190145161576596) (lf 7315628109) (lf 3424537) (lf 7969822190145161576596)) (node (lf 385069) (lf 119311441748119) (lf 3359063) (lf 385069))) (node (node (lf 13355835527) (lf 4228358203) (lf 1144037465621479630) (lf 13355835527)) (node (lf 46731190509573) (lf 175926223028272) (lf 17114816731) (lf 46731190509573)) (node (lf 86322065875085) (lf 14966989007) (lf 3506473) (lf 86322065875085)) (node (lf 15906349229) (lf 6376104027) (lf 3539297) (lf 15906349229))) (node (node (lf 84122371432583) (lf 68723839311925) (lf 1859683) (lf 84122371432583)) (node (lf 117110136283269) (lf 14295867589) (lf 139104060407996) (lf 117110136283269)) (node (lf 1288081174635429902) (lf 15101206733) (lf 3277117) (lf 1288081174635429902)) (node (lf 16040452263) (lf 68725987057741) (lf 3391869) (lf 16040452263))) (node (node (lf 3154255887) (lf 139101174472885) (lf 15906480301) (lf 3154255887)) (node (lf 14429659287) (lf 180324605132808) (lf 3252619) (lf 14429659287)) (node (lf 3557072901) (lf 1744981) (lf 3490121) (lf 3557072901)) (node (lf 12953460881) (lf 139103322218709) (lf 138548935098396) (lf 12953460881)))) (node (node (node (lf 13221601413) (lf 12819308695) (lf 69825364451415) (lf 13221601413)) (node (lf 29138736029715) (lf 12953575611) (lf 1859763) (lf 29138736029715)) (node (lf 1269787) (lf 14832738445) (lf 3277083) (lf 1269787)) (node (lf 1532079) (lf 999917878962176150) (lf 3490135) (lf 1532079))) (node (node (lf 1122313) (lf 12685107355) (lf 1585320401457348688) (lf 1122313)) (node (lf 86321931657363) (lf 106115691323553) (lf 2072701) (lf 86321931657363)) (node (lf 121508719763613) (lf 16040845519) (lf 3260715) (lf 121508719763613)) (node (lf 3288719399) (lf 14832853147) (lf 3457383) (lf 3288719399))) (node (node (lf 1155085) (lf 33538661785629) (lf 196819964149830) (lf 1155085)) (node (lf 1237015) (lf 116561924366468) (lf 1720444884831944766) (lf 1237015)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 3440961) (lf 123705863938201)) (node (lf 4362477615) (lf 68725718556701) (lf 3539325) (lf 4362477615))) (node (node (lf 113261375774854) (lf 103915996946589) (lf 17114718415) (lf 113261375774854)) (node (lf 1261021641035644936) (lf 745551) (lf 3350935) (lf 1261021641035644936)) (node (lf 12148056197) (lf 1531274456545656852) (lf 3260747) (lf 12148056197)) (node (lf 3557187603) (lf 139103322218653) (lf 138552693194836) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 9298167940976811278492) (lf 2080894)) (node (lf 7674566190327676371080) (lf 9298023808194401697964) (lf 130857723101360) (lf 7674566190327676371080)) (node (lf 153933305774088) (lf 14631420108) (lf 3383707) (lf 153933305774088)) (node (lf 319495) (lf 990909030104334484) (lf 3342673) (lf 319495))) (node (node (lf 1543626759) (lf 104465551376534) (lf 123710025195735) (lf 1543626759)) (node (lf 15944596496389) (lf 17114325179) (lf 8389615707) (lf 15944596496389)) (node (lf 120409073885339) (lf 7449747535) (lf 3359007) (lf 120409073885339)) (node (lf 7315234853) (lf 119311441764505) (lf 3342685) (lf 7315234853))) (node (node (lf 1677795333) (lf 35738222026805) (lf 123710025113761) (lf 1677795333)) (node (lf 99516339658901) (lf 869299194305052832) (lf 1711436585126035516) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 6510223437) (lf 3375413) (lf 8117414157133615890572)) (node (lf 7449468943) (lf 68725987057755) (lf 3309933) (lf 7449468943))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 1941709) (lf 95118293082253)) (node (lf 47830433718279) (lf 5839052807) (lf 140204511707326) (lf 47830433718279)) (node (lf 123705863905425) (lf 6107619411) (lf 3178821) (lf 123705863905425)) (node (lf 11215908654132681342992) (lf 123709890978005) (lf 3473791) (lf 11215908654132681342992)))) (node (node (node (lf 4630585349) (lf 1387137825643986964) (lf 6510338139) (lf 4630585349)) (node (lf 7674638256168252833928) (lf 4362592315) (lf 811091) (lf 7674638256168252833928)) (node (lf 119309428007049) (lf 7315529805) (lf 3178773) (lf 119309428007049)) (node (lf 162730271342600) (lf 1540282755446358038) (lf 3473749) (lf 162730271342600))) (node (node (lf 11208302727) (lf 106115288703129) (lf 140202833862863) (lf 11208302727)) (node (lf 46730922074117) (lf 1441187619047702576) (lf 17114833147) (lf 46730922074117)) (node (lf 10478164998020038606868) (lf 7449731087) (lf 3408169) (lf 10478164998020038606868)) (node (lf 12684992677) (lf 119311374647448) (lf 3440993) (lf 12684992677))) (node (node (lf 1677860873) (lf 68723570860085) (lf 1013431976714698912) (lf 1677860873)) (node (lf 99516339626117) (lf 5704884293) (lf 139105000063164) (lf 99516339626117)) (node (lf 6375858199) (lf 15101206735) (lf 3522869) (lf 6375858199)) (node (lf 16040468655) (lf 53332555767885) (lf 3449251) (lf 16040468655))) (node (node (lf 774704907479523460) (lf 139100906021021) (lf 15906480301) (lf 774704907479523460)) (node (lf 118207768879251) (lf 5436399685) (lf 3162371) (lf 118207768879251)) (node (lf 1008911880453062808) (lf 14295916691) (lf 3408201) (lf 1008911880453062808)) (node (lf 106114751766673) (lf 121510733455517) (lf 1245208) (lf 106114751766673)))) (node (node (node (lf 10000343173) (lf 846777897163571348) (lf 69825498701903) (lf 10000343173)) (node (lf 7748434236364146507923) (lf 8523358271) (lf 2056403) (lf 7748434236364146507923)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3473689) (lf 7969822186296669536392)) (node (lf 163831125229612) (lf 122610110881991) (lf 3408215) (lf 163831125229612))) (node (node (lf 11208417415) (lf 4094124059) (lf 1144036915530088654) (lf 11208417415)) (node (lf 46732801187861) (lf 175926223011888) (lf 17114816699) (lf 46732801187861)) (node (lf 103914386186381) (lf 14966972615) (lf 3522857) (lf 103914386186381)) (node (lf 15906218125) (lf 6241869851) (lf 3359079) (lf 15906218125))) (node (node (lf 84122371432581) (lf 35738221912093) (lf 1859781) (lf 84122371432581)) (node (lf 6641530511650192507012) (lf 117111747289221) (lf 2089087) (lf 6641530511650192507012)) (node (lf 1288081174635397134) (lf 123709085556881) (lf 3350935) (lf 1288081174635397134)) (node (lf 16040452239) (lf 53332555702301) (lf 3416479) (lf 16040452239))) (node (node (lf 5301739535) (lf 106115557073053) (lf 1957999) (lf 5301739535)) (node (lf 14429642899) (lf 180325276237832) (lf 3260675) (lf 14429642899)) (node (lf 1315079681447600132) (lf 1531274456545771588) (lf 3539273) (lf 1315079681447600132)) (node (lf 864788446912544912) (lf 123709890928797) (lf 1474612) (lf 864788446912544912)))) (node (node (node (lf 11074183301) (lf 104465954128038) (lf 8523604059) (lf 11074183301)) (node (lf 46730922074131) (lf 140200686117051) (lf 1728691) (lf 46730922074131)) (node (lf 1946378259) (lf 8707854109071898083468) (lf 3326235) (lf 1946378259)) (node (lf 12483674284) (lf 972895731106496662) (lf 3539287) (lf 12483674284))) (node (node (lf 1677795335) (lf 12550824091) (lf 193520556818524) (lf 1677795335)) (node (lf 99516071190675) (lf 106115557171377) (lf 1711436586065690716) (lf 99516071190675)) (node (lf 103914386137229) (lf 16040714383) (lf 3309867) (lf 103914386137229)) (node (lf 4228259887) (lf 14967070875) (lf 3506535) (lf 4228259887))) (node (node (lf 15944059559941) (lf 68723570810925) (lf 196819964149798) (lf 15944059559941)) (node (lf 1677910035) (lf 1630279) (lf 1720444884026638398) (lf 1677910035)) (node (lf 106113677893777) (lf 1728595) (lf 3473729) (lf 106113677893777)) (node (lf 3288719377) (lf 68725718491165) (lf 3359103) (lf 3288719377))) (node (node (lf 1187857) (lf 139100905971885) (lf 17114718383) (lf 1187857)) (node (lf 1261021641035644936) (lf 181425459019852) (lf 3416479) (lf 1261021641035644936)) (node (lf 98967590576260) (lf 121510330671253) (lf 3293515) (lf 98967590576260)) (node (lf 1482931) (lf 139103053717709) (lf 1753174) (lf 1482931))))) (node (node (node (node (lf 1204359) (lf 33538661720085) (lf 9298154428528259072156) (lf 1204359)) (node (lf 7674638247921714299016) (lf 9298023808194401632412) (lf 1007715) (lf 7674638247921714299016)) (node (lf 119307280490633) (lf 1679437) (lf 3408145) (lf 119307280490633)) (node (lf 11745419399) (lf 990910679573102740) (lf 3375445) (lf 11745419399))) (node (node (lf 4764917767) (lf 12953526453) (lf 140202833862875) (lf 4764917767)) (node (lf 29139004497941) (lf 17114325167) (lf 8389615675) (lf 29139004497941)) (node (lf 119859250946194) (lf 5436465167) (lf 3522847) (lf 119859250946194)) (node (lf 11879686309) (lf 123709622509721) (lf 3318163) (lf 11879686309))) (node (node (lf 1677795333) (lf 35738222026781) (lf 1013431976714764496) (lf 1677795333)) (node (lf 117108525703317) (lf 869299194036617376) (lf 139105067180221) (lf 117108525703317)) (node (lf 6375563287) (lf 5436448785) (lf 3391797) (lf 6375563287)) (node (lf 91277957943850287122137102) (lf 53332555816989) (lf 3285391) (lf 91277957943850287122137102))) (node (node (lf 112710479126669) (lf 139101174472891) (lf 1941677) (lf 112710479126669)) (node (lf 5838659603) (lf 581639) (lf 140204511576254) (lf 5838659603)) (node (lf 123708011454617) (lf 5839151123) (lf 3227973) (lf 123708011454617)) (node (lf 106114751783057) (lf 139103322218715) (lf 3506559) (lf 106114751783057)))) (node (node (node (lf 1409392645) (lf 1387141674136010772) (lf 53332690001999) (lf 1409392645)) (node (lf 1543675923) (lf 69823350956091) (lf 811059) (lf 1543675923)) (node (lf 6789122479188201341064) (lf 6241755205) (lf 3375385) (lf 6789122479188201341064)) (node (lf 162730942447624) (lf 1540278906820018198) (lf 3490133) (lf 162730942447624))) (node (node (lf 13355786375) (lf 105565532881048) (lf 140202699612375) (lf 13355786375)) (node (lf 46732801155093) (lf 175926223028284) (lf 16980599003) (lf 46732801155093)) (node (lf 10478164998020038557708) (lf 100949364644900102929432590) (lf 3424553) (lf 10478164998020038557708)) (node (lf 11611185293) (lf 123159866687640) (lf 3490145) (lf 11611185293))) (node (node (lf 139273) (lf 35738221977645) (lf 1013431976446263456) (lf 139273)) (node (lf 117108525670533) (lf 5704818693) (lf 139104999932092) (lf 117108525670533)) (node (lf 6375858191) (lf 123709085573265) (lf 3359035) (lf 6375858191)) (node (lf 12819226791) (lf 68725987057749) (lf 3187075) (lf 12819226791))) (node (node (lf 918828892453707908) (lf 106115557138605) (lf 16980484301) (lf 918828892453707908)) (node (lf 10268893319) (lf 180325276237892) (lf 3187075) (lf 10268893319)) (node (lf 1351717) (lf 14698602707) (lf 3424585) (lf 1351717)) (node (lf 12953460909) (lf 139103053766813) (lf 116558702215196) (lf 12953460909)))) (node (node (node (lf 10000375941) (lf 828761849185206420) (lf 6510338127) (lf 10000375941)) (node (lf 1220629) (lf 8523341883) (lf 2056371) (lf 1220629)) (node (lf 7969822190145161576584) (lf 14832738501) (lf 3490073) (lf 7969822190145161576584)) (node (lf 1433773) (lf 122610110881943) (lf 3424599) (lf 1433773))) (node (node (lf 13355901063) (lf 94905178124558541550665754) (lf 1843297) (lf 13355901063)) (node (lf 46732801122309) (lf 106115691421881) (lf 16846119099) (lf 46732801122309)) (node (lf 103914654638229) (lf 16040714439) (lf 3162411) (lf 103914654638229)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 3408231) (lf 8707709976289488437388))) (node (node (lf 79174032212100) (lf 68723839311917) (lf 1613989) (lf 79174032212100)) (node (lf 7822122132367603810436) (lf 13758931077) (lf 1720444884832075870) (lf 7822122132367603810436)) (node (lf 88521223381137) (lf 14027432081) (lf 3375425) (lf 88521223381137)) (node (lf 8781505959783715618958) (lf 68725987057693) (lf 3441021) (lf 8781505959783715618958))) (node (node (lf 96216999387271) (lf 139101174472877) (lf 8523735119) (lf 96216999387271)) (node (lf 14429642887) (lf 180325276221448) (lf 3293443) (lf 14429642887)) (node (lf 12148121765) (lf 1531274456545771540) (lf 3162443) (lf 12148121765)) (node (lf 1466419) (lf 139103322218701) (lf 1572928) (lf 1466419)))) (node (node (node (lf 13221666949) (lf 104465954128022) (lf 69825364418639) (lf 13221666949)) (node (lf 29139004465171) (lf 12953575599) (lf 137454121795762) (lf 29139004465171)) (node (lf 3959660571) (lf 1695823) (lf 3391773) (lf 3959660571)) (node (lf 1417261) (lf 999917878962077846) (lf 3178845) (lf 1417261))) (node (node (lf 1677795335) (lf 16845856923) (lf 1585320401457348688) (lf 1677795335)) (node (lf 117108257235091) (lf 7121298999747529801888) (lf 1711436586065690684) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 1712209) (lf 3326251) (lf 6936696433977169445004)) (node (lf 3288719375) (lf 16846119067) (lf 3539303) (lf 3288719375))) (node (node (lf 42333143965709) (lf 68723570810909) (lf 196819158614054) (lf 42333143965709)) (node (lf 47830433718291) (lf 5839118407) (lf 14093884496544365527102) (lf 47830433718291)) (node (lf 123705863938193) (lf 5839167571) (lf 3506497) (lf 123705863938193)) (node (lf 4362477613) (lf 105180088500219139439820828) (lf 3383707) (lf 4362477613))) (node (node (lf 10035389073414974177288) (lf 139100905971869) (lf 16040714415) (lf 10035389073414974177288)) (node (lf 153933305790484) (lf 1695949) (lf 3449251) (lf 153933305790484)) (node (lf 1368103) (lf 990910679573217476) (lf 3342667) (lf 1368103)) (node (lf 12550840499) (lf 121510330736797) (lf 139652339056726) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16b2303c2e30715 0x10f4304c5130b9a 0x18360fe821e8c17 0xe32307c4a309b5) (w 0x6bc09f461186be 0x12241ba4613835a 0xa8c0ce4615897a 0x122426d429d853a)) (q (w 0x14142c983908c2f 0x104c30cc1030a1e 0x187620983908c37 0x174a30fc5df0b25) (w 0x188e2d586218baa 0x12bc312c4630995 0x51411d81268c4f 0x187c28746298282))) (q (q (w 0xe02316c38d0c57 0x12b4265462f892a 0x18ce1af83768c63 0x174431ac5df0bb9) (w 0x108426084db0c6f 0x29c10546398946 0x18f624882510c77 0x133a28fc5d50a3d)) (q (w 0x177c2c3463f895a 0x17542ac46418b26 0x1916139863e8c87 0x1774323c5df0b51) (w 0x1622325c4410c93 0x193e2d5864d8baa 0x16ba323c6470b25 0x19462af85af8b62)))) (q (q (q (w 0x190c2a346538882 0x195e2e6858a8cab 0x133232cc64f0875 0x177c2ab465b895a) (w 0x17d406585f88cbb 0x198623184d28cbf 0x148a331c4970999 0x169c2be45238a02)) (q (w 0x19960ca82fd0a7a 0x14fe0ca84fb0a7d 0x133a333c3690701 0x12c40ce466984fe) (w 0x19b620083808cd7 0x134a337c5d50a8d 0x100e201867188d2 0x163c339c5b10a95))) (q (q (w 0x19de13f82148ceb 0x1772152c2a50339 0x197615985dd8cba 0x163a33cc6550569) (w 0x177c2da467b8b62 0x19f625484da8b6b 0x111a33fc49d0441 0x12441bc468187ee)) (q (w 0x14f629e81948d07 0x19da342c3370901 0x18dc25f467783fa 0x73c0e482be8c6f) (w 0x190e32185d28d0f 0x17342ad4689855e 0x1244105468b8a5e 0x165e2e685968d1b))))) (q (q (q (q (w 0xa54159468f8bc6 0x15be2e6856e8d23 0x1a5617a86938b5a 0x12b427146978882) (w 0x1a6e2e584f08d33 0x67234ec0010a72 0x1734297469f84fa 0x1a7e135869e8a5f)) (q (w 0xbf4000869b0af1 0x188e31184c08d37 0x10441c546a18886 0x16242ea856c8d47) (w 0x1a960bb82128adb 0x9b613682810339 0x136a353c1d100f5 0x106422086a98c92))) (q (q (w 0x13ec27c46ab852a 0x13ee2d8859a89f3 0x164c28285a90879 0xf4405a83768a0b) (w 0x166e25184c08b27 0xaba356c29b0585 0x1302357c43d0ca2 0x195415746b18d12)) (q (w 0x188c21e46558416 0x12d625a819c8c47 0xad4321c643097d 0x38c30d46b384a6) (w 0x15ce2d885728c37 0x175a28cc5030a31 0x12241bb46578cae 0x14042eb858f0982)))) (q (q (q (w 0x14062a4854b09fe 0x13c627984f10001 0x124427f858b06ed 0x1404260820b0bae) (w 0x13fe288810489e7 0xd7c1bb86410d45 0x73c0e482c08a93 0x83424883768b1f)) (q (w 0x182e30581048baf 0x40a35ac4190879 0x94c27946b78096 0x170423046b9815e) (w 0x1aee17e857709de 0x14d235ec1fd0425 0x1afe0c785358a06 0x652281c5030a99))) (q (q (w 0x1404105454d8d3a 0x2bc34ec48b0a03 0x65235cc6b904a6 0x14417945398a72) (w 0x15e62bc82fc8d83 0x1302131c2630339 0x174c1ba86c38912 0x1442362c4fd0b12)) (q (w 0x852363c5470baa 0x2bc10646c9835a 0x15c62e48570841b 0x1342365c56d06f1) (w 0x182422146cd88e2 0x122c26d46cf820a 0x1b4e32685108da3 0x236ac3cd06e9)))))) (q (q (q (q (q (w 0x14c2276c4ef09da 0x14c628a84ef8b92 0x3fa36bc3d10879 0x1b4c1bb46d98da6) (w 0x1b7616583748db7 0x156c289c5cd0a25 0x1b8610082408dbf 0x141620885050d45)) (q (w 0x3fa371c4ad09c9 0x11c08246e581c6 0x1ba614a82ae8dcf 0x4122ffc4130bfd) (w 0x19404446eb8156 0x1bbe20984408ddb 0x1bc6105848b0981 0x13f627e85470ba6))) (q (q (w 0x151e28b86730415 0x174e1c886470881 0x19ce2ec854b0de1 0x1402378c6510885) (w 0x188a280c25f016a 0xda41cd46f384be 0x8fc11e849e8deb 0x8ee11d8284847b)) (q (w 0x98a11fc1e30569 0x5ec10b426384de 0x1be61b483828def 0x136a280c3db0a01) (w 0x63a37dc421052a 0x121c26f46fd80a2 0x10841c844df88b6 0x123422d46ff85c6)))) (q (q (q (w 0x18ca381c38f0e03 0x126c22c470587b6 0x1c261ed83768e0f 0x1c2e08f81210cc9) (w 0x222b6c56d05ed 0x10ac273470d81ea 0x9d40ce470f8542 0x1b6c07e471184ca)) (q (w 0xdc01c822081fb 0x24c00e80088db7 0x1c4e0fe82150d7a 0x1c5623b84790cc9) (w 0xe3a38bc48d08bd 0xd7c17186330c82 0x1c660f482c68c83 0xb1c164829f0e21))) (q (q (w 0x67438886ac8e37 0x1ab638d81ef03d2 0x113a2ddc5c90b75 0x153238dc34d0852) (w 0x47c08e807100e6 0xe0a08ec15102aa 0x54089471d88ae 0x7241634015822e)) (q (w 0xa7c0f7819c8e3f 0x1c8616182c90536 0x872391c29b0339 0xe8c37a47258542) (w 0x1ca623184cc8e4f 0x1cae1b480cb0705 0x116227cc4f90001 0x7a4131472d8356))))) (q (q (q (q (w 0xa7c38f821c8e5f 0xb1c14f82628e3f 0x8e415447318592 0xe2c0a3812c8553) (w 0x17542e685950a42 0x18e20a3c5890b16 0xa9c1524521852a 0x16260cd8286854b)) (q (w 0xa9c27281d30439 0x73c110458b895a 0x13720e7c1fd0c1a 0x73c0ce47338bba) (w 0x73c15447358962 0x1b2410b42a98c1a 0x1b2e36582f28d93 0x1cde12c83db0a41))) (q (q (w 0xac42b0c5630ac1 0x7260e482228e73 0xe3239dc2a50c19 0x1cf621086fb0d1e) (w 0xaa410a473f8946 0xa8430642a983fa 0x7f42c5869e8e83 0x16e62e685b88b17)) (q (w 0x12d22e6c3f30701 0x99c0ce4743839a 0x2d4384474584ee 0x65c0cd82888e8f) (w 0x1d140e686e28513 0xa7c0e482c6839b 0x149e2b185268393 0x136231bc6370c1d)))) (q (q (q (w 0x128c37d47498946 0x139c23e84b48e97 0xa5432e44b589d2 0x1cbc390474d8e96) (w 0x124c22c472f8e62 0x1a9a3a7c4cb0e63 0x89c3a046a78062 0x1cae1d2872a8e83)) (q (w 0x1bca37fc0e30dfd 0x13dc00046f387ae 0x627a800089ef 0x65227ac5370329) (w 0x15040e341958a76 0x14de2a78236838f 0xbf211bc551046d 0x15ec17e453b8aee))) (q (q (w 0x153e2be82fc8a83 0xcba17ec57f05f9 0x177c292432f8b02 0x14de2ef85368a4b) (w 0x142211bc5d5046d 0x172419745098b92 0x145e2d88516865f 0x13d2285c5630a15)) (q (w 0x173c29d44f58b9e 0x14a62e585288a77 0x22a8c5cb0acd 0x171c0ca40018b8e) (w 0x15062e38540832b 0x13da2b1c5a70b45 0x169c2a744f78b4e 0x14762aa851c8a9f))))))) (q (q (q (q (q (q (w 0x15320e6c2b90399 0x5cc15cc1fb03f2 0x222aac20f0416 0x19022b3c0ef01d6) (w 0x2d412f8747028e 0x51e1ed82e306be 0x13c22bbc2a5043d 0xe341c8836705ca)) (q (w 0x15f61a684468af7 0x6a43a1457f885a 0x73415182c68b03 0x19e410441cd8e8a) (w 0x79c0f687228b47 0xb1a2d3c2c90586 0x1d140f385b1853e 0x73416145c78b4e))) (q (q (w 0xd8c1b0869a839b 0x172e369837a8b93 0x1a0c10545cf820a 0x19aa2eac66f0c9a) (w 0x177e26984cf0356 0x1532279c69d09e5 0x139a2a6c183030a 0x79c0ce4641895a)) (q (w 0x102c33e41e783da 0x19ae24a839c83db 0x10f233cc0a50209 0x1024271467d881a) (w 0x79c2f5468388ea 0x7b4324843c8d3b 0x10f2324c3c30816 0x1c8e1e186d38816)))) (q (q (q (w 0x3fa3a1c3c30cf9 0x1af23a8c09d01ba 0x185c1bb4753844e 0x16ac2d4864d0c6a) (w 0x10bc1824755887a 0x1b8c320833b0eaf 0x1d6e25884ce8eb3 0x65613081950aa5)) (q (w 0x133a130c3c70da5 0xfac18245538632 0x196c26783190da7 0x26427b4319895a) (w 0x1d7e03280828ebb 0x136a3b0c227043d 0x3840814763852e 0x1440814765807a))) (q (q (w 0x1da631a850e8ecf 0x1dae2f4852702a1 0x1c32253c4a70981 0x70426c470d81ee) (w 0x14ec2c1476d837a 0x7f411382148b07 0xb0413784b48edf 0x13123b8c2270542)) (q (w 0x92425341a18342 0x11405681048ee7 0xca4195845a8eeb 0x1dde139876e8653) (w 0x1af23bcc3410af1 0xf8a3bdc22704e6 0x13c42d0809d0132 0x136a3bec5790a82))))) (q (q (q (q (w 0xe123bfc28f0956 0x14417a478186d2 0x110419284d68f07 0x7f43b04785882a) (w 0x1e1e02881048ec3 0x1e26124828d055d 0x6420d0c1a30341 0x1e123c5c1050a62)) (q (w 0x3441c2478d890e 0xa44159478f86d2 0x1e4e25584d88f23 0xe0e1c183170809) (w 0x196a202c47b0d31 0x1824081479588d6 0x76c0ef853c8f2f 0x1dc40f784b48f33))) (q (q (w 0xa7c16047718542 0x1a4c17b479b844e 0x1c341cd46938882 0x1e7e2b082ae8f3b) (w 0x110a3d0c3690741 0x1dfc33247a38d2a 0x144c2ad82ae8eff 0x1e9e36f81048f4b)) (q (w 0xaca3d4c63509b9 0xa7425a47338e66 0x9c4068876e8f57 0x1ebe31a84da8f5b) (w 0x1332344c6890b35 0x11ac26647b18962 0x13c23d9c19d0d3e 0x1d963b287510eea)))) (q (q (q (w 0x188a3dac181031d 0x1ac23dbc4190946 0xaba358c3d704b2 0x102c2a746438c86) (w 0x1a2c15647b9882a 0x1ea63d485a88f77 0x40a3dec6510879 0x1efe0c785318a62)) (q (w 0x10f23e0c51301f5 0xf5c21e47c3879e 0x7bc0f4819c8f8b 0x35e09c80d68f8f) (w 0x41409cc6090881 0x193e32783768c13 0x154c32d47c9887a 0x1f2e28c85be8aa7))) (q (q (w 0x13923e6c4a309ad 0xff431847cf88fa 0xa54399463188d2 0xdf410c47d18832) (w 0xca6194844086fb 0x1f4e192832108b5 0x4c04443298652 0x105c22047d58116)) (q (w 0x1f6621783988faf 0x11023edc253097d 0x4c03747dd8692 0x732037c0890116) (w 0x1f1c2d841cd8542 0x16c639082670e8a 0xe323efc02f05d5 0xe6a323c43d0c8e)))))) (q (q (q (q (q (w 0x128c37947e181e6 0x11c426946f38832 0xe40e981888fc7 0x3cc33f839c8fcb) (w 0x1fa619a82ea8fcf 0x1fae31184890c8d 0xe3238bc7170c0d 0x34c37b47ed8c3e)) (q (w 0x1fc61b4839c8fdf 0x1aac2d484890fd9 0xd40c447ed8882 0x1aa6354843c8fe7) (w 0x1bda0d5c1ab0581 0x9bc35240cd819a 0x187c2da870284df 0x15ae2b582f48d4b))) (q (q (w 0x1842381c3f309a5 0x5a42e347f58812 0x6860d082b48b8f 0xedc1bb47f784ae) (w 0x7c1c043b78766 0x172c07f47f986fe 0x1b5e20886d68b97 0x13a23fdc6750415)) (q (w 0x104c32347fd88fa 0x20061ac844c8fff 0x200e12c83db0d11 0x13a2402c4ad0c49) (w 0x82a403c47b085a 0x10042684809816a 0x12b413b84cc9017 0xd3c227480d88e2)))) (q (q (q (w 0xe6c19a839c901f 0xe0e1c18380866b 0x1132408c1e30565 0xfc41c3481382c2) (w 0xe6401b839a902b 0xba6174839e902f 0x19b240cc0350739 0x19b61b483a5018e)) (q (w 0xe0240dc42b088d 0x118c3d8481d86da 0x20860e58484903f 0xde2174c0f105d1) (w 0x125426547fb8ff6 0x20960b3844e9047 0x1372413c36f102d 0x19c04648298c96))) (q (q (w 0x20b613f86609057 0x20be256827f0e51 0x199a1ccc2eb0731 0x1c3a333c0cb074a) (w 0x10841c54831895a 0x20d615082229067 0x85a41bc3f306fd 0xbc3f342178196)) (q (w 0xc0421947e7805a 0x6ae0d5865a8603 0xaba202c42d0809 0x2dc27c443384a6) (w 0xf3c36248398146 0x20ee15286e28d8b 0x132c0d982390339 0xae4105483d899e))))) (q (q (q (q (w 0x1f661b787d88573 0x20fe07983a7073d 0xa160cb819b0509 0x21061eb82590c45) (w 0x186a3d2c7a501fd 0x20fa30dc05105c6 0x594045483f8856 0x12c082408b86b2)) (q (w 0x21163f381169087 0x211e251841109ad 0x110a424c3cf0c65 0x80410e484b8692) (w 0x213e0718102909b 0x1d12428c4950709 0xccc228485388fa 0x215e18583e290ab))) (q (q (w 0x1a8a42cc2430cc1 0x1a8e3c283210912 0x113a3c2c67506ed 0x173242dc16506b2) (w 0x44a2e6c3690746 0xfac31341138456 0x154e25685528c4f 0x1fb2397c2270e5d)) (q (w 0x1c06b47ed8822 0xf3417e40d78006 0x2943ae485d8786 0x20b61fd882c8ebb) (w 0x217e0c2803d0319 0x90c1bb8675041d 0x19d626584cd0782 0xb8c1b380df071d)))) (q (q (q (w 0x3fc315861090c3 0x130432b870890c7 0x116a32bc48b0922 0x9f4269486585c6) (w 0x37c1c6486788d6 0x21a6171838e871b 0x17fa435c36f0741 0x215422545ff8832)) (q (w 0x21b621583a090ab 0x21be1a983f90899 0xe12438c2570981 0xc2c21e48738932) (w 0xd0433248758882 0x17b41d285fc90ef 0x2ec061800890f3 0x106436886548177))) (q (q (w 0x15042d0487b852a 0x13e243fc85710fb 0x27c0a88153004a 0x54a440c0b10256) (w 0x48c012c151004a 0x220442b80a31072 0xbf429d851d0b3e 0x10f42208875064a)) (q (w 0x157c2d785570a4a 0x7b430784dd055e 0xa5420c84db0956 0xbb422f415190f6) (w 0x5443cf85e890af 0x5741624151852a 0x1b8e42986e28f3f 0x87a0e7c229039d)))))))) (q (q (q (q (q (q (q (w 0x127624e80f30456 0xf7a37ac0f30de9 0x218a1efc53b0b3e 0x66c141459f81c6) (w 0x384278419b832e 0x32411486f690a7 0x2026128880890f7 0x902440c2cd0d35)) (q (w 0x462120c4930936 0x1c52441c1170126 0x221626c860f083a 0x402443c0af0201) (w 0x1fcc10f48898a32 0x7c16d47f3843a 0x3b405f81149117 0xfcc1b487f8822b))) (q (q (w 0x914127853e911b 0x18d430b8606911f 0x153230bc5570c3e 0x822448c1f903f6) (w 0x95c332489382e6 0x1c5e1718716912b 0x1892427c051109d 0x38c30c489787e6)) (q (w 0x226e02881909133 0x1f7e1ce87df0221 0x1c5a40cc0391031 0xbaa38bc61f0b6a) (w 0x81c15a489d8072 0x227e1298150840f 0x83a450c61f10d1 0x123443248a382de)))) (q (q (q (w 0x178c2cb85b90c0e 0x17522dcc411108e 0x1ef415a4847815e 0x229602981168f7b) (w 0x1a2e15a868b0321 0x5f2019c03305d5 0x11dc26b48a7803a 0x13d42e048a9882a)) (q (w 0x17062a6845e89eb 0xd2a455c7990569 0xc3c22145838b06 0x1e4a456c34505ee) (w 0x1d9429c4793851e 0x37c07284f8915f 0x22ce1e684429163 0x22d6149828f0a79))) (q (q (w 0x117245bc3590909 0x2dc278445d890e 0x15042d083e0890f 0xbee17d83e08a83) (w 0xf8606282290ced 0x1a6a2d0c2290441 0x20d233bc2cf05be 0xa8410f469b8456)) (q (w 0xa7c0ce48358456 0x22ee10f88b98536 0x14e22d0c1fd0b41 0x25c3bb48bd83ba) (w 0x5c4127820e917f 0x1d8e25587629183 0x136a461c1a30321 0x15e2119c4ab0466))))) (q (q (q (q (w 0x22f2462c3d90792 0xa4429c41e183c2 0xbe417d48bd851a 0xbee1e0880485f3) (w 0x198412188a30e9d 0xb9433b48a388c6 0xa843204677859a 0xe3e074838e918f)) (q (w 0x23260b8825b041d 0xbca465c2a109cd 0xe3a466c2e50082 0x6940ba438f85ca) (w 0x233e15082be82eb 0x822468c2530989 0x93c29e48d38916 0x234c26048d5848a))) (q (q (w 0x20f6153883c91a7 0xc8417e48d789ce 0x110439188751162 0x2202391c411015a) (w 0x2b427c4881859e 0xd3422648b1813a 0x2dc27888c491b3 0x236e1bc83750146)) (q (w 0x1ab246ec7c70589 0x2a42f648df82c2 0x1c8c1c548e18be2 0xd7c27d85af0c22) (w 0x238e2b3873a8e47 0x7f436488bb0551 0x1b5c1e8864e91cb 0xfa4182464f86be)))) (q (q (q (w 0xd3c1aa830491cf 0x1b6636c8708869f 0x1212384c35908a1 0x11c40ce48e988fe) (w 0x1b7632686dc91d7 0x143a444c8890b39 0xfe447348ed9142 0x109c216830491cf)) (q (w 0xa2c39c857491df 0x1b6c004473985ea 0x193e05a864e91e3 0x236a27ac4f508c1) (w 0x165c1c582df0cee 0x17842f183c90c9a 0x108429080e701d2 0x121233bc73f0e96))) (q (q (w 0x236e23d873f88ce 0x22f2479c89f0c09 0xd2432c48f589e2 0x58c2f885eb0b26) (w 0xd4c228465982b2 0x38c210886291ef 0xaba47cc60510c7 0x7143bf47a78f4e)) (q (w 0x179c0aa84dd064e 0xc2c2ce84fb0a4e 0xd7c3f687ff0c22 0xc9e14a86490822) (w 0x18461f383f70609 0xc9e0a8824f064d 0x48c2ab852502a5 0x2d43c288088fdb)))))) (q (q (q (q (q (w 0x1e161e083fb0be2 0x102421088c70c09 0x23ee0e585de918f 0x1902406c80d0539) (w 0x190625684e50676 0x22e2444c88910d1 0x163c3f948fd82ee 0x38c44447f3843a)) (q (w 0x23fe36381009113 0x19640ac83d10be1 0x8ac0b385b08cb3 0x240e40f87c69203) (w 0x59c30084110cb1 0x2416115872106be 0x59c30084130cb1 0x2034161465986be))) (q (q (w 0x196448286050456 0x23f4109480d8bda 0x1ca43e384970582 0x20342fa822d103e) (w 0x22e438c422d8bda 0x1d142fa86590456 0x17b4116827704e6 0x1966363820e845b)) (q (w 0x218a363c3c11145 0x1c6611685f5015e 0x22e416081d90f15 0x89c028827302ee) (w 0x8b445f877b02de 0x14444447198e32 0x1e2e2fa80af06be 0x1c4a371c2a10dc5)))) (q (q (q (w 0x1ddc3a081cd01ae 0x1e2c3228273044e 0x8b407c83730c0a 0x1fb206bc5f70e32) (w 0x146c3e88691038a 0x13dc00087990a7a 0x93c122864901d2 0x104414a8151064e)) (q (w 0x605180b70c9e 0x9b4140847d1075 0x8b62ee86d0838b 0x714193c1510c09) (w 0x135c14787148a37 0xfec31f44d789b6 0x181400085488c8b 0x35c330865b0782))) (q (q (w 0x6171860108c6 0x19342c9851b0be1 0xd7c20986070b2a 0x4121860101ae) (w 0x11e443240018bea 0x116416588cd0aaa 0x15c4464820f02de 0x161c2c685030b6a)) (q (w 0x2d412883770b22 0xfec302848f0be2 0x196c24983c10f0a 0x35c1af87290cc2) (w 0x107c2a0451b88c6 0x19ec1c58633076e 0x228c2a2854b0c3e 0x12ec1af82cb059a))))) (q (q (q (q (w 0x23042aa441f886e 0x1b2c2c880410a06 0x35c1af841f06f2 0x1400c8628883f) (w 0x12bc231874f02fa 0x20ca2a0c3fb0c4a 0xbe41a5454585c6 0x13c18585850b4a)) (q (w 0x233417982ef1072 0x1664326857106ea 0x150416585450b2a 0x25c05785ed02b6) (w 0x6e430282e3083e 0xfec140826d100a 0x10dc25d835f0252 0x17d4000851b0486))) (q (q (w 0x16d417185c08373 0x19d42c3817102e6 0xddc24781fb03f2 0xd7c1e087850992) (w 0xa0628d846301ae 0x117c36580490a99 0x16dc24781fb03f2 0xb2c2ea87fb05c6)) (q (w 0xa0c0cf81ad0e9e 0xd7c14086250962 0x90c23180d70556 0x17d42f880b50a36) (w 0x23aa000c0010372 0xf408140498962 0x133c02484d2807b 0x8e4141404984da)))) (q (q (q (w 0x7ee14a84dc8373 0x822024c3fb0091 0x8b432a426d82e2 0xa061de8126845b) (w 0x1bd2141c42f10d5 0x7f443d42f9874a 0xdd61d1888c8697 0x195a08ac3a50229)) (q (w 0x8ac0e643bd87b6 0x107e07187fe839b 0x17b222fc35f0f91 0x125c112448f91f2) (w 0x146e1e086608993 0x1ca410981770e69 0x73c34f454183fa 0x8a41a585670a82))) (q (q (w 0x17b2247c001091e 0x5dc39d45418b3e 0xd2c2c585670426 0x40fe85410452) (w 0x1a7c3ca4213891e 0x102427382a7054a 0x123c25680010426 0xa9e11585b08427)) (q (w 0x652116c22d055d 0xabc0ed81df0466 0x157c2f382950566 0x17b405780a90e46) (w 0x35c20882130976 0x1d8c3cc82b08467 0x18d401384f7052a 0x16a428286470ac2))))))) (q (q (q (q (q (q (w 0x1b5c1e882430b66 0x17c410a80b30142 0xd7c11483e103fa 0x35c2088213012e) (w 0x180430282330002 0x84c41788e0804f 0x238a050c0270002 0x8a40fe834b0d92)) (q (w 0x8ce02a81108167 0x84c04b80b30141 0x1cf2013c0270002 0x1914250860501c6) (w 0x35c2fa827f0cd2 0x17b447080af07f6 0x286013821306be 0x11ec24281cb09d1))) (q (q (w 0x184434f842d069a 0x123e23188050cb6 0x764308834d0909 0x90c39a82ad0c4a) (w 0xd2c36482150ace 0x11d4231822903fa 0x15842dd85e709be 0x181c2ce859909f6)) (q (w 0x1814210829505c6 0x84c04b835f091e 0x35c00080a1004e 0x9e24d821e8003) (w 0x28634f875b0339 0xd9c06f862d01fd 0x37e150864081af 0x110200ec01d070d)))) (q (q (q (w 0x33c0a242138d46 0x23ec164421f80c2 0xff418242c98586 0x72c0ce43eb87d6) (w 0xff614a822c8397 0x14f209ac1350105 0x14f2123c24704aa 0x89212dc24b04b6)) (q (w 0x7e4105448f8402 0x13ee32083ea89bf 0x642282c15f1001 0xb4c182454183c6) (w 0xfc17286188a8b 0xb260b082c885cb 0xb9201ec0e50079 0x9e416440e581ca))) (q (q (w 0x81e10381908593 0xad4157828f0f31 0x100e0e2840285cb 0x81e2b08535040d) (w 0x2e209cc1390205 0x15ea05cc4ed0a1a 0x1de2286c4f101d2 0x152643a844104c2)) (q (w 0xc1200dc01b0c51 0x114442a862706a6 0x3fa2a5c3a907e6 0x12341c545478a8e) (w 0xdf61be84588aab 0x12122c2c04d0bd5 0xccc235c46b0352 0x163623783048b17))))) (q (q (q (q (w 0x12122ccc6590209 0x167e1a688d90676 0x169622c88a70709 0x99c3a287c711d1) (w 0x20ec2c5869884cf 0x24c06a458b88f6 0x163441188368127 0x2822c6c3f30a8a)) (q (w 0x108444c40a190ce 0xd141a082fc8b6f 0xa9e0b182a68b77 0x153a2e0c54f0f31) (w 0xf5422146278682 0x76c1594629868a 0x150602785408c5b 0x1ba316c2930c59))) (q (q (w 0xe12320c0890362 0x672322c74f0422 0x8ac16341eb83d6 0x39c286464782c6) (w 0x21f41f1450d8af6 0x193e02286788af7 0x84a022c0450dd5 0xad2109c6350c3e)) (q (w 0x159212ac25503be 0xf543be44ed89da 0xa6426e4565878e 0xbbc00682d08caf) (w 0x26c27c400d85ea 0xbec21e46598156 0x196e17186c085f7 0x1bec21084890c0d)))) (q (q (q (w 0x85a334c6350c3e 0xb2c3a742178452 0x19e63ae82468ceb 0xe3233dc251055d) (w 0xa6c370436786ce 0x1d7437384f6871b 0x1b0614786648d47 0x1ca21c9c3930cfd)) (q (w 0x1584374467f895a 0x1b2e3ed82530bb6 0xdda368c54506fd 0xf2c05c46d78d1a) (w 0x2e62788579118a 0x1182370c0f30449 0xc8c2aa46e78622 0xf9c31245558fa6))) (q (q (w 0xe411243e7895e 0x1bd621388ca8073 0x9cc0bb88b90585 0x17e237dc77b044e) (w 0x167c2a24719912e 0x131c38f85a5057a 0x124c1f382770e8a 0x12541f986fb092e)) (q (w 0x1c642fc83f30cc2 0x167e1718618898f 0x38c0b485eb009a 0x131e26388c70bda) (w 0x5dc45c89030581 0x1696113877b04e6 0xdd43ce84290b19 0xf9c2fe83690746)))))) (q (q (q (q (q (w 0x1212263c4c70bf2 0x1ec40f3458d866e 0x42fe41e7857a 0x22e237dc4c7057b) (w 0x1c6614f87450fc6 0x11642fa816f0bad 0x11c426684930b4a 0x1c641e085cf0596)) (q (w 0x414288866f0c9a 0x22e4263804911c2 0x126025829f0e8a 0x220433281dd0f69) (w 0xd84105824b059a 0x23241bb849106c6 0x1454337864d09de 0xc7c08285cf0a22))) (q (q (w 0xf041fd86110be2 0x82a2ebc0af0096 0x1c66057866f10b2 0xde438fc2cb1145) (w 0x193433787190922 0x89c2fa85d7015e 0x17d405784ff098e 0x17ac02584c7044e)) (q (w 0x177c2c7821c89ff 0x133e26782c1092e 0x19bc263871f0ba9 0x12e02581050a22) (w 0x12c2c7c2730be9 0xb2447084cf0486 0x17d2024c049098e 0x13fc02485d70b4a)))) (q (q (q (w 0x1212024c5eb098e 0x1d1415b84c903a6 0x11bc26981e70996 0x11442148397060a) (w 0xf9c1a78169089a 0x12e37d80490b8e 0x96c0c0876d031d 0xd842e4820b0a9e)) (q (w 0x13bc1bb84910912 0xb34337864d0c6a 0x14442878515059e 0x14405781050b9e) (w 0xfec30885f1063e 0x89c2fa804b0782 0x181426380490b8e 0x24042f686fb1062))) (q (q (w 0x12e214880e8093 0x6060ef82570d15 0x9b20f3c22b11bd 0xf1417e420b84ba) (w 0x80c07a809484b7 0x1ebc2ab409586e2 0xade128815084db 0xb2620983d70d5d)) (q (w 0x78c02787bb0321 0x131e10087c688df 0x187c35286830721 0x133e38882c28993) (w 0x106e1b2841b0c0d 0x19bc30f863d10d1 0x29c07f85110a1e 0xbe43f4839c81ff))))) (q (q (q (q (w 0x13fe1d2836901e6 0xe82243c0a3090d 0x125423d85a585d6 0xbaa2e3c4e709d2) (w 0x105c21c45d58662 0x177e1fa83868baf 0x112a31ec42b0e4d 0x13da341c42507ca)) (q (w 0x221a04ec09d015a 0xe8c1bf468b80a2 0xb1c2c082c286ff 0x69c39642c389d2) (w 0x16061d485de834f 0x89c3a080350e49 0x3bc00445df83fa 0x1c6606582148df7))) (q (q (w 0x1c7e337862111a5 0x110a298c5310321 0x4e2391c34507a6 0x8400e413980a2) (w 0x8638f85aa803b 0x1bc61a486f1047d 0x1c9620783410ba5 0x1cb645d82010339)) (q (w 0xcde19b833b073d 0x49a19dc3f111ed 0x1e62093c1450776 0x17fc21e43bb8eba) (w 0x50411d81448bff 0xb4618482d08477 0x2112184c2590569 0xb2c36347358456)))) (q (q (q (w 0xe021bcc37906ee 0x31c2c046c787da 0x2a428b87868b03 0x184e309817c8153) (w 0x153c33287990f21 0x110c3a183450682 0x157c2d987730fee 0x144428b85190c42)) (q (w 0x21c4230473d879e 0xd042bc84a5097a 0x18842e183cf068a 0x1fdc45e82b288c3) (w 0x118422185b30ac2 0xf3c31087730f32 0x110c3a185ba88c3 0x13dc27c84610b56))) (q (q (w 0x1d443ba876701c2 0x11861e7873d0eca 0x1ea2ddc2d31029 0xa5434441d583aa) (w 0x1c260b287088b87 0x35239ec1e30e99 0x102431140d58006 0x117e1e7845e8e9b)) (q (w 0x107e1af83cf083d 0xb023a7c7110589 0xefc25c42c1898e 0xa0a11ec23d093e) (w 0xa6c24743bf85ba 0x7a43a289028537 0x1f6441382ea891f 0x75619e81d4893f))))))))) (q (q (q (q (q (q (q (q (w 0xfe023803f09e1 0xcf617382e11101 0x10c03f800f0209 0x362a8800c801f) (w 0xc02021c41903f5 0x7cc3cf41fb85fe 0x11ec21886988603 0x131e16686d48973)) (q (w 0x154610180f50441 0x199234cc1f3116d 0x1c06a440d881a 0xbd416882f281ab) (w 0xbce16c878085a3 0xacc15a82911129 0x12b446b46d58f12 0x1d6e0af84488e8b))) (q (q (w 0x164a3aec3410fad 0x16cc28180b50d1a 0x13aa346c5ab0c9a 0x21e41c04395872a) (w 0xc86190855489d7 0x72a109c4110425 0xc720e5c2390352 0x23d2031c2d500c6)) (q (w 0x214a11cc0dd01c2 0x1442db42d581ba 0x5dc13e82188aab 0x98c0bb875284fb) (w 0x15dc15442639172 0x233a154c1fd0d92 0x2d41de45b78456 0xaf42fc43bd8a02)))) (q (q (q (w 0xc260f18308857b 0x13140de830d0cc9 0x1fdc3b982b5055e 0x12e0b4804a8a03) (w 0x13c2364c0a70209 0x21da01ec64f007a 0x21d421e8441078a 0x183c0e187cc8eeb)) (q (w 0xf941f883048387 0x1bd625986f48eef 0x1cd2131c29f04c5 0x97c1de40ef81de) (w 0x1c9616f8724877b 0x21fa269c64509a5 0x964164430b8616 0x191619a87de8593))) (q (q (w 0xe3200dc01f0035 0x49625b8711024a 0x21321c6c2a50969 0x65c2c444b5854a) (w 0x12941d984c0896f 0x1d2c2ee86e88767 0x17761a288b28b13 0x1ac236c46d0639)) (q (w 0x1c07a85a48e6b 0x18ee12f863a8b4b 0x118c3bcc7310e51 0x1df621588168ef7) (w 0x15f23c2c0c11039 0x9b4374457d8852 0x113a3c5c29504db 0x1a2a3c8c44b062a))))) (q (q (q (q (w 0x18ae1af88690c56 0x84a276c4ed05a1 0x84e28785190b66 0x23c23cfc5190ec9) (w 0x1ebe0fe80c9017a 0xddc1b083631101 0x10043c747b186f6 0x6ae13b81aa8f1f)) (q (w 0x182a1cac7e50729 0x102444c460b80a2 0x1eee165865a8f6b 0x1aa20f5c1f103d5) (w 0x22ba354c2950832 0x38445847c98c5a 0x15e401f81050206 0x11023a8c75105fa))) (q (q (w 0x1d743a844418682 0x8ca3a8c7430bba 0x38c1c840c38186 0x10e418684bc8467) (w 0x125c1ca430d87a6 0x20d434d83a10fc2 0xe4615080f3093a 0x1d6a023c04705ed)) (q (w 0xce401942f787ea 0xce621688d88067 0x17ea1cac3a30d05 0x8a4154443987a2) (w 0x17ee2188756893b 0x1a8210bc1fd042d 0x193412f85930912 0x1a0e1e784430b56)))) (q (q (q (w 0x18da350c3cf06ed 0x10643aa46378946 0x1d6e208845e8eaf 0xe32113c2270be9) (w 0xb043f947d38856 0xb401582228583 0x1dc63b885f48057 0x49e13a8127027d)) (q (w 0xb1a3ebc8190d35 0x1eb42fa47d98542 0x1ece3d985f48f5b 0x1de0c3807703ad) (w 0x17ba0ebc2990cc9 0x1b2a2f7c3cf07ae 0x235417246cb8946 0x8421e42e58c5a))) (q (q (w 0x1f6e05788488043 0x14fa1b3c3670079 0x1edc30147df84ae 0x1dd2139c24304e6) (w 0x1e2415a81df03b6 0x194c34847e58826 0xa840d546538832 0x1fa620c860a8357)) (q (w 0x223a8c5af0ea1 0x30e08880c300a6 0x145c310855f0341 0x1a0a088c2570a22) (w 0xdac36341a18692 0x1b1e3d4843c84af 0xfa3d4c64d0f61 0x40a3f6c1030136)))))) (q (q (q (q (q (w 0x23fc31d4103807e 0x128c359463b814e 0x113c0ad84068d67 0x101e18182ff088e) (w 0x180a223c3f50f09 0x1f52227c0010e0a 0x9c42fa470583d6 0x1be616c86f884e3)) (q (w 0x1e160ae81f31055 0x14023eac0cf05e5 0x3442fa45018766 0x47e08f853681a3) (w 0x139229bc3530d01 0x6e2340c47d1042 0x6e625684e508d6 0x110201fc03f0dd5))) (q (q (w 0xb4c1c3440f881e 0x3142fa438787fe 0x13ce12984f2818b 0x127e181842f093d) (w 0x129625283c50c45 0x1952263c64d098d 0x195612886b10916 0x17d213dc27b0be9)) (q (w 0x8542fa460d8c1a 0x32e06585f4842b 0x36210cc2190be9 0x2f42fa40d9840a) (w 0x32606485f4817b 0x17d2069c0d30be9 0x7f42fa42298452 0x7fe0ff85f483fb)))) (q (q (q (w 0x17d2134c2690be9 0x5dc2fa426b84d6 0x5ee0bd85f482ef 0x5f2117c205045d) (w 0x8442fa417d840a 0x9fe13f85f48423 0x17d2358c6bd0be9 0x1cac2fa46bd8e82)) (q (w 0x1a7e34f85f48dd7 0x17d2389c7130be9 0x1bdc2fa472b8e76 0xa2610282888def) (w 0x17d239dc7610be9 0x1d4c2fa47418f36 0x1d863b785f48ea7 0xa12066c0cd0be9))) (q (q (w 0x199c2fa4285840a 0x1dbe41685f48ccf 0x17d20e7c1cf0be9 0x8140cd434b8696) (w 0xf861f085f48337 0x17d22d0c5a10be9 0x1cbc2fa479b91ca 0x2ce05985f48e5f)) (q (w 0x17d21bec37d0be9 0x2842fa44d389a6 0x24e10280928143 0x8ea38cc7190be9) (w 0x177c2fa423b840a 0x184e10286128bbf 0x17d2131c2630be9 0x9f42fa42a98552))))) (q (q (q (q (w 0x35610280d484fb 0x17d23f7c7ef0be9 0x1ebc2fa478f8f1e 0x85e10b85f48f5f) (w 0x17d224ec49d0be9 0x9bc2fa427384e6 0x6e610281b884df 0x133a102c3a7093d)) (q (w 0x5c410741c98392 0x13602686c8899f 0x7fe0ff82690431 0xf6c22581610be1) (w 0xda436842698782 0x9243ef45f58746 0x1b4621487768d93 0xee61dc83150609))) (q (q (w 0xfa621383e90a09 0xd9a213c2290c19 0x155c2ad861f0a26 0x98443a877e86cf) (w 0x146410986350b66 0x84e31682550a1e 0x180a06bc09901ad 0x16cc30287c505f6)) (q (w 0xd9c01e85190426 0x1224420403d81ae 0xbee1fe86048427 0x138a1b3c4a31109) (w 0x1c0a1fec4b3085e 0x21d42bc460d88c6 0x600086028e07 0x17b23bfc0f30939)))) (q (q (q (w 0x1f7e115861b8c36 0x1f6c3f9c2710ec1 0x25c00085ed11c2 0x1d8413986048fb7) (w 0x1542f542738166 0x44c08c85670fba 0x9cc05a85f102b2 0x212404b87df0fb6)) (q (w 0x165430f864d0b52 0x104c1e783ab0c0e 0xd7c1c48373086e 0x79c30040558002) (w 0x187c303411980aa 0xd7c3a3858704e7 0x46600081190be2 0x181415082c31195))) (q (q (w 0x8ac08c84090842 0x1cbc02a860102ce 0x46602a860102ce 0x187c31987f504d1) (w 0x1a2c288850f0c9a 0xeb402a86010002 0x2bc07183730712 0x238202ac1190bda)) (q (w 0x146408080970fe6 0x15402888690b3a 0xd7c08c85ed01c6 0x65c0c4855080ab) (w 0x8ac00482031176 0x92c08f411981e6 0x13c404081e1052e 0x12241b182cf00ea))))))) (q (q (q (q (q (q (w 0x164c1bd87b10922 0x16ac2d4850b0c9a 0xd2420c843b0b66 0x47e02783d1016a) (w 0x15bc17a82e10f61 0x10ec2d585ad0c9a 0x47c30283910812 0x17ac1a48023009e)) (q (w 0x17c41e880b502c6 0x65e0b3860102b2 0x1a6c2f5811f0c09 0x364087802d00a6) (w 0x1c11583730252 0x6d422c40538046 0x7ec309813f05b6 0x41c01783a10502))) (q (q (w 0xe9c26a800706e6 0xf3c3668602800f 0x25c20c87550782 0x126c13a8007021e) (w 0x88414588b9092e 0x3cc14d83930446 0x46407783a70c02 0x1a743af40078456)) (q (w 0x180a017c1990bd6 0x1ec41e780d98b62 0x1a5c2d5864d05c2 0xbc1a4804f0fba) (w 0x61c087872d012e 0x10640038031005a 0x14c2f880230456 0x65c07783a70c02)))) (q (q (q (w 0x722003c0f30232 0x8ac00386050542 0xe9c30080530be2 0x3cc08c819701de) (w 0xbe0cc8126800f 0x4c01788b90391 0x1411580bb021e 0x16c414440138006)) (q (w 0x22e439682230d0e 0x1bcc3ec8604805f 0x14e13b81a90c06 0x16dc30181a10d39) (w 0x1bcc06c40ef839a 0x66402980ef0c0a 0x180400985f1005e 0x3cc1158015074e))) (q (q (w 0x11c43bc4013800e 0x19341bd82cb02f2 0x1bcc21d86030b56 0x561e880b50832) (w 0x6ac017c6830c05 0x17c411580150c0a 0x58c2f5834902b2 0xba00ac1670c02)) (q (w 0x17ac1a4801504ee 0x18040ac85f102c6 0x1394302401582ce 0x10ec1738694805f) (w 0x13c0178419023e 0x22ec11181d3092e 0xf4400a88b90e5a 0x18042f585f10692))))) (q (q (q (q (w 0x4c0b3816302b2 0x1e11580f3000e 0x4e337864d0dad 0x1e02a80070bf9) (w 0x114200ac1711185 0x1b02017c71b0c22 0x14e157862d04aa 0x17c202ac22b0581)) (q (w 0xf5c27e40d9856e 0xa9427240ef84be 0x47e1b583048233 0x17f201bc0370071) (w 0x38c29840398826 0x12b441e412782de 0x1d41a1807e827f 0x107421183de830f))) (q (q (w 0x6660bb8218832f 0x210a0d0c4190ec5 0xe9c3f041ab815e 0xb341a282ee836b) (w 0x202424883788393 0xcac3c941cd816a 0x11720e9c6bb09ea 0x20ddc76d0376)) (q (w 0x51c000424b8e6e 0xc8c1298500828f 0x9de1fb867084d3 0xc1214bc54b0579) (w 0x1e40ce429b884a 0x1272037c2ff00de 0x85c065801d0ace 0x85e27d8804803b)))) (q (q (q (w 0xb0602284f705c9 0x320e9c1d309ad 0x1032006c5790b06 0x1482161c7750eba) (w 0x10e42f942e58782 0x188430a42ef8bde 0x94c33b432b8c9a 0x1dac26d434386be)) (q (w 0xde6131873a86d7 0x73a1c8c5fd01e6 0x3c400441cf81e6 0x58c45240ed81da) (w 0x1af406d861c82c7 0xf5c2f843938722 0xeb605986048757 0x1d842c786030946))) (q (q (w 0x103635a860487bf 0x176430f85af0726 0x90c1ef84c10ba2 0x9c42c786030756) (w 0x18041c882e30ec2 0xeae0b3872e8727 0x1afc2c843938726 0x18121efc44f009e)) (q (w 0x197c35e86030eb6 0xe242b38601057a 0x32c06480970722 0x1f5a064c3ab0726) (w 0x1cfa1c8c00901e2 0x22e414f82bb0d0a 0x7ec1ad81170446 0x205c40c87f1066a)))))) (q (q (q (q (q (w 0x45c0b381630722 0x3c608a800901e2 0x45607982290e55 0xad414781df0a7d) (w 0x58e316888f055e 0x1d9a0dbc1ef036d 0x11b20fdc2b50dbe 0x1292147c06b06a6)) (q (w 0xa84180429f8766 0xd6e19983b88577 0x1f3a1c8c3570f09 0x1f0c00042a38546) (w 0xeae22f80008727 0x1eba1d9c3710b49 0x3243bf43b98452 0x6ee0e081ba883b))) (q (q (w 0x6a00ec0c90039 0x55c061401b800a 0x7061e2867c8187 0x1c6202ac2a100a9) (w 0x234221cc1fd0452 0x10a414d444f879e 0xdfe1b4837e8537 0x102423a829d09d1)) (q (w 0x1bfc11986a50c0a 0x8ce30f82e301c6 0x640be87ad00d9 0x4cc12088dc853b) (w 0x5c0368161027a 0x22e414e845910e6 0x1343e5845a802f 0x11643a9847508a6)))) (q (q (q (w 0x6bc0d884850be2 0xc7400b81ef00d6 0x17b417185eb06a6 0xb4c1bf85fd0752) (w 0x62200bc46507e2 0xb1406a82250512 0x21cc0f9872f0126 0x1241d484590936)) (q (w 0x5f4397404d82d2 0x19c03488b9009a 0x5a41aa8063063a 0xfc41698465002e) (w 0xf2c190800c802f 0x15c412c812f05ea 0x180c28f861f0b6a 0x9dc288850f0a2a))) (q (q (w 0xc1c04b8211020a 0x13602882e3086e 0xbd41e583230019 0x187c2b8812f0c0e) (w 0x144428785150a3e 0x213a035c2e3020a 0x15a416885750a32 0x1ac052809909f2)) (q (w 0x24301802304b2 0xe14265835d06da 0xc1c0be804d10a2 0x17dc1718373086e) (w 0xea42f68051002e 0xfc4169837f0bfa 0xbd4192800c809b 0x16d42b8836510ca))))) (q (q (q (q (w 0x964287851500d6 0x132c04b8603020a 0x1164398845310e6 0x19c03485f1009a) (w 0xc1c031831d00b6 0x17f41718373086e 0x17dc1f882d306fe 0xea42f68051002e)) (q (w 0x13b2006c35500fa 0x1bf40c881850022 0xb8c2cb852f10c2 0x462b7865b00a2) (w 0x862006c4650019 0x17c40fe80d1024e 0x9dc301830904a6 0x156c0f1823f0486))) (q (q (w 0x342f581e30022 0xea42f6837300a2 0xfc4169837f0bfa 0x222006c0170bee) (w 0x5f200bc08d0052 0x116418e81af0032 0x44a00cc35308ca 0x1bec08b404d817e)) (q (w 0x3ac02640639106 0x18c0158008809b 0x1a611586ac80c7 0x1baa035c1890439) (w 0x1f9c078406d85b2 0x24e1b4822b0006 0x1e6a04cc65d09b1 0x93426f40a58452)))) (q (q (q (w 0xa4c23c874881ab 0x44e198858c81e3 0x132c34f83150d01 0x45e25684690aa6) (w 0xe7a093c64d0399 0x4ce17587a10762 0x4f607982eb0505 0x13320bec3330741)) (q (w 0xee420e41918b1e 0x11ac0fa8484835f 0x1f8c1c641cd8902 0x9061a684068423) (w 0xa4e215877d0731 0x11cc0bc82d70e61 0xa760b0886e82f3 0x1d3a168c34d11b5))) (q (q (w 0xea441242d782c2 0x3dc01b886c8643 0x125c3e981790012 0x10ac38783b3092a) (w 0x1bd41508807060a 0xfc416980188647 0xcec18240198926 0xd341f28304864b)) (q (w 0x59c190833b0896 0x80403543218752 0xb1c03187c70006 0xc92026c04d0456) (w 0x18e1d1871b072a 0x1ae07580bd0551 0xc1205ec3410bad 0x1e4418240eb8a6e)))))))) (q (q (q (q (q (q (q (w 0xe9c102824102b6 0xfbc10842058856 0x100c0e28305085e 0x6bc41f42118972) (w 0x188436186a0835f 0xc12120c3cf0c9a 0x45e25c811707fa 0xae2192c38f11e9)) (q (w 0x9ec0cc4331890e 0x9ee39182c28333 0x153a199c2a10c8d 0xd563a185dd0eba) (w 0xcc614883311179 0x13d21b2c0f3084d 0x1b9c26243118622 0xdb61e786210d8a))) (q (q (w 0x6da198c1850661 0x3aa0dbc46700ca 0x3ae215840507ce 0x139c1bfc4b30609) (w 0xc421c2c42b100e 0xf3c22786c50ee6 0x129a188c2530c42 0x11f434f438f849a)) (q (w 0xb0a08bc67f022e 0xb4418242c3851a 0x7c40af83e910de 0x12e4369874482bf) (w 0xd41d043998c62 0x15143c04035913a 0x7cc199439f812e 0x54c04881228667)))) (q (q (q (w 0x58c17e409182aa 0x1992091c40b068a 0x1d420aac7150cae 0x58e2ad855f0a26) (w 0x2421a2c8050c09 0x1ccc2f481bf0a4e 0x2460c9847902aa 0x11dc41441938832)) (q (w 0xca20dfc4150682 0x16cc2df85e90f1a 0x1d1431885fa8653 0xece15b86048763) (w 0x13aa1dcc5f10762 0x1e921f2c5ed018e 0xfc16a43ef8fda 0x1d742bc83ef01ba))) (q (q (w 0x156c2af85130b5e 0x1e7201fc2530866 0xe7c30443ef8ff2 0xff60cf86ba873f) (w 0x2174332851d0325 0xa541278245037e 0x64e1e683c302a2 0x146409c80450471)) (q (w 0x19942d98341082e 0xfc14682910586 0x36c0fb8576808b 0x77c0b881fb0b46) (w 0x8bc1298045033e 0xf9447982ab01f2 0x17e42f883690712 0xf3c1eb83d3078a))))) (q (q (q (q (w 0x1e6432940458782 0x15ec1f183410ac6 0x180c1e087448273 0xc3c34941f7808a) (w 0xb0209cc1390616 0x374117c5610a32 0x7b41b585e901c2 0x6fc09c84a9076a)) (q (w 0x1440a88295048a 0x10241d8860501bb 0x11430183730782 0x181420c80dc8273) (w 0xdcc022813903ee 0x1814194805281bb 0x145c28c83b10abe 0x9440538051020a))) (q (q (w 0xf0406e83d5078e 0x14e206ec0450c06 0x10c0ed85e90f3e 0x93c12287150fa2) (w 0x180c108860502a2 0x17c41e683c3008a 0x10e06e85f907a2 0x17e4301866d0771)) (q (w 0x10c2f680450782 0xf040c983448087 0x10c1e880450c06 0x210c36f823e8087) (w 0x183409b8062808b 0xc4c0cb40dd8b9a 0x94c14a86cb04da 0x4a406e86030946)))) (q (q (q (w 0x4a602186010bf2 0x4de302857f0525 0xe8c1b483c10252 0x4a602186010bf2) (w 0x14440b78675108d 0x118c12181050b32 0x17b405780510cc2 0xacc36f87868273)) (q (w 0x4a41e081388327 0x83c0d286ba832f 0x1ba421185590cde 0x17b405782fb0d96) (w 0xf641e4825309aa 0x65e0cb86030252 0xa2c3e9828f0709 0x94c42382ad0596))) (q (q (w 0x14440f188050c06 0x17ac0d585170abe 0x18142f6842b0a0a 0x18041e08129032e) (w 0xd4c14d41298086 0x1e2a017c02f0896 0x102421586050946 0x56c017860304a6)) (q (w 0xdbc0da4197874e 0x11241a68353060a 0x65e1d3815b032e 0xf0402186010252) (w 0x102421582fa8253 0x17c42f680a704a2 0x14443378126834b 0x17e41ed87870c06)))))) (q (q (q (q (q (w 0x29c02186010746 0x49e09485f10bda 0x14dc1f3857d0609 0x156c06d87c08357) (w 0x29c12886e90736 0x10c30081a50bda 0x17c41ed85f906d2 0xda402881370252)) (q (w 0x6ac30183db0bf2 0x6942f685f1024e 0xf0402186010252 0x66c15581cc824f) (w 0x594222846904ee 0x6ac01784290536 0x4de26a83a70556 0xa5420482510459))) (q (q (w 0x2d42e685f8836b 0xbe42fc41cd812e 0x6d62f881cd036a 0x49c09483c1026d) (w 0x2e20e6c0430c02 0x54c01284dd065a 0x4ac2ab85250c6a 0x8b433d809f0162)) (q (w 0x3e41288409052a 0x73430183dd024e 0x49c17c81290be2 0x73430183db0bf2) (w 0xc12012c1290be2 0x206c2bf8353093e 0x9430283a7013f 0xf040218601024e)))) (q (q (q (w 0x10e12e84ce804b 0x17dc058c2790cc1 0x99a05cc0250782 0x1514386811302fa) (w 0x189445184af05b2 0xf043308463091e 0x414288866f06d2 0x29c01285f700a2)) (q (w 0x2e62f680b90be2 0xf442f882790a35 0x17dc30080b90bf2 0x192c45440b9804a) (w 0x115411e41278682 0x30410180950f02 0x10c0aa40c18012 0x143c337863501aa))) (q (q (w 0xbf432c81050a22 0x8c02884a3024e 0x13541b487d50182 0xa040a040c18c06) (w 0x57410f806104ca 0x302002c0cf000a 0x17c41e283d30782 0x10641e785f907ae)) (q (w 0x18042f680b90c06 0x125c01b85c680c3 0xa8438688cb0f42 0x1441cf40c18faa) (w 0x33e1e083cf0bf2 0x19c044802900b1 0x5740f980050722 0x33c19f83490bd6))))) (q (q (q (q (w 0x10242fd842f0862 0x17b401285f70182 0x18430283d70be2 0x2e430183cf0bf2) (w 0xfba002c3c10c02 0x17e41d183690782 0x12430185f107b6 0xa600280250bee)) (q (w 0x18621284290be9 0x180c1ed85f90782 0xa401285f70092 0x1e72014c0050be2) (w 0x2e61d183690faa 0x71a023c2cf008d 0x1efa060c7150532 0x19940c181dd05aa))) (q (q (w 0x11c17a82e1118a 0x19bc2b8804301aa 0x17ac3c385110a2a 0xf044098505067e) (w 0xf242f680af00a2 0x58403185f907b2 0x17dc02486030052 0x1f32023c005004a)) (q (w 0x18d402180d50e2a 0x1e1c288850f0cde 0x18141ec83c9015e 0x180c02384090856) (w 0x58403185f90092 0x942fb85ed0052 0x24c0044005800a 0x21e427587f9017e)))) (q (q (q (w 0xf041c485f906d2 0x942fb800501f2 0xa400380048053 0xcf2002c0250bee) (w 0xc12012c36306c2 0x1b3a014c3ff07da 0x11e2f585850692 0x2fe126825d0a71)) (q (w 0x33e040814f0875 0x4a625c83eb0761 0x180c21e84090731 0x144428c80ef0b66) (w 0x10041d8412b800a 0x10f413484428283 0x1464310855f0b66 0x180a0a7c5110a2e))) (q (q (w 0x53408141538422 0x2f40e0803f0af2 0xfe0a7843d0e46 0x146409585b30819) (w 0x18040028051020a 0x2f62f885ed014e 0x40e0a087e90c09 0x10c25e87230d75)) (q (w 0x146433786210b66 0x41420584150a22 0x4ae25180510c16 0x18143d582750575) (w 0x11c305812b0812 0x17b400281030c06 0x11e2fb80bd0c02 0x5041a081230c09))))))) (q (q (q (q (q (q (w 0x157c2d986030886 0x41428b8519029e 0x11c00280510c16 0x11e05e86010bda) (w 0x2fa058c4010161 0x18d43b382d50386 0x1edc2d985a90a32 0x40e05584190d6a)) (q (w 0x2fc29e81710e3d 0x13dc0f0808100e6 0x1d9c1c780e105aa 0x16ac28c850b0c42) (w 0x2ac1a484430b66 0x1d32039c0510136 0x1c4415187fd0942 0x1cc2f583010486))) (q (q (w 0x180c08186050542 0x1ce2fb80050162 0x1802040c7970d69 0x384117407380e6) (w 0x2c635a80810b66 0x13dc05fc7891155 0x1d9c2d980e10ac2 0x180c0a78253007e)) (q (w 0x14405886050282 0x227c301403f800a 0x26c01f80728163 0x17b405e80470156) (w 0x12f4301403f8c02 0x5bc0b8877b0d76 0x12442448341041a 0xddc1db82430886)))) (q (q (q (w 0x193431080130b66 0x146416582cd0cde 0x1e1c30585cf0a22 0x18040028051015e) (w 0xfe2f6803f0bf2 0xe543bb834f08a1 0x11e0b483a30096 0xfc1fa80610171)) (q (w 0x1ce2c281048097 0x1a6204dc6d100c1 0x6cc00b808903aa 0x169c16388b90362) (w 0x472044c35902d2 0x13d435d82990846 0x130c090805d00be 0x4b4097804301aa))) (q (q (w 0x147c33786210a4a 0x29c07d85110a1e 0x1c9a02ec4a304be 0x17406d805f8136) (w 0x1440248603000a 0x17c402385eb0bda 0xfc2fb806302c2 0x1761918604808f)) (q (w 0x11e01f85f7008e 0x4c04dc5110f0d 0x180c002825f0157 0x2bc01f85f70092) (w 0x2e62f680470bf2 0x239c409833f0f05 0xe8423382dd0226 0x584162821b1172))))) (q (q (q (q (w 0x61406040bd91be 0xc7c2e4866500e2 0x1f1c0f48125060a 0xd7414e80bd03b2) (w 0x1c406040bd86c2 0x172433281d90a9a 0x16c45c8187058a 0xd4c232831d0e6a)) (q (w 0x2f4214829b11ce 0xddc121836306c2 0x14242b8804301aa 0xb34337864d0026) (w 0x145428982cb059e 0x1f403985cf0a22 0x1440248603000a 0x17b402385f9015e))) (q (q (w 0x17dc05c85f102c2 0x5bc0db4043807e 0x1244180820d1172 0x193400983770486) (w 0x17ac04d80af0cde 0x2bc2fb80050086 0x17c42f680470bf2 0x17dc01f805d0172)) (q (w 0x12c35c85f88087 0xfcc03081aa808f 0x142e1404b8746 0x17602185f104a2) (w 0x1e72030c0ab0bf1 0xda40218375034a 0xb42038c03f0746 0xa940b5807383e2)))) (q (q (q (w 0x18c1f88777070a 0x180c02e8605013e 0x94403083a300e2 0xfc00285f1014e) (w 0x1762f680430556 0xfec06e81390bf1 0x11a01fc05d007e 0x17402185ed000a)) (q (w 0xcd201fc03f0c06 0x1c2fc404381da 0x21e404984fe808f 0xfc02380f90712) (w 0xeca030c5f700bb 0x6d430240638252 0xdcc01f83a701d6 0x17c4031806080e3))) (q (q (w 0x24e06c806080c7 0x10fc12a83410e15 0x16bc2ac8291025a 0x19cc07786550a46) (w 0x25c1c1409b84a2 0x127c2fd83070136 0x18c30180930c0a 0xda443c82f90812)) (q (w 0x17c407c80050712 0x18e300803f00c2 0x17ac0168483010d 0x1b841a486a70312) (w 0xd6c100831b0876 0x4640ce87590812 0xfc00282a5071a 0x24e40284b9095a)))))) (q (q (q (q (q (w 0xcc18a82830609 0xab2041c083011a 0x78c1a4804f019e 0x42c0868082811b) (w 0x138401b82ea8107 0x126c24c87e1073a 0xc5c18a84590372 0x12e4079849f060a)) (q (w 0x26e33f880508c6 0xc36d82db0e0d 0x3cc182813d0506 0x138401a81888007) (w 0x126c24c80270442 0xc5c18a84590372 0x17ac04d80830006 0x6a40d881ad011a))) (q (q (w 0x201433f819b0126 0xecc15584b908c6 0x1564346803f01e6 0x180400280130a0e) (w 0x17e405a806104a2 0x180a001c5f100c6 0x17e40018013877a 0x180a001c5f100c6)) (q (w 0x18f403886050b86 0xc2f88251000a 0x9e01f80f300c2 0x13340d4819b03e9) (w 0xcd442d8485092a 0x184414d8337069a 0x118c302813707ee 0xc1d382ab01d6)))) (q (q (q (w 0x4c030803f01e6 0xe2f880270bf2 0x31c17c83870bf5 0x4e001803f0bf2) (w 0x9e32283710185 0x16ac23c84c70cc9 0x93c12281bf0912 0x1aa4324843d0d8e)) (q (w 0xd620c8151052a 0xb9c17082070f51 0x212c3d185b30b56 0x18e027834903c6) (w 0x2c201ac0350bf1 0xd4001803f0cda 0xd60308605000a 0x1c638f817106d9))) (q (q (w 0x17140388559017d 0xa7c313407184a6 0x18842b781c90f46 0x16ac2d682e70082) (w 0x2dc038835509ee 0x54c12984f30146 0xfc00283a50bf2 0x10601a80610006)) (q (w 0x4e02080130069 0x17ac0798157004d 0x54c2798063012e 0x18401a80410026) (w 0x1804001803f000a 0xbe1fd802e8027 0x20442f580f3004d 0x166c2ed8561052a))))) (q (q (q (q (w 0xba412986050176 0x239c30182050852 0x17dc0cb802f07ea 0x56c1d3800500ba) (w 0xe01f80030026 0x160c181bb031d 0xdda009c56d06f5 0x143c32685b50e02)) (q (w 0x173c08282ed0a22 0xddc0128782804f 0x144428a864d0ae2 0x9c009c0510026) (w 0x16ea012c051020a 0xc01c400d801a 0x143c24888a0804f 0x94c3728547005f))) (q (q (w 0xd600185fd01c6 0x14431d802f0201 0x17b400185fd014e 0xc30d85fc805f) (w 0x14421086188073 0xc2fe80e305c6 0x64151403f8bda 0x1bd419c82d7060a)) (q (w 0xfd401f86050542 0x17c40b0862b0bf2 0x38c0248603005e 0x17dc2f680030bfa) (w 0x1ada017c0390c02 0x7bc2f582330a1e 0x38c2fb802f03e6 0xbe2f680030bfa)))) (q (q (q (w 0x180201fc1c50c7d 0x10841a240398072 0x180c01c82bd07e6 0x2262020c0030bfa) (w 0x17f4171804100a2 0x1cc2020c5ed0006 0x38c07f405d8f76 0xc2fe802f0bda)) (q (w 0xbc01a85ec80c3 0x641bf40358082 0xab4145880709ce 0xfd428285eb03c6) (w 0x17c401a80af0bf2 0x181428b855f00c2 0x17f42048589109e 0x94c01c85ed0006))) (q (q (w 0x167a00cc02f0082 0x17b400185fd01c6 0x662f680510032 0xbe11f86df0d6d) (w 0x17ac1a482e30ba5 0x17f42088019054e 0x1b8c02a40358006 0x6430180350c0a)) (q (w 0x8ac00c40358bee 0x17c40ac80688073 0xb8c38b856a8083 0x17c40ac86ac80ab) (w 0x17f401c87eb07ae 0xd401380190006 0xe42fb40278bee 0xd241718696806b)))))))))) (q (q (q (q (w 0x1862f58039809e 0x10442fb8603054e 0xd2402a40638c0a 0x62c0d181e480ab) (w 0x1f42e8852b097e 0xac0bf80570e2e 0x18da015c03b0446 0xac14588b907fa)) (q (w 0x13c42a1800b02e6 0x11dc23c85790a76 0x3a425184110b72 0x564063810f01ce) (w 0xf3c1eb85f90be2 0x18c30283c507a6 0x9c06d80350bee 0x2e00185fd0032))) (q (q (w 0xa2c111817f0e2d 0x13042e886350c1e 0x104403184a30016 0x17f406d80190c0a) (w 0x2e01380350006 0x17ac204804f00a9 0xccc24b817f09ce 0x2c41a869b0542)) (q (w 0x17dc00c80030bfa 0xafa005c02701b6 0x9e0f980651172 0x104439281d706d5) (w 0x1fc0a4860e8057 0x16a4015850b0c6a 0x13c1a487dd0b66 0x46c02d80270bd6)))) (q (w 0x17e40638143028a 0xf041e783c507a6 0xae0ac84a30822 0x31c0a2802700c1) (w 0x56420880070bf2 0xd4031825f0be2 0x17dc00582430c0a 0x9e00185fd0032))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8322211925),(1,1761333),(2,14094924923716940193800),(3,106113140432949),(5,53330609406005),(6,123709353992340),(7,84634842762101855451463685),(8,1896063277516324889),(9,10367484547325099188244),(10,1333125416642519048),(11,7674638256168252833927),(12,1245237),(13,8117549285463603519621),(14,990910679572750388),(16,37782510954696407897251876),(18,495446542250090516),(19,1144035258141245493),(20,121510330744989),(21,2152277834573558299091599688281524999723368492),(23,292766962805817361),(25,1630351),(26,12415664181),(27,109414159106183),(28,53332622893073),(30,119989466688488443333550105),(31,140204712886429),(32,12953264156),(33,7969961829225024659588),(34,292766962805800977),(35,116561185808437),(36,16980385985),(37,139103322169557),(38,65289853441464569068519577),(41,792320011858181396236195037213),(46,12102194645613314498585),(47,123709488275606),(49,9371635108363671101504),(53,864792293793751092),(54,968391028141760564),(55,515045625116864774940935815313),(57,1148541613930553489),(59,8781505959783715446919),(64,4685909894465293828104),(68,1013416031379914897),(69,8301827550826086908040),(72,383859613288021027853354973773177247096860),(74,118207835963539),(76,4686022494354267422768),(78,1824004580007124998),(80,139102986289204),(82,1143998428059172916),(84,235850948648985),(89,140198001410100),(93,86321931657350),(97,65287787225962336526418065),(98,86321931657268),(100,12953264180),(101,117108257234996),(102,828760198508224564),(104,117108525670452),(105,117107988668468),(107,423386195674996755),(111,140204712779969),(114,51682885181447),(120,1720444885033033775),(126,27808430166937916458303496),(136,1265580220942393389),(138,1148536114023440436),(139,140204712845364),(143,117112150016204),(147,572024229395677263),(153,67708037221175140608557190),(154,467994533489602041545992814728),(159,140204712886463),(163,47834460495901),(175,9408852909565431488657),(177,176478126514201),(186,1315111018065862660),(187,11611185204),(188,138002468020357),(189,11074052148),(192,562985690569408520),(200,1139548160517480500),(201,292768063860973588),(202,37478951172067865758367772),(204,801735851965055028),(208,210015244525627),(211,124257968726189),(215,1148541614467260468),(223,69825498570814),(224,193522435891291),(229,12819341489),(231,118209245290548),(233,7748194942241175882357685147254828),(243,123708011421849),(245,12483698833),(246,1720444883154198590),(253,292766964349345814),(254,1466420),(255,842263300809064500),(261,1387177408264028205),(265,4612122919273859915805),(266,846777896961998900),(267,140204712829118),(268,846774597487591476),(275,12953526324),(276,12416393268),(283,126035017979635242799349786),(285,5111711971772292256281481385705525),(287,175926223011857),(288,15385147560759206051860),(291,1819489987679600669),(293,572004987136647197),(298,175926222888989),(299,986407079945412756),(301,15053106167432971141196),(304,1585336894333083677),(305,12953575476),(309,139100906020916),(310,4686022485558174400572),(311,869295895099056180),(312,106115556941876),(313,227055460081746),(315,139103322087612),(317,12987070831175152287788),(318,1139508573870653492),(319,139100905775156),(321,1148538315932745878),(322,1135012671898640437),(324,1135011021691519029),(331,1139534415145468057),(337,140204511338671),(338,17114325164),(340,864792293592432692),(347,572010483352510493),(348,762589200042650530362150666244),(350,16980295892),(356,4612122915424361234461),(360,1148541613930578093),(370,8154032906457613606972),(375,1135023664799686749),(377,990910129816895621),(379,68010268680586249578455185),(388,1441220604597608465),(389,37480131907821365780660252),(390,114860939934234693262360653),(392,1032479775274921298433243725868),(396,1148557007496265916),(400,1013431976244813977),(402,846777284033335522917265588228),(403,1143967636028620853),(404,237503035220047),(405,15385147566806989971524),(407,128452427041132916653998094),(408,6247192627378762133958615393165316),(412,1148541614803247264),(413,1013428677710028960),(417,4686035992510108016693),(421,10268745780),(434,118210251923508),(435,115457101809183547434942508),(437,4686022485557972779030),(444,12953239604),(446,584376011005927966967048994868),(450,1148541614467678398),(454,17114579116),(457,1585320401457307733),(469,436900846740611092),(470,84122572668980),(477,19647184611742600734613510),(479,1148538315932352583),(495,26297272739304389954666513),(496,139098758258740),(500,1148541614735728785),(501,139103053717710),(519,193520556761167),(525,188025011920983),(527,563003285574426649),(540,117110606078004),(544,193520556818511),(547,1013428677709635731),(560,563003285440045081),(567,292768064666370065),(583,16980123825),(594,563003286044237884),(602,1148520721666113702),(603,1135012671898640540),(612,15238159160233861627926),(617,76473265944737116312862772),(631,3481897),(634,490934144717930540),(636,224851335888900),(641,3547445),(644,3481873),(646,1788117074863382532),(649,3449113),(651,3514649),(652,3547417),(654,3350811),(660,3252517),(663,3449129),(666,3547433),(668,217707194990636),(672,162732083281937),(674,119861063303365),(676,14611406643272297988125),(677,1139534415078359193),(679,222657145061452),(682,69824827408409),(688,3547457),(690,2515258979330831625076551089963012),(691,10268893316),(695,3449161),(696,3481929),(697,3514697),(700,217709342736460),(703,1148541614803321039),(704,1013427027301343385),(708,572025877991792700),(709,140204712779965),(711,139101174472756),(715,3449175),(717,1711437685778513980),(720,91269733990452),(727,3514721),(730,3383655),(736,3320765255824458596401),(741,3394583752915957235732),(743,3394583752915957219336),(746,14027382918),(751,140200685658164),(765,140202699579596),(767,1585406721173233756),(771,188022797295698),(773,436900847075663892),(775,1720444885033271358),(779,1445725305683238974),(783,3383639),(784,3416445),(785,4612235510914550038588),(786,16980590812),(788,193520556679197),(790,175930383802415),(791,1130524467246309524),(794,3383679),(796,4686035995259021279292),(800,515044718533180521813973803150),(801,4612235516959917588540),(804,572010485097603134),(807,153933574250501),(808,2892097),(809,572010484359241776),(816,16980345020),(817,139104060145843),(818,3320765255823988736044),(819,990910129816936500),(820,227057674674241),(821,1130522268155822230),(823,3416373),(828,19647295278696244109811718),(831,17114833084),(836,4686035995257544884284),(839,3137879),(840,175930383802416),(849,14943123723544997019654),(851,13825794191),(852,572024229395660865),(853,572024229395562561),(855,3579091739246523301948),(856,103366442385460),(857,4686036004053637832752),(861,490941842641748012),(867,4685968444013859799102),(868,1842040971433844782),(874,96718677660555613882032176),(876,37782068178760806374227988),(878,1878109352683544658),(884,175930383802428),(886,62870636653085369849487502),(887,193520556761168),(888,436899745752383505),(891,828760197904244788),(892,972895731307413637),(894,162730942447641),(897,14611406626779422212174),(898,7674683292164526555269),(900,1013430876934185105),(901,2878034374362090676251),(902,14429642884),(905,846777895149944884),(910,972894631594598548),(912,106115490054304),(913,193522435891277),(916,16980590780),(917,1148519071593185332),(920,138004548583588),(924,57729159680938048691240968),(925,106115623993396),(926,572025877991792657),(928,869298093988110388),(933,1720444885033214017),(939,4685909894469320687636),(942,23623114831),(946,218271849291801),(947,18790686742),(948,3137817),(951,139103321694260),(952,140202632290356),(953,1711436584052072507),(955,123709890928846),(960,990910129817288852),(963,18790686740),(964,175930249584699),(965,572024229194113084),(967,9335020892328060756020),(970,140204712624301),(972,222105711362097),(976,999917329072046230),(977,436899746759098376),(979,2398355985746165399560),(985,1139548157161881652),(986,1004350550357254152),(987,572025878663102524),(988,1824027674583752780),(990,3579091739246523285552),(994,1585335794821480477),(996,792366254635872236406242115609),(1000,572017632325673008),(1001,140202833797292),(1006,193520556818449),(1010,106397278605297827061440572),(1013,37782510954696409709248534),(1015,959367887646138420),(1025,4686035991409254187037),(1026,17114833116),(1027,140202833731774),(1029,9335178530960543547549),(1039,16980082875),(1053,140204713033900),(1063,18791194649),(1067,1612342548104781862),(1069,1013431976445812881),(1070,1837521980522930254),(1071,162730137034759),(1079,1013431975707672733),(1080,14020088513049064382509),(1093,116561924366485),(1096,238718820750254084),(1097,1387141674136125445),(1101,162730942431257),(1110,1585447395251560456),(1111,10330559519134599970841),(1112,1842018978516606982),(1114,1819524072808636460),(1116,12953575596),(1117,869295895099048086),(1118,217707664891948),(1122,1783494178157273166),(1135,123708011643037),(1136,85772108210197),(1139,123709890871453),(1142,154487222845462),(1143,140202833862860),(1144,896317492863058052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612082,get4 s2612082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1aea01cc4110071 0x16bc18684bd0836 0x178c2f386210b2e 0xafc145860f0bc2) (w 0xc7c01c85eb03e6 0x9c00385f90052 0x9742f881590056 0x18c251825f049a)) (q (w 0x643028411006a 0x17f400582430bee 0x37c18c40278006 0x17dc0018603057a) (w 0x9e013800b0486 0x64013825f0081 0xaba005c00b0bee 0x2a013c4110c2e))) (q (q (w 0x8fa015c605056e 0x2a01ac7dd0ca2 0x78c3294039864e 0x1a3c0f6403b8692) (w 0x17fc377830b0836 0xa5433481bf0b52 0xac01c82530002 0xc2fe86050016)) (q (w 0x11ec3ca883a8057 0xe640283eb0b16 0x77c0b9861f0649 0x1ef401085a901ce) (w 0x84c3e282c90fd6 0x86209825107ae 0xa2c09f83c10d5d 0x17e40108603042e)))) (q (q (q (w 0xac1288413028e 0x8600185fd0016 0x143201fc401007d 0x82410588bd02e6) (w 0x1584281861f055e 0x10612985b30b52 0x187c33788930a19 0x103c2ab85590af2)) (q (w 0x129402087e50e46 0x155a020c2530826 0x94c20987e504e6 0x77c16f866480ab) (w 0x187c15a838b03b6 0x1542d985a90ac2 0x12440fc862307a6 0x104c25280410916))) (q (q (w 0xac01f860304a6 0x17c400185fd0016 0x77c18840218042 0x1abc3de85ab037a) (w 0x412983cf0726 0x2c01085f90826 0xc82005c0030bfa 0xea40b3833b11de)) (q (w 0x1c1a185f68043 0x17f430280010032 0x5c03d40078006 0xa140d480650dda) (w 0x17e2015c1450476 0x17f41d4803f828e 0x2c30080190006 0xab433485568083))))) (q (q (q (q (w 0x17ac128829503c6 0x17f40b381650bee 0x2c30080190006 0x1d423b832e80ab) (w 0x114425f833f0d76 0xf041e583dd0c42 0x18e40cf85e10bca 0x13414588b90c1e)) (q (w 0xc8439084090512 0x97c17180410456 0x17e42a586030946 0x15400185fd028e) (w 0x6400586010be2 0xf740e940418c0a 0x3c42cd80150796 0x156c31a86210a5e))) (q (q (w 0xc2435985570ab2 0x128c02085f703c6 0x17e42a5860304be 0x2c3008019028e) (w 0x181402a80030bfa 0x562f5804f0be2 0x10611581f30111 0x152c301825f0b11)) (q (w 0xc2fe81470bf2 0x17dc2f8860500aa 0x2c30080150082 0x1c2fc40158032) (w 0x640108046800f 0xe02010c00b0c02 0xae404b800d023e 0x5c40b981850306)))) (q (q (q (w 0x14bc2bf8541031e 0x15642ad83a90cde 0x17f40a382b50bf2 0x2c30080190006) (w 0x17dc0f1804f04a2 0x362f880150042 0x8da020c3f30579 0x60c44884f50e16)) (q (w 0x130c178818f068e 0xb2c310856f0a5e 0x69c2ac855b02e6 0xab423784930942) (w 0xa2c271819f05a2 0x10b4403847b071a 0xb8c1288777063e 0x17dc0f1804f0bfa))) (q (q (w 0xf042f880150042 0x180400680410c06 0x17f401f80030016 0x216a006c5f10006) (w 0x5941d4833b11de 0x17f400685eb007e 0x17c400586010032 0x180a006c003002a)) (q (w 0xc2fe854b0e7a 0x340f385f702b6 0x1c00c800b0c02 0x111c06140158c0a) (w 0x56c181801b0ace 0x6e06385810752 0x31c00d82570869 0x6400683a905ee)))))) (q (q (q (q (q (w 0x2c30083590006 0xb9400a85eb000e 0xa5c30182530bfa 0x79c2fb800302b6) (w 0x640058601001a 0xb8c39c40078c0a 0xcfc18284b309ce 0x5619c844d10de)) (q (w 0x63c0b881730661 0x14d428182ad0a82 0xd7c303859d0ac2 0xd4c22883a90bf2) (w 0x78c00a840911de 0x180c12985fd009e 0x79c2fb8003052e 0x1804006815b000e))) (q (q (w 0x12d200ac0190016 0x2140f881eb0d4e 0x2ec0848107002e 0x1c2418280670056) (w 0x542f5835907d2 0x56c14b81e70672 0x3400380030032 0x1cc200ac00b0c02)) (q (w 0x15640b784670dba 0x94c0f182ad08de 0x17dc0ad82970c06 0xd7c1e0801903ce) (w 0xc2fe83f50bf2 0x11ec27188070516 0x1c1fc88ef071a 0x1804006801511ce)))) (q (q (q (w 0x1cc2f540038016 0x239c477838d0006 0x34003801507f2 0x156a001c00b0c02) (w 0x105409340078022 0x361ab83048017 0x9843dc84410a9d 0x80c45d40118c52)) (q (w 0x108c35d401581ea 0x6e1e9825a8033 0x46008824700a5 0xfaa010c0f30149) (w 0xda4333806d0086 0xae0018603074a 0xfe001827f1015 0x10e41218295004d))) (q (q (w 0x32c1d640278006 0x9e00185fd004e 0x18041d483f30039 0xac2fb8003004e) (w 0x7600180c90c06 0xdf40bb87410339 0x18bc01f40278926 0x34c37c402b8802)) (q (w 0x10600e85ec807f 0x9fc3c784570431 0xc0fe860301a2 0x7ac19f806e8087) (w 0x12c416986ab060a 0x13443c084a1095e 0xc08b860508c6 0x11e40708678808f))))) (q (q (q (q (w 0x1b1c35780810c16 0xec2f580470782 0x740b68419052a 0x1042fb843700a2) (w 0x10c2f881170c0a 0xc30181fd04fa 0x98431480108077 0x157c2d98329000a)) (q (w 0x14642da863509de 0x1628785150a2e 0x38435781bf0ac9 0xec1218419052a) (w 0x193c0828767012e 0x181402185f1000a 0x17dc0288603022e 0x1802008c0030082))) (q (q (w 0x4630180110096 0x207c0c88663004d 0x163c231848f0cc2 0x4630180110006) (w 0x9e00180d10055 0x19e445a84ab04d9 0x18b408286a30a72 0x16cc2b0851904aa)) (q (w 0x39401e80d70a92 0x1812015c0510822 0x9c2f8802b0072 0x17b421b83af08c6) (w 0x180c00885fd003a 0x1c15a40278bee 0xd3423f848503b2 0x125425784d30a8a)))) (q (q (q (w 0x198431280a10486 0x742f6837308c6 0xfcc2fb80110bfa 0xc30180270c02) (w 0x182c04b871c800f 0x124c24a841106fa 0x64433183c10c0a 0x163c23186610cfe)) (q (w 0xebc00180490c02 0x180c2fe80070092 0x1e008801d0bda 0x46001826b103d) (w 0x8200ec003007d 0x1c32010c0030196 0x9e1d1805f003a 0x10e41218589000d))) (q (q (w 0x17f406485f70c0a 0x17b406580b30042 0x10643c540218006 0x147404886c88057) (w 0xf4c1e2801b0492 0x106414a86a90056 0x1c251800b0946 0xaa005c0270c02)) (q (w 0x1804251800b04b2 0x2e00385fd004e 0x144c284800f09f1 0x6c04780e10296) (w 0x1142ad855d082e 0x8fc01a86f1005e 0x1e4382400f8692 0xbcc014813b06a2))))))) (q (q (q (q (q (q (w 0x4d200dc00301a2 0x89404a81d10262 0x6c386800900b2 0x3c2f581eb00ee) (w 0x8640ce824308fa 0x180407c800703fe 0x6641528021004e 0x3e00180d103fa)) (q (w 0x1d743c485c10da9 0x16bc2ae88ad0382 0x63429984ef0ae6 0x5ec386822502fe) (w 0x84028800f02de 0xa9400380270c02 0xc06881fd0332 0x182c1dd87bc801f))) (q (q (w 0xdc11887a10812 0xaac0fe82a5050e 0x6e00180f70046 0xd5c3d183bf0609) (w 0x6c400b833f06a2 0x14407b801b03e2 0x5e37885eb0be2 0x76c00dc5b304f5)) (q (w 0x1d9c0fd85190222 0xa1c112823101b6 0xaac0fe84bb054a 0xbfc32040238006) (w 0xe8409980330baa 0x89414586af0812 0x139a014c00303fa 0x7416c83970e62)))) (q (q (q (w 0x7c4014870d0436 0x5c0c4802308ce 0x17ac1b484bb096e 0x17c412c83d70de2) (w 0x3c0b68601000e 0xaac01080f9004e 0xa44146801a802f 0x4143d385190222)) (q (w 0x86200dc3d704b2 0x6c04b81fd002e 0x9c300800f0be2 0xc003802100a2) (w 0x7043ae86ba802f 0x15cc2d784c5115a 0x63429685330c42 0xa94386822502fe))) (q (q (w 0x5bc0bb817b0302 0x8402881fd002e 0x3c2f883d704b2 0xc0138601000e) (w 0x1fbc38682a8802f 0x17c400d8017012e 0x1c0058605001e 0x9c300805103fa)) (q (w 0xc15580210bfa 0x22ec3f7870c800f 0x1c2fb822704de 0x1e00181fd0bfa) (w 0x1c17185550041 0x13242b8805c8017 0x38c427850f0a2a 0xe340bb846705c6))))) (q (q (q (q (w 0x14400586050f6a 0xc00382e30042 0x2e0018214800f 0x862007c003044d) (w 0xc0fe40178006 0x7600181768037 0x163a010c00302f5 0xc35840238006)) (q (w 0xa60018712804f 0x1cea015c0030ded 0xc3d9402f8006 0xd600181948067) (w 0x33201bc0030ee1 0xc3b740398006 0xf6001834a8077 0x168201fc00307c1))) (q (q (w 0xc0ba40418006 0x11600180b28087 0x98a023c0030bbd 0xc154404b8006) (w 0x13e001826e809b 0x312029c0030451 0xc13840558006 0x16600180c880af)) (q (w 0x1caa02dc00306f1 0xc08a405d8006 0x18600181ce80bf 0x45a031c00300d5) (w 0xc0cc40658006 0x1a600181ae80cf 0x180a001c00306c9 0x238436c406b857a)))) (q (q (q (w 0x1ac07c806d8be2 0x92037c5fd06be 0x107c300402587b6 0x23c4335803280e3) (w 0x159c03183a700c2 0x4400d803d00a6 0xce00385f88023 0xa2c04b83d10ead)) (q (w 0xfc001804d0be2 0xcc01e80530ace 0x1c0a01fc2ab0c02 0x11dc28985af0eca) (w 0x1a443e8855b0abe 0x18614a86490832 0x146407088b10f0d 0x1aa42f4836b10ba))) (q (q (w 0x106425581a1046a 0x1ce14a8163055e 0x1cc3e480050069 0x6fc31682af03be) (w 0x14414a816300c2 0x180c01f85ed0c02 0x19430240058066 0x1600280358c06)) (q (w 0x136412184a10e51 0x121423a82950dd2 0x7640f185eb06b2 0x157c287863508c6) (w 0xec47087870a2e 0xcc15580110bda 0x5c4458730807f 0x90c0b782770e52)))))) (q (q (q (q (q (w 0xa5401f82ad1136 0x13bc231801b000e 0x1e1c28b855f0a2a 0x442f6803b11c2) (w 0x1430180330556 0x200c2f84005806a 0xc026828b00aa 0xaac01e80530ace)) (q (w 0x1d92008c0050066 0x5e29c83670ed2 0x924321801904d9 0x442f684a3002e) (w 0xf241ec81df03b6 0x217a00cc033000a 0x13bc056809d0086 0x144428a85cf0656))) (q (q (w 0x14400b8765059a 0x9243cc85390a52 0x76c0ef80190d12 0x442f680050066) (w 0x663b288c4802f 0x644388773115d 0x11e423b86210a26 0xacc04c85590ab6)) (q (w 0x142518033002e 0x4614a80110bda 0x3604383510019 0x78c15882410ab1) (w 0x72c0d8800d0bd6 0xb42f8802704b2 0x15400e82830062 0x23c40208009012e)))) (q (q (q (w 0xc031804500be 0x6c01e80530ace 0x4430280330556 0xca006c0050c02) (w 0x342f6800508c2 0x1184300400d8c02 0xa2c00185ed000a 0x92001c033001a)) (q (w 0x121447085f108ea 0x78c2f5835902be 0x119c215800503b2 0x1a42f680330fa6) (w 0x1600886050006 0x6c04b806711c1 0x17b40028192801b 0xc03487d3001a))) (q (q (w 0x5e01980110c0a 0x5e40bf870d0449 0x13bc1c284e70dfa 0x1e1c00b85150516) (w 0x1f4c2f6800d000a 0x6c00180690856 0xe00886050066 0x16001800700d5)) (q (w 0x179c2d783930bf1 0x17f420980070e96 0x112006c0030c02 0x17b41d58605012e) (w 0x1c002800d0bf2 0xc2fe86010826 0x90c02a800a801b 0x6c12585890be2))))) (q (q (q (q (w 0x17f401985ed00a6 0x78c1ef400b8006 0xb40d4808b0bd6 0x242f880270062) (w 0x25c02a817f003a 0x114020805d00c6 0x14c2b3800b0c0a 0x1401985ed007a)) (q (w 0x3400185fd0556 0x38c476884e800b 0x1c2fc85fd06be 0x17da001c0050006) (w 0x162f6800300b2 0x8c30182ef0f6d 0x1c3401480390486 0x12c007802f01ee))) (q (q (w 0x1c2fb85fd0c02 0x215a005c0030036 0x172c009848d0b7a 0x1443c380fd0152) (w 0x12430183db000a 0x23842f880030bee 0x36c386817f0072 0x12c007802f043a)) (q (w 0xcc00585f70bfa 0x1407c80030036 0x17e4038806a8017 0x2c1c48005000e) (w 0x38c46f806e801b 0x342fb800f0bf2 0xc003800b0712 0x1194398400b800a)))) (q (q (w 0x62401b82a30bf6 0x7c010804b043a 0x16c07b80090056 0x3c00d804f002a) (w 0xc2fe85f70c0a 0x15c03640098016 0x3c02380e30052 0x41af85f700b6)) (w 0x2c2fc80090c0a 0x1407c8003000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h91 h114 h116 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612082 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 (R u91 Z1274 91) 121),Z2374,(R (R Z4138 u60 60) u124 124)⟩,⟨(R Z378 u16 16),Z1546,(R (R Z2858 u115 115) u117 117),(R Z378 u16 16)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1891 101),Z3337,(R (R Z589 u28 28) u44 44)⟩,⟨(R u20 Z942 20),(R Z2166 u122 122),Z3684,(R u20 Z942 20)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1391 91) u123 123),(R u15 Z2401 15),(R u65 Z71 65)⟩,⟨Z466,(R u91 Z1586 91),Z3105,Z466⟩,⟨(R u15 Z622 15),(R u37 Z1959 37),Z3454,(R u15 Z622 15)⟩,⟨(R u21 Z1078 21),(R Z2222 u123 123),Z3746,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1496,(R (R (R Z2460 u16 16) u44 44) u64 64),(R u36 (R u20 Z151 20) 36)⟩,⟨Z492,(R Z1654 u128 128),(R (R Z3181 u58 58) u64 64),Z492⟩,⟨Z719,(R u36 Z2016 36),Z3539,Z719⟩,⟨(R u21 Z1133 21),Z2329,Z3810,(R u21 Z1133 21)⟩⟩,⟨⟨Z284,Z1525,(R (R (R Z2776 u50 50) u53 53) u56 56),Z284⟩,⟨(R u15 Z517 15),(R u51 (R u36 Z1771 36) 51),Z3257,(R u15 Z517 15)⟩,⟨Z819,(R u57 Z2070 57),Z3619,Z819⟩,⟨(R u20 Z1194 20),Z2353,Z3882,(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1310 u28 28) u58 58),Z2382,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z403,Z1551,(R u57 Z2924 57),Z403⟩,⟨Z607,(R u37 Z1906 37),Z3395,Z607⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2170,Z3708,(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1423 91),Z2413,(R u65 Z115 65)⟩,⟨Z472,(R Z1603 u79 79),(R u57 Z3117 57),Z472⟩,⟨Z671,(R u37 Z1969 37),Z3491,Z671⟩,⟨(R u85 Z1104 85),Z2262,Z3758,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1504,Z2483,(R u36 (R u20 Z157 20) 36)⟩,⟨Z499,(R Z1658 u128 128),Z3194,Z499⟩,⟨(R u15 Z741 15),(R u36 Z2029 36),Z3566,(R u15 Z741 15)⟩,⟨(R u85 Z1156 85),Z2335,Z3830,(R u85 Z1156 85)⟩⟩,⟨⟨Z289,Z1532,(R u120 Z2793 120),Z289⟩,⟨(R u15 Z530 15),Z1809,(R (R Z3262 u123 123) u128 128),(R u15 Z530 15)⟩,⟨Z823,(R u121 Z2093 121),Z3641,Z823⟩,⟨(R u120 Z1217 120),Z2359,Z3886,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1331,Z2388,(R u1 Z45 1)⟩,⟨(R u1 Z417 1),(R u15 Z1561 15),(R u57 Z2928 57),(R u1 Z417 1)⟩,⟨Z613,(R u37 Z1911 37),Z3433,Z613⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3715,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),Z1447,Z2425,(R u65 Z126 65)⟩,⟨Z476,(R (R Z1630 u16 16) u64 64),(R u121 Z3138 121),Z476⟩,⟨Z700,(R u101 Z1985 101),Z3512,Z700⟩,⟨(R u85 Z1110 85),(R (R Z2275 u100 100) u124 124),Z3763,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1512,(R Z2487 u128 128),(R u36 (R u20 Z161 20) 36)⟩,⟨Z504,(R (R Z1737 u33 33) u50 50),(R Z3209 u122 122),Z504⟩,⟨(R (R u15 Z747 15) u16 16),(R u120 Z2047 120),Z3591,(R (R u15 Z747 15) u16 16)⟩,⟨(R u85 Z1167 85),Z2342,Z3873,(R u85 Z1167 85)⟩⟩,⟨⟨(R u15 Z305 15),Z1538,(R u114 Z2797 114),(R u15 Z305 15)⟩,⟨Z547,(R (R u36 Z1841 36) u52 52),Z3321,Z547⟩,⟨(R u20 Z894 20),(R u121 Z2106 121),Z3656,(R u20 Z894 20)⟩,⟨(R u120 Z1224 120),Z2366,(R (R Z3958 u60 60) u124 124),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1339 u122 122),(R u15 Z2392 15),(R u65 Z67 65)⟩,⟨Z460,(R u15 Z1573 15),(R u121 Z2942 121),Z460⟩,⟨Z617,(R u101 Z1939 101),Z3439,Z617⟩,⟨(R u85 Z1062 85),(R Z2217 u123 123),Z3721,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),(R u65 Z130 65)⟩,⟨Z481,Z1634,(R Z3155 u117 117),Z481⟩,⟨Z710,(R u101 Z1997 101),Z3521,Z710⟩,⟨Z1129,(R u101 Z2304 101),Z3787,Z1129⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1516,(R (R u114 Z2592 114) u122 122),(R (R Z191 u84 84) u100 100)⟩,⟨Z510,(R u114 Z1758 114),(R (R Z3233 u59 59) u64 64),Z510⟩,⟨Z815,(R u120 Z2057 120),Z3615,Z815⟩,⟨Z1182,Z2346,Z3878,Z1182⟩⟩,⟨⟨Z336,Z1542,(R u51 Z2824 51),Z336⟩,⟨Z565,(R u37 Z1873 37),Z3327,Z565⟩,⟨(R u114 Z928 114),(R (R Z2141 u44 44) u58 58),Z3665,(R u114 Z928 114)⟩,⟨(R u57 Z1242 57),Z2370,(R (R Z4121 u60 60) u124 124),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u91 Z1277 91) 121),Z2375,(R (R Z4165 u60 60) u124 124)⟩,⟨Z400,Z1547,(R u120 (R u116 Z2892 116) 120),Z400⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1895 101),Z3339,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u51 (R u20 Z943 20) 51),(R Z2167 u122 122),Z3689,(R u51 (R u20 Z943 20) 51)⟩⟩,⟨⟨Z88,(R (R u91 Z1392 91) u123 123),(R u15 Z2402 15),Z88⟩,⟨Z469,Z1588,(R u57 Z3106 57),Z469⟩,⟨(R Z643 u5 5),(R u37 Z1960 37),Z3456,(R Z643 u5 5)⟩,⟨(R u21 Z1080 21),Z2250,Z3747,(R u21 Z1080 21)⟩⟩,⟨⟨Z152,Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z152⟩,⟨Z496,(R Z1655 u128 128),(R Z3183 u58 58),Z496⟩,⟨Z720,(R u36 Z2018 36),Z3545,Z720⟩,⟨(R u21 Z1144 21),Z2330,Z3813,(R u21 Z1144 21)⟩⟩,⟨⟨Z286,Z1527,(R u120 (R u114 Z2790 114) 120),Z286⟩,⟨(R u15 Z519 15),(R u51 (R u36 Z1773 36) 51),(R (R Z3258 u123 123) u128 128),(R u15 Z519 15)⟩,⟨Z820,(R u57 Z2074 57),Z3620,Z820⟩,⟨(R u20 Z1199 20),Z2354,Z3883,(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1311 u28 28) u58 58),Z2385,Z35⟩,⟨Z404,Z1553,(R u57 Z2925 57),Z404⟩,⟨Z610,(R u37 Z1907 37),Z3399,Z610⟩,⟨(R (R u20 Z1012 20) u52 52),(R (R Z2191 u44 44) u59 59),Z3710,(R (R u20 Z1012 20) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1426 91),Z2414,(R u65 Z116 65)⟩,⟨Z473,Z1606,(R u57 Z3118 57),Z473⟩,⟨Z678,(R u37 Z1972 37),Z3508,Z678⟩,⟨(R u85 Z1106 85),(R (R Z2270 u100 100) u124 124),Z3759,(R u85 Z1106 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1506,(R Z2484 u128 128),(R u20 Z158 20)⟩,⟨Z501,Z1712,(R (R Z3205 u122 122) u128 128),Z501⟩,⟨(R u15 Z742 15),(R Z2035 u56 56),Z3569,(R u15 Z742 15)⟩,⟨(R u85 Z1157 85),Z2339,Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨Z293,Z1533,(R u120 Z2794 120),Z293⟩,⟨(R u91 Z541 91),(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z3263 u123 123),(R u91 Z541 91)⟩,⟨(R Z824 u79 79),(R u121 Z2096 121),Z3652,(R Z824 u79 79)⟩,⟨(R u120 Z1218 120),Z2361,(R (R Z3915 u60 60) u124 124),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1336 u122 122),(R u15 Z2389 15),(R u65 Z62 65)⟩,⟨(R u65 Z434 65),Z1562,(R u121 Z2939 121),(R u65 Z434 65)⟩,⟨Z614,(R u37 Z1913 37),Z3434,Z614⟩,⟨(R u21 Z1044 21),Z2200,Z3716,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1449 21),(R Z2432 u79 79),(R u65 Z127 65)⟩,⟨Z477,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z3143 121),Z477⟩,⟨Z702,(R u101 Z1986 101),Z3514,Z702⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3764,(R u85 Z1111 85)⟩⟩,⟨⟨Z172,Z1513,Z2488,Z172⟩,⟨Z505,(R u114 Z1755 114),(R (R Z3210 u122 122) u128 128),Z505⟩,⟨(R (R u15 Z748 15) u16 16),(R u120 Z2051 120),Z3602,(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1168 85),Z2343,Z3874,(R u85 Z1168 85)⟩⟩,⟨⟨(R u15 Z308 15),Z1539,(R u114 Z2798 114),(R u15 Z308 15)⟩,⟨(R u91 Z548 91),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3322,(R u91 Z548 91)⟩,⟨(R u20 Z897 20),Z2117,Z3658,(R u20 Z897 20)⟩,⟨(R u120 Z1228 120),Z2367,Z3959,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 Z1373 91),Z2394,(R u65 Z68 65)⟩,⟨Z462,(R u91 Z1580 91),(R u121 Z2943 121),Z462⟩,⟨Z618,(R u101 Z1940 101),Z3446,Z618⟩,⟨(R u85 Z1066 85),(R Z2219 u123 123),Z3722,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R (R Z2457 u16 16) u44 44),Z141⟩,⟨Z486,Z1640,Z3158,Z486⟩,⟨Z713,(R u101 Z1998 101),Z3522,Z713⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3789,(R u21 Z1130 21)⟩⟩,⟨⟨Z247,Z1517,(R (R (R u51 Z2615 51) u52 52) u59 59),Z247⟩,⟨Z512,(R (R Z1760 u97 97) u100 100),(R (R Z3234 u59 59) u64 64),Z512⟩,⟨Z816,(R Z2059 u100 100),Z3616,Z816⟩,⟨(R u20 Z1187 20),Z2348,Z3879,(R u20 Z1187 20)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1543,(R u120 Z2840 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1879 37),Z3328,(R (R Z586 u16 16) u28 28)⟩,⟨(R u114 Z929 114),(R (R Z2143 u44 44) u58 58),Z3666,(R u114 Z929 114)⟩,⟨(R u57 Z1245 57),Z2371,Z4122,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,Z2379,(R (R Z4166 u60 60) u124 124)⟩,⟨Z401,Z1548,(R (R u120 Z2909 120) u128 128),Z401⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3341,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u51 (R u20 Z946 20) 51),(R Z2168 u122 122),Z3696,(R u51 (R u20 Z946 20) 51)⟩⟩,⟨⟨(R u1 Z99 1),(R (R u91 Z1393 91) u123 123),Z2409,(R u1 Z99 1)⟩,⟨Z470,(R u91 Z1592 91),(R u57 Z3111 57),Z470⟩,⟨Z654,(R u37 Z1961 37),Z3460,Z654⟩,⟨(R u21 Z1083 21),Z2253,Z3749,(R u21 Z1083 21)⟩⟩,⟨⟨(R u20 Z155 20),Z1501,Z2470,(R u20 Z155 20)⟩,⟨Z497,(R Z1656 u128 128),(R (R Z3184 u58 58) u64 64),Z497⟩,⟨Z723,(R u36 Z2022 36),Z3563,Z723⟩,⟨(R u21 Z1145 21),Z2332,Z3816,(R u21 Z1145 21)⟩⟩,⟨⟨Z287,Z1529,(R u120 (R u114 Z2791 114) 120),Z287⟩,⟨Z521,(R u36 Z1774 36),(R (R Z3259 u123 123) u128 128),Z521⟩,⟨Z821,(R u57 Z2076 57),Z3632,Z821⟩,⟨(R Z1206 u56 56),Z2356,Z3884,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u58 58),(R u15 Z2386 15),(R u1 Z39 1)⟩,⟨Z405,(R u15 Z1556 15),(R u57 Z2926 57),Z405⟩,⟨Z611,(R u37 Z1908 37),Z3412,Z611⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3712,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),Z1432,Z2416,(R u65 Z117 65)⟩,⟨Z474,(R (R Z1627 u16 16) u28 28),(R u121 Z3132 121),Z474⟩,⟨(R Z694 u16 16),(R u37 Z1974 37),Z3509,(R Z694 u16 16)⟩,⟨(R u85 Z1107 85),(R (R Z2273 u100 100) u124 124),Z3760,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1507,(R Z2485 u128 128),(R u36 Z159 36)⟩,⟨Z502,(R u36 Z1723 36),(R (R Z3206 u122 122) u128 128),Z502⟩,⟨(R u15 Z743 15),(R u120 Z2045 120),Z3570,(R u15 Z743 15)⟩,⟨(R u85 Z1159 85),Z2340,Z3861,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z294 u69 69),Z1536,(R u120 Z2795 120),(R Z294 u69 69)⟩,⟨Z542,(R u36 Z1819 36),Z3317,Z542⟩,⟨(R Z826 u79 79),(R u121 Z2100 121),Z3653,(R Z826 u79 79)⟩,⟨Z1222,Z2362,(R (R Z3937 u60 60) u124 124),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1337 u122 122),Z2390,(R u65 Z63 65)⟩,⟨Z455,(R u15 Z1563 15),(R u121 Z2940 121),Z455⟩,⟨Z615,(R u101 Z1933 101),Z3436,Z615⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2201,Z3718,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1455 21),(R Z2434 u79 79),(R u65 Z128 65)⟩,⟨Z478,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z3144 121),Z478⟩,⟨Z705,(R u101 Z1995 101),Z3515,Z705⟩,⟨(R u85 Z1112 85),(R u37 Z2285 37),Z3784,(R u85 Z1112 85)⟩⟩,⟨⟨Z178,Z1514,(R u116 (R u114 Z2570 114) 116),Z178⟩,⟨Z506,Z1756,Z3211,Z506⟩,⟨(R (R u15 Z749 15) u16 16),Z2052,Z3613,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1171 85),Z2344,Z3875,(R u85 Z1171 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1540,Z2806,(R u15 Z309 15)⟩,⟨(R u91 Z554 91),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3323,(R u91 Z554 91)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2138 u44 44) u58 58),Z3660,(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1229 u84 84),Z2368,(R (R Z4047 u60 60) u124 124),(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u91 Z1389 91) u123 123),(R u15 Z2398 15),(R u65 Z69 65)⟩,⟨Z463,Z1583,(R u121 Z2944 121),Z463⟩,⟨(R u15 Z619 15),Z1957,Z3449,(R u15 Z619 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2220 u123 123),Z3724,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1490 85),(R (R (R Z2458 u16 16) u44 44) u64 64),(R u20 Z149 20)⟩,⟨Z488,Z1643,(R (R Z3179 u58 58) u64 64),Z488⟩,⟨Z714,(R u101 Z2000 101),Z3524,Z714⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3791,(R u21 Z1131 21)⟩⟩,⟨⟨Z258,Z1518,(R (R (R u51 Z2616 51) u52 52) u59 59),Z258⟩,⟨(R u15 Z513 15),Z1765,(R (R Z3236 u59 59) u64 64),(R u15 Z513 15)⟩,⟨Z817,Z2064,Z3617,Z817⟩,⟨(R u20 Z1188 20),Z2349,Z3880,(R u20 Z1188 20)⟩⟩,⟨⟨Z353,Z1544,(R u120 Z2841 120),Z353⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3331,(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z930 u81 81) u84 84),Z2161,Z3668,(R (R Z930 u81 81) u84 84)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2372,(R (R Z4130 u60 60) u124 124),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1305,Z2380,(R u65 Z25 65)⟩,⟨Z402,Z1550,(R u57 Z2923 57),Z402⟩,⟨Z606,Z1905,Z3393,Z606⟩,⟨(R u91 Z979 91),(R Z2169 u122 122),Z3707,(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1421 91),Z2411,(R u1 Z103 1)⟩,⟨Z471,(R u91 Z1597 91),(R u57 Z3112 57),Z471⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1962 37),Z3467,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1103 85),Z2256,Z3756,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1503,(R Z2482 u128 128),(R u36 Z156 36)⟩,⟨Z498,(R Z1657 u128 128),Z3193,Z498⟩,⟨(R u15 Z737 15),(R u36 Z2024 36),Z3564,(R u15 Z737 15)⟩,⟨Z1154,Z2333,Z3823,Z1154⟩⟩,⟨⟨Z288,Z1530,(R u120 (R u114 Z2792 114) 120),Z288⟩,⟨(R u15 Z525 15),(R u51 (R u36 Z1775 36) 51),(R (R Z3260 u123 123) u128 128),(R u15 Z525 15)⟩,⟨Z822,(R u57 Z2080 57),Z3635,Z822⟩,⟨Z1216,Z2358,Z3885,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1314 u28 28) u58 58),Z2387,(R u1 Z40 1)⟩,⟨(R u1 Z408 1),Z1557,(R u57 Z2927 57),(R u1 Z408 1)⟩,⟨Z612,(R u37 Z1910 37),Z3432,Z612⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3713,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1446 u84 84) u124 124),Z2420,(R u65 Z118 65)⟩,⟨Z475,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z3137 121),Z475⟩,⟨(R Z697 u16 16),Z1983,Z3510,(R Z697 u16 16)⟩,⟨(R u85 Z1108 85),(R (R Z2274 u100 100) u124 124),Z3762,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1511,(R Z2486 u128 128),(R u36 (R u20 Z160 20) 36)⟩,⟨Z503,(R u36 Z1727 36),(R (R Z3207 u122 122) u128 128),Z503⟩,⟨(R u15 Z744 15),Z2046,Z3589,(R u15 Z744 15)⟩,⟨(R u85 Z1166 85),Z2341,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1537,(R u114 Z2796 114),(R Z298 u69 69)⟩,⟨(R u91 Z546 91),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3318,(R u91 Z546 91)⟩,⟨Z883,(R u121 Z2102 121),Z3654,Z883⟩,⟨(R u120 Z1223 120),Z2365,Z3950,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1338 u122 122),(R u15 Z2391 15),(R u65 Z66 65)⟩,⟨Z459,(R u15 Z1569 15),(R u121 Z2941 121),Z459⟩,⟨Z616,(R u101 Z1936 101),Z3437,Z616⟩,⟨(R u85 Z1060 85),Z2203,Z3719,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1470,Z2435,(R u65 Z129 65)⟩,⟨Z479,Z1633,(R u121 Z3150 121),Z479⟩,⟨Z709,(R u101 Z1996 101),Z3517,Z709⟩,⟨Z1128,(R u37 Z2287 37),Z3786,Z1128⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1515,(R u116 (R u114 Z2583 114) 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z507,(R u114 Z1757 114),(R (R Z3232 u59 59) u64 64),Z507⟩,⟨Z814,(R u120 Z2053 120),Z3614,Z814⟩,⟨Z1180,Z2345,Z3876,Z1180⟩⟩,⟨⟨Z332,Z1541,(R u51 Z2823 51),Z332⟩,⟨(R u91 Z558 91),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3325,(R u91 Z558 91)⟩,⟨(R u114 Z927 114),(R (R Z2140 u44 44) u58 58),Z3661,(R u114 Z927 114)⟩,⟨Z1235,Z2369,(R (R Z4076 u60 60) u124 124),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u91 Z1390 91) u123 123),Z2399,(R u65 Z70 65)⟩,⟨Z465,(R u91 Z1584 91),(R (R (R u121 Z2945 121) u122 122) u123 123),Z465⟩,⟨(R u15 Z621 15),Z1958,Z3452,(R u15 Z621 15)⟩,⟨Z1076,(R Z2221 u123 123),Z3742,Z1076⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1493 85),(R (R Z2459 u16 16) u64 64),(R u36 Z150 36)⟩,⟨Z489,Z1653,(R (R Z3180 u58 58) u64 64),Z489⟩,⟨Z718,Z2011,Z3525,Z718⟩,⟨(R u21 Z1132 21),(R u101 Z2322 101),Z3792,(R u21 Z1132 21)⟩⟩,⟨⟨Z262,Z1519,(R (R (R u51 Z2618 51) u52 52) u59 59),Z262⟩,⟨Z516,(R u36 Z1770 36),(R Z3237 u59 59),Z516⟩,⟨Z818,(R u57 Z2067 57),Z3618,Z818⟩,⟨(R u20 Z1193 20),Z2351,Z3881,(R u20 Z1193 20)⟩⟩,⟨⟨(R Z375 u16 16),Z1545,(R u120 Z2842 120),(R Z375 u16 16)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1889 101),Z3333,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z936,(R Z2164 u122 122),Z3670,Z936⟩,⟨(R u121 Z1268 121),Z2373,Z4132,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
