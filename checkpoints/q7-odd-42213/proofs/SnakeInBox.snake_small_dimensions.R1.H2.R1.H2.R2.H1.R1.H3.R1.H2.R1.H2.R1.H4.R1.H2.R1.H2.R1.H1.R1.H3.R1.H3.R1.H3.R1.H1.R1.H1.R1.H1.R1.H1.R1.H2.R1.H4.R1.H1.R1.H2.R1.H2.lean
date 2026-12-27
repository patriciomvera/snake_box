import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 12819243183) (lf 16040714383) (lf 2056427)) (node (node (lf 900812293645844612) (lf 15435874339) (lf 900812293645844612) (lf 900812293645844612)) (lf 4094124083) (lf 47834259308566) (lf 1728691)) (node (node (lf 5838725143) (lf 15436636262) (lf 5838725143) (lf 5838725143)) (lf 1728707) (lf 69825498701915) (lf 9445881521099197104318)) (node (lf 1324083581831888902) (lf 468414498119122952) (lf 486445941139210276) (lf 3277119))) (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (lf 97318390276241) (lf 123709085556937) (lf 1957999)) (node (node (lf 26939175854089) (lf 14228455508) (lf 26939175854089) (lf 26939175854089)) (lf 8389107771) (lf 123709622509781) (lf 8523849851)) (node (node (lf 10404369013426366930962) (lf 15772221512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 117111478853765) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 11342766217) (lf 647245) (lf 495453140528414758) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 1597470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538661834789) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 139100905971885) (lf 6376104027) (lf 68727731888189)) (node (node (lf 279240221072211982) (lf 14362173526) (lf 279240221072211982) (lf 279240221072211982)) (lf 56629748359175) (lf 1843297) (lf 3277077)) (node (lf 1433763) (lf 1925327) (lf 57731273498697) (lf 3342687))) (node (node (node (lf 11208417415) (lf 1490979) (lf 11208417415) (lf 11208417415)) (lf 12282388631) (lf 119311307530437) (lf 1007715)) (node (node (lf 46732801187861) (lf 1491051) (lf 46732801187861) (lf 46732801187861)) (lf 105015844192430) (lf 68725987057749) (lf 69827243663423)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 7896134315035445444742) (lf 1859683) (lf 3195179)) (node (lf 12685025453) (lf 1695823) (lf 15638241449) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 15771762704) (lf 548883) (lf 548883)) (lf 16040452263) (lf 44535523123217) (lf 13429720636300764741676)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 12685107379) (lf 135804653084887) (lf 16712130775)) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (lf 55530505183301) (lf 53332690001951) (lf 17249067261)) (node (lf 100616656707719) (lf 119310502125765) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 797232803100295312) (lf 14027432081) (lf 13503516619794991923246)) (node (node (lf 97317584773257) (lf 15436415078) (lf 97317584773257) (lf 97317584773257)) (lf 4094074909) (lf 136904298930391) (lf 8523833403)) (node (node (lf 120409073885339) (lf 117661971955796) (lf 120409073885339) (lf 120409073885339)) (lf 125907840311429) (lf 140202833862875) (lf 3293443)) (node (lf 15637749925) (lf 647235) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 2617319431) (lf 15033171998) (lf 2617319431) (lf 2617319431)) (lf 32988906012708) (lf 14698602707) (lf 17248936169)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135011022429913260) (lf 4501428942933745877018) (lf 68727664771132)) (node (node (lf 10805805200) (lf 139652339056726) (lf 10805805200) (lf 10805805200)) (lf 98530627489893313900199942) (lf 53332622934096) (lf 3277083)) (node (lf 1925307) (lf 5436448837) (lf 15638257893) (lf 3342691))) (node (node (node (lf 1122313) (lf 1335363) (lf 1122313) (lf 1122313)) (lf 16577388711) (lf 118761551708356) (lf 811059)) (node (node (lf 117108525670547) (lf 17047142526) (lf 117108525670547) (lf 117108525670547)) (lf 4161241136) (lf 68725987057693) (lf 69827176546366)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 8634112179769926238370) (lf 3326251)) (node (lf 15906218149) (lf 6375989319) (lf 16712016041) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10469228572) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 53331750363153) (lf 15906676909)) (node (node (lf 918828892453707908) (lf 16912769148) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325083) (lf 122609976533143) (lf 17114783927)) (node (node (lf 1543675913) (lf 17046683715) (lf 1543675913) (lf 1543675913)) (lf 55531042086981) (lf 69825364451415) (lf 17249067233)) (node (lf 127005338427527) (lf 119310502125705) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 11289668610479358230546) (lf 15101206673) (lf 16040911023)) (node (node (lf 1204243) (lf 16912810108) (lf 1204243) (lf 1204243)) (lf 8389107741) (lf 136903762026697) (lf 16980598971)) (node (node (lf 270231922305826828) (lf 14227955796) (lf 270231922305826828) (lf 270231922305826828)) (lf 8412670170696942895236) (lf 140202699612375) (lf 3178761)) (node (lf 483373) (lf 876635) (lf 9076870068535266394310) (lf 3195229))) (node (node (node (lf 4765048839) (lf 1925150) (lf 4765048839) (lf 4765048839)) (lf 12148170917) (lf 1744981) (lf 17248886993)) (node (node (lf 5704425491) (lf 1491011) (lf 5704425491) (lf 5704425491)) (lf 4228243487) (lf 16846119067) (lf 139105067180221)) (node (node (lf 319523) (lf 15772418144) (lf 319523) (lf 319523)) (lf 127007486189767) (lf 141302345441489) (lf 3227941)) (node (lf 4094042157) (lf 7315497029) (lf 16712016103) (lf 3342697))) (node (node (node (lf 4899020805) (lf 14227767331) (lf 4899020805) (lf 4899020805)) (lf 16711606453) (lf 118761551593620) (lf 2023651)) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (lf 491568) (lf 68725718491165) (lf 141304358985951)) (node (node (lf 125906229469349) (lf 16644923512) (lf 125906229469349) (lf 125906229469349)) (lf 57729796874311) (lf 55531981545509) (lf 3326257)) (node (lf 3288719399) (lf 7449731087) (lf 1925227) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 1369121227842879504) (lf 14027448521) (lf 139104127590605)) (node (node (lf 113809185431687) (lf 1491112) (lf 113809185431687) (lf 113809185431687)) (lf 9224227824150620029082) (lf 9076798002144061571222) (lf 2039929)) (node (node (lf 180232) (lf 123158724870216) (lf 180232) (lf 180232)) (lf 97926681115943859833552900) (lf 52232641437727) (lf 17249018081)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 13221601413) (lf 1376286) (lf 13221601413) (lf 13221601413)) (lf 12550856883) (lf 6107603027) (lf 140203773452495)) (node (node (lf 3422740499) (lf 13087703092) (lf 3422740499) (lf 3422740499)) (lf 103916399665309) (lf 1117012018962530504) (lf 9372081034554964132026)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (lf 56630151028807) (lf 1144037465621479638) (lf 3178765)) (node (lf 1433773) (lf 1794253) (lf 9076870068535266164902) (lf 3342685))) (node (node (node (lf 13355786375) (lf 1376291) (lf 13355786375) (lf 13355786375)) (lf 12148056213) (lf 50583239802948) (lf 1071986469257216176)) (node (node (lf 5704491029) (lf 14362787926) (lf 5704491029) (lf 5704491029)) (lf 69823216607263) (lf 53332555816989) (lf 140754468946108)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 127007083520135) (lf 1153045214564909216) (lf 3227943)) (node (lf 3020201997) (lf 15906513101) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (lf 16644489396) (lf 47834326425623) (lf 2056403)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 680003) (lf 105181121517887267174711324) (lf 140203773386943)) (node (node (lf 6641602578041397330052) (lf 17047576702) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259970569) (lf 486445941139456068) (lf 3309875)) (node (lf 4228243495) (lf 14966972615) (lf 1007723) (lf 12214992912))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 16040468655) (lf 8781650092566125265038) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 15436374118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8254890043) (lf 51682885550102) (lf 1126035161941164210)) (node (node (lf 5838659591) (lf 876611) (lf 5838659591) (lf 5838659591)) (lf 1859779) (lf 53332690034719) (lf 9445881518900173848766)) (node (lf 100617059377319) (lf 468418346611163144) (lf 130307497681061) (lf 3326271))) (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (lf 11879686313) (lf 14027432137) (lf 69826438291535)) (node (node (lf 26939175837705) (lf 14362673238) (lf 26939175837705) (lf 26939175837705)) (lf 33539064504349) (lf 119311441764553) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 136352864600136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125907571875973) (lf 105785658228184424664121374) (lf 3227907)) (node (lf 15637749927) (lf 630851) (lf 468430992672604198) (lf 3342667))) (node (node (node (lf 1105927) (lf 13422362654) (lf 1105927) (lf 1105927)) (lf 33538661834773) (lf 14430150867) (lf 17248936173)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 139100905971869) (lf 6241869907) (lf 68726792364093)) (node (node (lf 423355409148067854) (lf 15772336214) (lf 423355409148067854) (lf 423355409148067854)) (lf 56630687948871) (lf 53332690051153) (lf 3277079)) (node (lf 1532079) (lf 1794243) (lf 66527500755017) (lf 3195235))) (node (node (node (lf 13355901063) (lf 1491107) (lf 13355901063) (lf 13355901063)) (lf 12819292327) (lf 119311307530389) (lf 1007699)) (node (node (lf 46732801122309) (lf 1925302) (lf 46732801122309) (lf 46732801122309)) (lf 139650796044462) (lf 53332555767837) (lf 69827243532351)) (node (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 6913040483) (lf 3244331)) (node (lf 15906250925) (lf 5436465223) (lf 136904835899593) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 53331750412305) (lf 13429788191944845393964)) (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 12685107355) (lf 122610110881943) (lf 16712130743)) (node (node (lf 118209782145159) (lf 16644595832) (lf 118209782145159) (lf 118209782145159)) (lf 55531042054213) (lf 69825498701903) (lf 141304359002337)) (node (lf 127005875314855) (lf 128106595147973) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 1466419) (lf 15101206729) (lf 13503584176538449985582)) (node (node (lf 6493974569610265067656) (lf 1376363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8389107765) (lf 136903762043081) (lf 114248139091603012690067514)) (node (node (lf 102265051635858) (lf 123159530176596) (lf 102265051635858) (lf 102265051635858)) (lf 125908377182341) (lf 123710025162959) (lf 3318163)) (node (lf 11879653513) (lf 745551) (lf 128108608413863) (lf 3277139))) (node (node (node (lf 4764803079) (lf 15301640222) (lf 4764803079) (lf 4764803079)) (lf 32988906012692) (lf 14430134419) (lf 17248936145)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 14967070931) (lf 563017030879117372)) (node (node (lf 15033704592) (lf 125359358771296) (lf 15033704592) (lf 15033704592)) (lf 98531217785703672605851654) (lf 6510329936) (lf 3326235)) (node (lf 1053944579064430754) (lf 6241787981) (lf 136904835916005) (lf 3178857))) (node (node (node (lf 1140924423) (lf 1597603) (lf 1140924423) (lf 1140924423)) (lf 105015642742935) (lf 118761551708308) (lf 679987)) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (lf 507964) (lf 68725718556749) (lf 69827176415294)) (node (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453701) (lf 1876069) (lf 3178801)) (node (lf 15906349229) (lf 7449731143) (lf 15638012073) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 17043571204103) (lf 17046683683) (lf 17043571204103) (lf 17043571204103)) (lf 16845889723) (lf 135804653068439) (lf 16577781975)) (node (node (lf 1476558856) (lf 17047249022) (lf 1476558856) (lf 1476558856)) (lf 55531042021381) (lf 52232909938719) (lf 17249050873)) (node (lf 127005875298439) (lf 119311039013061) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 12282405043) (lf 8265082710607389065360) (lf 17114718415)) (node (node (lf 1543675923) (lf 17047027838) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 136904298930377) (lf 17114816731)) (node (node (lf 88521223397525) (lf 15772319828) (lf 88521223397525) (lf 88521223397525)) (lf 8412670172895966150788) (lf 140202699579599) (lf 3211529)) (node (lf 876591) (lf 12175328519692063703106) (lf 9076870068535266394278) (lf 3244381))) (node (node (node (lf 9597689991) (lf 16643981342) (lf 9597689991) (lf 9597689991)) (lf 103915996995749) (lf 51132995625029) (lf 17248886961)) (node (node (lf 46732801122323) (lf 1597622) (lf 46732801122323) (lf 46732801122323)) (lf 8523341871) (lf 1126021967331868826) (lf 141304224653501)) (node (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (lf 113812943986823) (lf 123709622460577) (lf 3309861)) (node (lf 3288702989) (lf 7315628109) (lf 15638257865) (lf 3178861))) (node (node (node (lf 4899086345) (lf 14228414548) (lf 4899086345) (lf 4899086345)) (lf 16711606441) (lf 1761367) (lf 2023635)) (node (node (lf 117110136283269) (lf 14362001475) (lf 117110136283269) (lf 117110136283269)) (lf 1597507) (lf 105180088500219139439820828) (lf 141304358953199)) (node (node (lf 125905424130181) (lf 16912449643) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453641) (lf 59930430971973) (lf 3162419)) (node (lf 4228259887) (lf 4058707078566841466894) (lf 893035) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 12215091228) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 15101206735) (lf 139104127590573)) (node (node (lf 113811198713999) (lf 1376323) (lf 113811198713999) (lf 113811198713999)) (lf 1548349) (lf 9076770979996205891734) (lf 17249018073)) (node (node (lf 163848) (lf 125357748158536) (lf 163848) (lf 163848)) (lf 117111747322053) (lf 69825364418591) (lf 1157564759124410592)) (node (lf 11342766245) (lf 8560262138234951729288) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 11074183301) (lf 12080021534) (lf 11074183301) (lf 11074183301)) (lf 12282388627) (lf 5704933395) (lf 140203773452463)) (node (node (lf 5570224147) (lf 109963242962996) (lf 5570224147) (lf 5570224147)) (lf 139100906021045) (lf 1117015867454570696) (lf 2072701)) (node (node (lf 846763051944411276) (lf 123159664394326) (lf 846763051944411276) (lf 846763051944411276)) (lf 43435608825863) (lf 1144037465621479630) (lf 3244301)) (node (lf 1417379) (lf 1925325) (lf 9076870067985174806694) (lf 3211615))) (node (node (node (lf 10134610055) (lf 1376419) (lf 10134610055) (lf 10134610055)) (lf 103915996881045) (lf 50583239802900) (lf 1153052362329948336)) (node (node (lf 3556941829) (lf 15033876576) (lf 3556941829) (lf 3556941829)) (lf 11732696719070832476190) (lf 68725718605909) (lf 139105000063164)) (node (node (lf 1466531) (lf 15301697636) (lf 1466531) (lf 1466531)) (lf 127008023109831) (lf 1153045214564843680) (lf 3309863)) (node (lf 7315234853) (lf 15906480325) (lf 128108608430249) (lf 3342701))) (node (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (lf 16644489384) (lf 52232641372183) (lf 2056371)) (node (node (lf 2080563219) (lf 15301640259) (lf 2080563219) (lf 2080563219)) (lf 811075) (lf 105181121531399715324264476) (lf 9445881521099734106334)) (node (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729796874249) (lf 486445941139456036) (lf 3326259)) (node (lf 7449468967) (lf 16040714439) (lf 1941739) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 12819226791) (lf 1712209) (lf 68726792429645)) (node (node (lf 9887797121271134789636) (lf 1925155) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228341811) (lf 119311441748167) (lf 17114800375)) (node (node (lf 47830836371463) (lf 1925187) (lf 47830836371463) (lf 47830836371463)) (lf 1613893) (lf 53332690001999) (lf 9408965512754617893054)) (node (lf 96218610196615) (lf 468418346611146760) (lf 125909316706469) (lf 3350935))) (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 11879686289) (lf 15101206733) (lf 69826438291503)) (node (node (lf 44533509398537) (lf 15033761888) (lf 44533509398537) (lf 44533509398537)) (lf 68723570860085) (lf 136903762043093) (lf 8389615675)) (node (node (lf 102814874558611) (lf 138551887888456) (lf 102814874558611) (lf 102814874558611)) (lf 125908377247941) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 11879653541) (lf 745549) (lf 495453140528185382) (lf 3178833))) (node (node (node (lf 1006706695) (lf 14227767326) (lf 1006706695) (lf 1006706695)) (lf 29140480991253) (lf 14698586323) (lf 16040960209)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 139100905906333) (lf 8255152219) (lf 68727664902236)) (node (node (lf 423372451913842702) (lf 136353804124246) (lf 423372451913842702) (lf 423372451913842702)) (lf 47834057990151) (lf 53332622934096) (lf 3293463)) (node (lf 1925295) (lf 1053962173398220994) (lf 66527500738633) (lf 3228003))) (node (node (node (lf 13356032135) (lf 548899) (lf 13356032135) (lf 13356032135)) (lf 12819292311) (lf 117112149942421) (lf 1007667)) (node (node (lf 83418980840616371454885892) (lf 16644489336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228358193) (lf 68725987057741) (lf 69826438225983)) (node (node (lf 10773132750418740527108) (lf 15435915366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8486466154191170060422) (lf 106993846205060452603936802) (lf 3260715)) (node (lf 12684992677) (lf 6376005711) (lf 128108474212521) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 53331750395977) (lf 16980484325)) (node (node (lf 112711552966797) (lf 16644333688) (lf 112711552966797) (lf 112711552966797)) (lf 16845873339) (lf 119311441649815) (lf 17114783975)) (node (node (lf 100065692762246) (lf 16912449603) (lf 100065692762246) (lf 100065692762246)) (lf 46734143692805) (lf 53332689936415) (lf 17249067257)) (node (lf 127004935774343) (lf 110514274869385) (lf 1062977070778040516) (lf 3293509))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 3959857203) (lf 123709085524113) (lf 17114718439)) (node (node (lf 7674638247921714299016) (lf 1925288) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009373) (lf 123709622493385) (lf 17114833147)) (node (node (lf 119859250946194) (lf 125358553464916) (lf 119859250946194) (lf 119859250946194)) (lf 7822338331541218279556) (lf 140202833862871) (lf 3326211)) (node (lf 8560081976655523119240) (lf 876623) (lf 127008828350631) (lf 3342675))) (node (node (node (lf 2617434119) (lf 15435874334) (lf 2617434119) (lf 2617434119)) (lf 29140413874196) (lf 14698569875) (lf 15906709713)) (node (node (lf 1946329107) (lf 138550545711156) (lf 1946329107) (lf 1946329107)) (lf 4228341791) (lf 16846151899) (lf 68726725247036)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 98531217821735768159698950) (lf 6510313552) (lf 3178789)) (node (lf 1417261) (lf 7315529805) (lf 128108608659657) (lf 3211625))) (node (node (node (lf 4899020807) (lf 13422362659) (lf 4899020807) (lf 4899020807)) (lf 9076653868811560468630) (lf 972894631594852500) (lf 67076786634802)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (lf 4161241136) (lf 51132995575837) (lf 69826371108926)) (node (node (lf 125905692598437) (lf 139653412798566) (lf 125905692598437) (lf 125905692598437)) (lf 57729259987013) (lf 57731139264581) (lf 3211569)) (node (lf 8707709976289488437388) (lf 5302181903) (lf 136904835670185) (lf 3342715)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 3288719377) (lf 12396644407632502292496) (lf 16980484269)) (node (node (lf 25839664226311) (lf 17046986878) (lf 25839664226311) (lf 25839664226311)) (lf 12550824091) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 180244) (lf 116561655005256) (lf 180244) (lf 180244)) (lf 97926090784102505085681668) (lf 69825364451359) (lf 141304224751841)) (node (lf 6715398561535624495238) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3293511))) (node (node (node (lf 13221568645) (lf 286750) (lf 13221568645) (lf 13221568645)) (lf 12550840499) (lf 1728595) (lf 17114718383)) (node (node (lf 1812111379) (lf 12215287860) (lf 1812111379) (lf 1812111379)) (lf 68723570810909) (lf 1008925627905638600) (lf 17114816699)) (node (node (lf 103914654638235) (lf 136353669906516) (lf 103914654638235) (lf 103914654638235)) (lf 1630279) (lf 9371954918371161194702) (lf 3227913)) (node (lf 876603) (lf 1695949) (lf 8781695141208057757862) (lf 3277149))) (node (node (node (lf 10134560903) (lf 16912449566) (lf 10134560903) (lf 10134560903)) (lf 12685058213) (lf 51132995624981) (lf 1153052362330144976)) (node (node (lf 1946329093) (lf 13423263816) (lf 1946329093) (lf 1946329093)) (lf 8523341855) (lf 53332555817045) (lf 140754468946156)) (node (node (lf 811043) (lf 138553498501216) (lf 811043) (lf 811043)) (lf 127008023060679) (lf 1153045214564909264) (lf 3326245)) (node (lf 7315267629) (lf 3984911095072614285324) (lf 15638257833) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 14362001443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16711590057) (lf 52232641470535) (lf 2023603)) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (lf 565315) (lf 105181121531399715726983196) (lf 141304358756543)) (node (node (lf 125906229502117) (lf 16913358972) (lf 125906229502117) (lf 125906229502117)) (lf 57729259986953) (lf 57731139018789) (lf 3227955)) (node (lf 3288719375) (lf 14027448519) (lf 909419) (lf 11275468816)))) (node (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (lf 11879702697) (lf 123709085573265) (lf 139104127393965)) (node (node (lf 113261375774854) (lf 1597608) (lf 113261375774854) (lf 113261375774854)) (lf 4094124085) (lf 9076798002144061472918) (lf 1153058410315186392)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 69825364353055) (lf 3162371)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1490974) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 6107619411) (lf 131407143362735)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 139100906021021) (lf 1117015867454554312) (lf 68727732019293)) (node (node (lf 846764701413179532) (lf 125358687682646) (lf 846764701413179532) (lf 846764701413179532)) (lf 56630687899719) (lf 1144037465621446862) (lf 3293455)) (node (lf 1532077) (lf 1695939) (lf 1908841) (lf 3244383))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 846776247694688404) (lf 46734747664404) (lf 1153052362061512880)) (node (node (lf 5704425477) (lf 15302312036) (lf 5704425477) (lf 5704425477)) (lf 140200551866551) (lf 68725718605853) (lf 140754468831420)) (node (node (lf 1859747) (lf 15772450916) (lf 1859747) (lf 1859747)) (lf 118211393151111) (lf 9445746397715736690848) (lf 3326247)) (node (lf 7315365933) (lf 13758931085) (lf 16712016101) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 15301640227) (lf 110512261111941) (lf 110512261111941)) (lf 16644473000) (lf 51682885648454) (lf 1859795)) (node (node (lf 5838659603) (lf 15302418532) (lf 5838659603) (lf 5838659603)) (lf 1614019) (lf 1826911) (lf 9445881521099734106302)) (node (node (lf 8412526040113556504708) (lf 139654620758136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 468418346611163204) (lf 468429893160960036) (lf 3178813)) (node (lf 7449600047) (lf 13893165199) (lf 1958123) (lf 13087408144))))) (node (node (node (node (node (lf 548871) (lf 126453501706256) (lf 548871) (lf 548871)) (lf 11745419407) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 122610110881991) (lf 16712130791)) (node (node (lf 10256777031044682629126) (lf 1597547) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 46734412161093) (lf 69825498701911) (lf 141304359002361)) (node (lf 127005338443943) (lf 114912455614661) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 11879653521) (lf 123709085556881) (lf 69826438094895)) (node (node (lf 216182128902242312) (lf 15302197348) (lf 216182128902242312) (lf 216182128902242312)) (lf 4094074925) (lf 123709622509769) (lf 8523833435)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 117111747289221) (lf 123710025195735) (lf 3260675)) (node (lf 11342749833) (lf 876621) (lf 495452590436827174) (lf 3211601))) (node (node (node (lf 1543577607) (lf 14362001438) (lf 1543577607) (lf 1543577607)) (lf 33538661720085) (lf 14295916691) (lf 16040960177)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 851282596235411612) (lf 6376087635) (lf 68727664902204)) (node (node (lf 123705863938193) (lf 138552827412566) (lf 123705863938193) (lf 123705863938193)) (lf 56630687883271) (lf 6510329948) (lf 3244315)) (node (lf 1532067) (lf 1679437) (lf 1621353597059760200) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 1597475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282290327) (lf 119311307415701) (lf 811091)) (node (node (lf 99516339626131) (lf 16912924796) (lf 99516339626131) (lf 99516339626131)) (lf 4161241136) (lf 53332555702301) (lf 69827176546398)) (node (node (lf 10773348923200854310916) (lf 15772467302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486466157489704943750) (lf 15504023779) (lf 3309867)) (node (lf 11611185293) (lf 7449747535) (lf 16712016073) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 53331750395921) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325107) (lf 135804653068487) (lf 17114783959)) (node (node (lf 117657878806662) (lf 16913031292) (lf 117657878806662) (lf 117657878806662)) (lf 55530236715013) (lf 69825498701855) (lf 141304358969569)) (node (lf 127005875364007) (lf 119311039013063) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (lf 3557187603) (lf 14027399313) (lf 16040911055)) (node (node (lf 7674638256168252833928) (lf 16644374648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107757) (lf 136904298930389) (lf 16980599003)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 8412634141899923931268) (lf 140202833862863) (lf 3350935)) (node (lf 385069) (lf 745539) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 4764917767) (lf 876574) (lf 4764917767) (lf 4764917767)) (lf 32988905898004) (lf 8043744303020015894674) (lf 17248919761)) (node (node (lf 3556941843) (lf 139650057355316) (lf 3556941843) (lf 3556941843)) (lf 8523341883) (lf 14698569883) (lf 141304224768189)) (node (node (lf 303139) (lf 15033262176) (lf 303139) (lf 303139)) (lf 118211393167559) (lf 123710025113761) (lf 3195173)) (node (lf 3288703013) (lf 6241755205) (lf 128108608659625) (lf 3228009))) (node (node (node (lf 1140924421) (lf 13423108168) (lf 1140924421) (lf 1140924421)) (lf 12282405033) (lf 117112082825364) (lf 2056439)) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (lf 507952) (lf 68725718556701) (lf 141304358985967)) (node (node (lf 99517145063557) (lf 16643981419) (lf 99517145063557) (lf 99517145063557)) (lf 40136939708425) (lf 59930162520101) (lf 3244337)) (node (lf 1433647) (lf 7449862223) (lf 9150634525732254580904) (lf 9663922192)))) (node (node (node (node (lf 1335431) (lf 11275567132) (lf 1335431) (lf 1335431)) (lf 3288702993) (lf 123709085573321) (lf 15906480301)) (node (node (lf 9961593105863934074886) (lf 12080971828) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16845856923) (lf 8191327264458147414166) (lf 16577650871)) (node (node (lf 1476558856) (lf 117661166649416) (lf 1476558856) (lf 1476558856)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 17249050849)) (node (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 1892455) (lf 3342663))) (node (node (node (lf 11074117765) (lf 1335326) (lf 11074117765) (lf 11074117765)) (lf 12148170899) (lf 5839167571) (lf 16040714415)) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (lf 95509714816837451367415836) (lf 1117015867454570708) (lf 16846119099)) (node (node (lf 103914654638229) (lf 138552693194836) (lf 103914654638229) (lf 103914654638229)) (lf 47834058006599) (lf 1008928926708973774) (lf 3293449)) (node (lf 10994736881380318609442) (lf 1679555) (lf 9076843046387410583718) (lf 3293533))) (node (node (node (lf 11208302727) (lf 17046683678) (lf 11208302727) (lf 11208302727)) (lf 12685058197) (lf 51132995510293) (lf 1153052362330144944)) (node (node (lf 3557007381) (lf 14228570196) (lf 3557007381) (lf 3557007381)) (lf 69823216705567) (lf 68725987057755) (lf 1153060609606910140)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 118210990497927) (lf 1013431976446263456) (lf 3211559)) (node (lf 4094009381) (lf 14027432133) (lf 136904835915977) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 14362632278) (lf 92918464454791) (lf 92918464454791)) (lf 12215287976) (lf 52232641470487) (lf 2056419)) (node (node (lf 954862087049461892) (lf 15033172035) (lf 954862087049461892) (lf 954862087049461892)) (lf 581699) (lf 105181121531399715726917660) (lf 140204578824415)) (node (node (lf 125906229436549) (lf 17046683755) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 59930162274341) (lf 3277107)) (node (lf 7449485359) (lf 14966989007) (lf 876643) (lf 98965710602256)))) (node (node (node (node (lf 873787397950718084) (lf 13087506460) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702673) (lf 14027448465) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 13423149128) (lf 1187857) (lf 1187857)) (lf 4094124061) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 10404224882845128286226) (lf 13422649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 125908377215173) (lf 105785658228184424664186958) (lf 3187075)) (node (lf 11879653543) (lf 8560262142083443753096) (lf 495453140528414790) (lf 3260747))) (node (node (node (lf 13221798021) (lf 548894) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 5839151123) (lf 140203773255855)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 103915996946589) (lf 1794139) (lf 68727732019261)) (node (node (lf 52231030431767) (lf 126458199326806) (lf 52231030431767) (lf 52231030431767)) (lf 47833655336967) (lf 1144036915530088654) (lf 3326223)) (node (lf 1925293) (lf 1794255) (lf 66527500755045) (lf 3318163))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 12282388647) (lf 50583239688212) (lf 1153051262549885104)) (node (node (lf 5704687637) (lf 15436529766) (lf 5704687637) (lf 5704687637)) (lf 140200551833775) (lf 53332555767885) (lf 2089087)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 127008023044231) (lf 1153045214162190496) (lf 3162411)) (node (lf 11879686309) (lf 1062963875027648652) (lf 15638241481) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 15302156388) (lf 110512261177481) (lf 110512261177481)) (lf 4228358203) (lf 51682885648406) (lf 1859763)) (node (node (lf 2080563207) (lf 15435874371) (lf 2080563207) (lf 2080563207)) (lf 1630403) (lf 53332690034775) (lf 9445881521099733975230)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 360328107062231048) (lf 486444291670442020) (lf 3211583)) (node (lf 11879702695) (lf 16040845519) (lf 1925347) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f2355c5f90d55 0x141423e4981867a 0x37c08a49838686 0x261e35086ea930b) (w 0x11624c4c43708fd 0x1baa4c5c6c50cc6 0x176c1cc498d8cc6 0x26462848482931f)) (q (w 0x12524c9c0df0495 0x151a4cac68f0a66 0x19fc2d9499789ca 0x26405649998cea) (w 0xb82048c3c50122 0x26637d87010d22 0x266e33986790df5 0x11ac306803d065d))) (q (q (w 0x111435786d508d2 0x4cc05f812a933b 0x4f4145812c933f 0x1cc08c49a18272) (w 0x2696335847e9347 0x11ac01e80e9003d 0x19e423549a788d2 0x1ab436a49a98daa)) (q (w 0x26b621b845a9357 0xd8a4d7c68f0931 0x26c624b84990d26 0x12724d9c6a10d91) (w 0xd3c24bc4970ce6 0xc84236449d8a56 0x92a4dbc0f3136b 0x26e633582a901ae)))) (q (q (q (w 0x65a4c8c1011321 0x26aa4ddc20504c6 0x158c2cf49bd8e0e 0x22ec25888bc937f) (w 0x18344d549c19196 0x270e45988b1114e 0x1b624e2c7eb0f35 0x10dc23e49c78d5a)) (q (w 0x1ab416086d89393 0x19a4e6c70b1397 0x199c23e49cf86ae 0x274e333857c93a3) (w 0x16da4eac60d0b19 0xd5424d49d786aa 0x276e35086e693b3 0x11f44eec6630dcd))) (q (q (w 0x278618d846893bf 0x1ba24f1c43708b9 0x25740e549e58d42 0x279e0ab816902e2) (w 0x252a4f4c70b138d 0xc6c23849eb8b7e 0x27be16582ee93db 0x199411686e705b5)) (q (w 0x27ce30686dc93e3 0x1e82395c72b0e89 0x6dc1d987670f7e 0x17f431a81ca8e8b) (w 0xfb41f889de93eb 0xfc61ab801e87db 0x1da24efc29b0db1 0x11aa3b4c1b70e5e))))) (q (q (q (q (w 0x19a42be49f78886 0x27ee16186d893f3 0xe724fec6b10395 0x7a4ffc39b07ae) (w 0x1b72485c88d1216 0x3a42384a018c26 0x1a542dc4a038636 0xb740e54a058316)) (q (w 0xfc617f83f0940f 0x1baa504c6030db9 0x183432a4a0b8d4e 0x283e35784d2941b) (w 0x6da508c66b08b9 0xfec32047678ece 0x28561ed86549427 0x49e226812709a5))) (q (q (w 0x285e30a82230cbd 0x7a50cc98d08fd 0x152a420c8371082 0xd4448b4a1b8a1e) (w 0xaa41254a1d86b6 0x228c0c588d8943f 0xc6c07784709443 0x111422383c5003e)) (q (w 0xaac4d94a23934e 0x289e0c588a0944b 0x1a0a514c31f0b21 0x19ac1254a2b8d6e) (w 0x28be15586c8945b 0x28c61d989c50fb9 0x28d61698a338c52 0xbfc1b08443134d)))) (q (q (q (w 0xdf24d3c06502b2 0xb541774a37860a 0x28ee35686fa9473 0x1d8c51ec7e70e45) (w 0xb040e54a3f8016 0x28f43ce4a418576 0x18a251ec3b30016 0x1a844c386e705a6)) (q (w 0x29163f3879c9487 0x1b1a523c6610af5 0x141c23e4a498536 0x293618584589497) (w 0x1632527c4371495 0xb140e54a518c32 0x1cbc3964a53857a 0x1cbe11b80c88e5b))) (q (q (w 0x116452ac6670af1 0x296630186c494af 0x1adc52dc2390d05 0x297e35086c494bb) (w 0x116a530c6af0d05 0x72a531c4e301c2 0x1abc35883c50c3a 0x299652986dd0db2)) (q (w 0x151a533c15f0499 0x29ae27e8a6989c2 0x20f2536c30b08bd 0xaac1254a6f9322) (w 0x138451788b494e3 0xfd430b83c494e7 0x29d617f865d0cae 0x8140ca827514e5)))))) (q (q (q (q (q (w 0x29ac37d87030d3e 0x16bc03281590d0e 0x29ce27e854694d7 0x29de27082630e06) (w 0x29e632e81e30ca9 0x16bc3438a7714d5 0x81413182e094d7 0xfe437d87030d6a)) (q (w 0x24a434e84b106c2 0x1a7253bc06505fe 0x29f63818a7b890e 0xb841498a7b0df5) (w 0x29dc53e820504c6 0x29ee252869c94ef 0x22d453fc2ab05d5 0x2a0e51388d69503))) (q (q (w 0x1bf41fc86b30a6d 0x132c29b4a858e06 0xa3c37d868307f2 0x81413182e10526) (w 0x1a1c53b8473150a 0x16b42d785ab0a82 0x195453c861e851f 0x2a161c7865c94ef)) (q (w 0x2a1e0ff819f0329 0x72a147ca6b051d 0xaac1784a6b8d6a 0xd841fa865c9513) (w 0xbc2545c2ff150a 0xfd432e8a8d8426 0x2a12547c5af0b56 0xaac5478361151a)))) (q (q (q (w 0x19417f86991382 0x1972542c5af0b56 0x225c546ca890426 0x2a141b4836107ea) (w 0x19417f889904e2 0x16ac2d786870d3a 0x2a140cf8a8a950b 0x1a1c34e85af00ca)) (q (w 0x29ec5414a858b56 0x2a0e2d58687150a 0x195a542c0f90231 0x36440c4a8f8c06) (w 0x2a4e202854c9523 0x67c4678a8f14bd 0x13842d785ab04ea 0x138451288e8951f))) (q (q (w 0x2a547ca8f0316 0x22ca391c7250e46 0x1c96541828f151e 0x2a56126866b08b5) (w 0x2a0c2708a250e49 0x134626880c88e4b 0x5dc341801f0d72 0x7140e1825104b2)) (q (w 0x5640ca88b5152f 0xf6430f4a998d76 0x2a6e0ff86570cba 0x225c13881950372) (w 0x2a7635d8159115a 0x5e41dc81bd0d71 0x9c419686831192 0x163454c803f04be))))) (q (q (q (q (w 0x1a8436286030b1e 0x262a54cc6bb02b2 0x163c2c88603060a 0x9c40ca8a97153f) (w 0x1aec0ac8a99119e 0x121424684e108a2 0x1a1c17f869d096a 0xda422885ad0a82)) (q (w 0x2a0c5478725153a 0x1942d585af051e 0x2a7614d86c8952f 0x22fc550c9911075) (w 0x2a8e19a88bb06aa 0x6540dc81c51535 0x1c9454b8aa304e2 0x5641478a83151e))) (q (q (w 0x16ac2d786bb00ca 0xe2452c858c952f 0x13842288541096a 0x121454c4a9b8d42) (w 0x22cc54d8355091a 0x2a3c392869d152e 0xa3c541845109c2 0x16ac032868705fe)) (q (w 0x1124515428f8b5a 0x22ec18588c28e4b 0x138451788969507 0x2a5e3b487e4951f) (w 0x101454cc6030cb1 0x2a8e07c81149537 0x2a9646e830b11a9 0x2a3c553c2711131)))) (q (q (q (w 0x9d445a4a8f8d42 0x1a845178a8f0316 0xf443624a8f89c2 0x2aae20286589553) (w 0x62c44f830b114d 0x32c22f4aad954a 0x2ac60c381ca955f 0x6da559c2cb0dd1)) (q (w 0x1c344594a3f947e 0x2ade332824a956b 0x28be51782ab01be 0x8f43414ab9912e) (w 0x13845174abb8d6a 0x2afe38688ce957b 0x1c123b1c763036d 0x198c3624ac18596))) (q (q (w 0x62c4744ac388b6 0x19842bc4ac59166 0x1e763ce83b2958f 0x2b2615f82b90395) (w 0x1164565c6630d91 0x2afc13a8ab4959b 0x2a3e1478abd151e 0xc2c567c0df08bd)) (q (w 0x6543588a5a95a3 0x29e40ff819f0396 0xb82569c1590cba 0x1a408d4ad5837a) (w 0x2b66508824c95af 0x20256dc50f1071 0x37c1264add8066 0x117c3068aac95bf))))))) (q (q (q (q (q (q (w 0x206c0cf84e30cae 0x37c471871314ca 0x62c0c3815905fe 0x16ac2d7835506b6) (w 0x1834541845e955b 0x206432b84e301b2 0x23243898a65033e 0x16ac0ac82ff155a)) (q (w 0x61c1ad83550b5e 0x37c5484aad84ea 0x2b8604481ec9523 0x1fd2571c09d0159) (w 0x186c2c74ae580e6 0x29d40f086dc95cf 0x1ac41e281cb0c3a 0x97c34186010d5e))) (q (q (w 0x26c40ac82ff0d36 0x16ac032868705fe 0xd6c1aa85ad0b5e 0x1c4c34e461d831e) (w 0x1872242c4851363 0x12144d88487091a 0x2ab444c85ab0d0e 0x187633286ea890b)) (q (w 0x1c7638f871d0015 0x1c7e473818b1161 0x151a242ca8f090a 0x37c4d64aad89c6) (w 0x120a575c4e115d3 0x18045354aed81f2 0x53c0a98ade94d7 0x1c7e547871e95df)))) (q (q (q (w 0x2b12547c18b1165 0xcd421b8a4b0e0e 0x32c08a4a219442 0x1214510871e95e3) (w 0x2bce35686fc9443 0x9d440d8a631169 0x1bf4102819514ca 0x10dc52588e90d5a)) (q (w 0xcd417f88d911c6 0xd442d7806502b2 0x1c7c510869d096a 0x114424285ab0d0e) (w 0x5645434a658a82 0x228c52788b2950f 0x62c1318af3066a 0x1c7c51085af14ca))) (q (q (w 0x1202242c4850d0e 0x138c40d471f886e 0x2996080883c9443 0x226257ac4b106c1) (w 0xb1a57bc187031e 0xb3c54b4af983d6 0x1b9c37581fd0c52 0x2bee038811a952f)) (q (w 0x2b4e56984351495 0xd841e083f51166 0x2bcc239833505fe 0x1940ac819504c6) (w 0x24cc569893895fb 0xcd457e84b1071e 0x2bcc34e84850b5a 0x56457b819504c6))))) (q (q (q (q (w 0x1a1c2d785ab00ca 0x1a742398a8a95a7 0x16bc0328ad3033e 0x235a569c5ab0d0e) (w 0x29ec46b4afd890a 0x1940c5819f1516 0x1a1c34e84850b5e 0x12944514a8b8b56)) (q (w 0x12145698a8b1142 0x2a2e2d586870d3a 0x12162428a2715f9 0x27da513c2d51079) (w 0x1c4c5454ad3894a 0x2bf613a8aa69517 0x46a57fc32b0b21 0x1a7c5604b0181b6))) (q (q (w 0x2c0e27e854a9583 0x29be46c833514dd 0xbfc1b084b11445 0x20f2511c06502b2) (w 0x19943644b058a12 0x29ba584c24b160f 0x8ac1254a6f86b6 0x111435986831617)) (q (w 0x2c1c06b8a70961b 0x269a538c2ab09d2 0x269e5118355094a 0x238c5378a711036) (w 0x288e2428a8b11ce 0x452537c50910a9 0x40441c4b07819e 0x2c462748816961f)))) (q (q (q (w 0x22c2589c32b08e1 0x2c56511818b1516 0x18044d38b110a8d 0x97c24c868309fa) (w 0xd6c252844304ce 0x62c24285ad0d0e 0x2042588cb151446 0x26444514b178276)) (q (w 0xb2c1754b199072 0x2c76065846e9637 0x141c4594b1f8496 0x1a8455a4b219146) (w 0x2ad658a82ab0d92 0x2c8e223823b0d05 0x1e6c3f587dd1485 0x22ac4598b210766))) (q (q (w 0x139426b870d1136 0xf842cb8b15156a 0x290e57e889706b6 0x22d255ac5091075) (w 0x290c0c58a239446 0x9cc4584a4395fa 0xa3c593c8e7164b 0x2bd2147ca8b1486)) (q (w 0x290e17f869d14f6 0x2afa57ac273112d 0x233427482b11366 0x2c4446489a71032) (w 0x2bf454582ff06c2 0x16ac242828f1486 0x288a55fc68700ca 0x2bf444b4a2395fa)))))) (q (q (q (q (q (w 0x288c594c2731623 0xf145868b209657 0x1a4202839f0636 0x13a408d854d0a8e) (w 0xd542d682ff01ae 0xa3c1558a2304e6 0x16ac3438abf0962 0x269c40b8b2b090a)) (q (w 0x12141478a2304e6 0xa3e5118273115a 0x2bf41478b151199 0x1c4c32e428f9516) (w 0x16b621b8a62890b 0x1a0a4d3c4430931 0x1eea14ac297052a 0x14944e2c3b3138a))) (q (q (w 0xb2614582c88a4b 0x1a741b084b31149 0x288e53e870307f2 0xbfc0ac8195040a) (w 0xb2c5404a7d80ca 0x12cc1b083f90e06 0x239c34e82ff11b6 0x1a72540c0650d5a)) (q (w 0xfe41b08a8b8966 0x29f413a8a810df6 0x16bc34385ab051e 0xa3c46d806505fe) (w 0x2afe29688da9503 0x29aa57ec2ab0d8d 0x1bec30086b314ea 0x61c5408159157e)))) (q (q (q (w 0x1943438a8714fa 0x29f614785af0b56 0x29f40c582631445 0x16ac03282ff0d0e) (w 0x23a42d5c28f0b5e 0x163a2d5c5ab151e 0x11c2511c59107b6 0x110c2364a7d860a)) (q (w 0x2a3e15882f09503 0x1c3c452818b11b5 0x16ae14785ab158a 0x2afe28d82d50dd5) (w 0x26b2562c4ef0d91 0xf6432b4b0d89de 0x5c0874b158cba 0x146c2414b2b8036))) (q (q (w 0x199c2cf4b2d867a 0x36440d4b2f8902 0x2c3606c8b0c9663 0xb8a599c4ef08b5) (w 0x2cde0dc8b35837a 0x1a1c2e585670b6d 0x3c006810e9673 0x2cf629584949677)) (q (w 0x2cfe22485270929 0x1a5c084844b0935 0x2d0e084890a9683 0x21125a2c10110a9) (w 0x158c2d04b478202 0x1e263f587889693 0x1d12562c6a11589 0x168a5a5c6230c4a))))) (q (q (q (q (w 0x159c2d94b4d8cce 0x2d46210855e969f 0x157620d852b0ab9 0x120a5a9c5270ab1) (w 0x12844d34b55867a 0x2d5e31085b0934f 0x81413580610329 0x2d6630686d684d7)) (q (w 0x16da5adc51b130d 0x146c4c44b5d80b2 0x2d8633b86fc96bf 0x2d8e2ef842b0cb9) (w 0x16ca396c72d0015 0x149c24b4b658d1a 0x172434985b696cf 0xb7c5034b698ace))) (q (q (w 0x2dae29689ae940f 0x2b125b6c28d0d05 0x158c2d14b6f8562 0x2afa5b9c33d16e3) (w 0x174c1ce4b758d42 0xc742c64b778856 0xcd45ab4b798c1e 0x2dee28d883a96af)) (q (w 0x2dda5bec5670b61 0xac440d4b7786b2 0x18d45354b7f91ce 0x1e2a5c0c7030dfe) (w 0x291618b83b3148a 0x2e0e36a86770b25 0x1c06380866f0e05 0x1c0e01b81e702f5)))) (q (q (q (w 0x1c0a135c15904d5 0x180435c470382ae 0x19062fe86408d73 0xd8a1b3c2ff06cd) (w 0xc0c2b4436385fe 0xd8617f83608ad3 0xcca227c301089d 0xbf4196433385fa)) (q (w 0xcbe17e832e865b 0x1272198c2fd0661 0x5640ca449d894e 0x65e0ac8196832b) (w 0x187a1b2c2ff06c9 0x55c0bd461f8bf6 0x5e60ab817882f7 0x26ea0bec15702f9))) (q (q (w 0x17f450949bb82b2 0x29ee3448a7a9427 0x1822305c5f30c15 0x5440c046098be6) (w 0x8c60a982308303 0xc62220c2f90881 0xbd418b431985ea 0xd2617b8348862f)) (q (w 0xd2a1a6c2f70699 0x53c0b2434b85ee 0x18ae2fa862a82cb 0x18a218ac2f50629) (w 0x17dc2b246298bea 0x59e0a781668acb 0x2cb25b9c5c116e5 0x6fc53a4b2d8202)))))))) (q (q (q (q (q (q (q (w 0x26761e1899c837f 0x2d2a1f6c51707d9 0x640484a758bea 0x1ca6394800a8123) (w 0x2a390c7210015 0x1d7c0db400b8e4e 0x1d7e3b081b68e4f 0x8c20dbc765036d)) (q (w 0x1ddc11847618eea 0x1dd63bc82308ecb 0x8c23b9c7730461 0x1e641d942318ef6) (w 0x1de63cd83b28eef 0xeca3bdc79f0765 0x1e8c1d947998f42 0x1e6e3d584408767))) (q (q (w 0x1592220c7ad0881 0x1f242b2479f8f8a 0x1e8e3e185648f43 0x1aaa2b2c7c70ac9) (w 0x1fa439346ab8fda 0x1dce3f487728e4f 0x1d3a3bbc7e90eed 0x1fac3d8474f8fd6)) (q (w 0x1eb63f587d48f57 0x1d7a390c7eb0e41 0x1fac3bc475f8fd6 0x1e8e3f587a28ef3) (w 0x1d4239ac7e70e69 0x1f9c3ac47518fce 0x1e2e3f3878a8eb3 0x1f3a3c9c7e70f25)))) (q (q (q (w 0x1f9c3b047b18fce 0x1e7e3f3879e8ec3 0x6da005c7e10015 0x1f843bd41b78fc2) (w 0x1cde3df87368ef7 0x1e3239ec7bf0e79 0x1efc3ca478d8f7e 0x1ea63df87a88f2b)) (q (w 0x1ca23dbc7bf0f6d 0x1efc3cc47298f7e 0x1e0e3c287828f33 0x1d5239fc7850e7d) (w 0x1e143a547558f0a 0x1d763c2875c8e97 0x8c23b8c7850ee1 0xef400f42318f0a))) (q (q (w 0xc06180801e877b 0x7a17ec2fd003d 0x241c00f478590ce 0xbce179801e8f7f) (w 0x7a17fc2ff003d 0xedc00f43038606 0xf0e1e1801e876f 0x7a3e1c89d003d)) (q (w 0x23b400f47c591fa 0x1f26478801e8f8f 0x7a3e7c90f003d 0x23d400f47d59226) (w 0x1f9e469801e8fc3 0x7a3f4c901003d 0x22e400f47eb91f2 0x1ff63fe801e8fdb))))) (q (q (q (q (w 0xf1200fc81f003d 0x21ac1e2401d803a 0x4e00983c4903f 0x207a00cc0190789) (w 0x5742b443c59112 0x1e160a687848ad3 0xbca3dfc8870f7d 0x57418142f390d2)) (q (w 0x1e860aa87a08607 0x1e8a2b2c1550ac9 0x5543cf47a382aa 0x1f0e42d87c28f3f) (w 0x1f1a3e2c87f0f89 0x21cc3e447c790de 0x1f3e44887ce8f93 0x1f823eac8950fa9))) (q (q (w 0x218c3f347e190ee 0x1fa644187e88fcf 0x1fb23f5c87b0fd5 0x1fcc3fe47ed90be) (w 0x7e40a801e8fe7 0x2423fec3b91339 0x19a41264091801a 0x640098300903f)) (q (w 0x111c4cd863310cf 0x2226301859290d7 0x27e4124489d8d9a 0x21ac29788669173) (w 0x111c22285fb0c26 0xc02433c46b1352 0x11ac23884470642 0x8bc1168a3e90d7)))) (q (q (q (w 0x6400e890a91a7 0xbc2476c9710026 0x1a542db48f18552 0xb1a47cc18b11eb) (w 0x1b5432f86b10446 0x23f62f0860d0dba 0x240630784250ca9 0x241e294852f0031)) (q (w 0xe72487c2d505d5 0x243a489c42b0bd6 0xf443a2499d8552 0x15ec2be85f303aa) (w 0x22ec19e88c493f3 0x17543168656947f 0x1bfc10682e09697 0x1c8a5c2c6ad1476))) (q (q (w 0x11fc241843f067e 0x14642898798970f 0x2e2e16a88e89713 0x2e3649385c512c5) (w 0x2e3e42585c51085 0x2e4646e85c511a9 0x2e4e49685c51229 0x2e5615582b11031)) (q (w 0x14bc5cbc41b0aa9 0x22ec2e288c29733 0x25842e289249737 0x2e7e1828578973b) (w 0x18b45d0c18b0b65 0x1a442f085671747 0x2e9e182846e974b 0x11b25d4c6210dd1)))))) (q (q (q (q (q (w 0x19843624bab8946 0x10e451e4bad8af6 0x36422f4baf8876 0x92a5d9c4e31763) (w 0x78c4fe4bb59422 0x1bfa0f1c6dd0db2 0x140450549fd8d5a 0x2ede370866c9417)) (q (w 0x151a5dcc0d50235 0x13f437d4bbb8a06 0x1b942a54bbd8c42 0x41c0058742977f) (w 0x2f06065845c8e87 0x151a5e1c4d508b1 0x2f1e26a8bc58a02 0x2eea5e4c68f13f9))) (q (q (w 0x3ec08a4bcb89aa 0x14c44764bcd81a2 0x32c0af825c979f 0x2f4e35886d897a3) (w 0x2f123a0c00b0e81 0x13f43754bc589b2 0x2f5e078846a97ab 0x1ca24cac34f1329)) (q (w 0x643ea4bd9819a 0x1baa5edc9790026 0x114c33642d785ae 0x5542bd887c88a7) (w 0x42c3ea4bdd829e 0x2f86287885297bf 0x25ca5f1c4e10a99 0x2f962f985f90d8e)))) (q (q (q (w 0xcba5f3c0cb08d5 0x4f423783dd0072 0x17e43624be981e2 0x2fb6251846a97d7) (w 0x1a8c2924bef81e2 0x1b225f8c9b30d92 0x42c5a14bf38d4a 0x7cc0fb86e89687)) (q (w 0xbe417a845897eb 0x7cc0fb86ec97ef 0x28f607f8a3c97f3 0x9ea5fdc0cb0235) (w 0x182a5fec25d0466 0x2ffe2f987770fa6 0x19842b186290dcd 0x300e393876a9803))) (q (q (w 0x104c602c7770f49 0x1a4c1aa8494980f 0x302e0ea860a9813 0x303622184a30931) (w 0x2f22607c7091475 0x19a42d14c118e12 0x42c08487ce9827 0x28f651e8524982b)) (q (w 0x2faa60bc7710765 0x7443664beb8be6 0x18141888a569833 0x30761508bf29837) (w 0x18141e48ac70d89 0x3963a080e4983f 0x2d223a0c04f0b45 0x15ea610c1f703e2))))) (q (q (q (q (w 0xc445d74c238ac6 0x30965fb845b08be 0xfa4613c3ef0b3d 0x1d0602687409853) (w 0x302a3b7c7230edd 0x18b432e4c2b879a 0x30be2b18578985b 0x104a618c4070f39)) (q (w 0x1602619c3ab074a 0x13e261ac3cf07a6 0x1c8c3da80d1019a 0x2fb261bc79d0ef6) (w 0x19ec36c4bed8886 0x1da43ed4c3984ba 0x1b9a61dc5f31816 0x1baa61ec5f90bea))) (q (q (w 0x51261fc2cf0d52 0x15e20a2c1f303ea 0x1ecc27c41f587a6 0x31061aa85b08f67) (w 0x1d02621c62d0ba6 0x110c2374c458ac6 0x31262178398988f 0xb2c625c29b05d5)) (q (w 0xf9c3734c4d8db2 0x1b1a627c50b0a96 0xbaa628c60703a2 0x110c5f74c53859e) (w 0x31562bb838497df 0x315e35e856f0cd9 0x39262ccac70d8d 0xfc17e4c5b8166)))) (q (q (q (w 0x317e361858098bb 0x23525ebc44317ad 0xbaa630c8d717da 0xe12631c2a1059a) (w 0x291c6284c658822 0x643e24a478c0e 0x3062628c013003a 0xf2422c4c1983aa)) (q (w 0x31a6316870498cf 0x2762635c305188d 0x3182636c4430946 0x318640d88d701e2) (w 0x1f3a637c50f130d 0x18b42dc4c7181e6 0x3c42374c738d1e 0x55c62e4c758886))) (q (q (w 0xf241e68a5698bb 0x31e634f870498ef 0xbba63dc7df0c51 0x1aa43744c7d85a2) (w 0x32063198a3a98ff 0xbfa641c709138d 0xf344c54c85803a 0x1f643044c878792)) (q (w 0x1f943144c898f32 0x22430a81ec9917 0x1c14135849e991b 0x15845cf846e991f) (w 0xa846294c918cfa 0x324e16982ee98a7 0x3256318818f0b65 0x1f824e5c7091395))))))) (q (q (q (q (q (q (w 0x250c00e80130032 0x540408ae2992f 0x30743a24081825a 0x1e063c082da95c7) (w 0x18b424f867d0b61 0x1c1264cc5d306aa 0x16c41358c9b8cee 0x1a4c3168c731932)) (q (w 0x2d0c24c4c9986aa 0x42c24d4c9d8d2e 0xe5a64fc69706ae 0x15447684230636) (w 0x265424a849b0a62 0x32861ab84430d1e 0x1d12651c443093d 0x10e422c4ca5987e))) (q (q (w 0x32a635886da994f 0x7442bd86610d95 0xe02365c1d5039e 0x1f8c3144cab861e) (w 0x32662e98c98995b 0x302625184431811 0x125a657c6210dcd 0x8240e54cb1866a)) (q (w 0x19dc35885b70b62 0x32ce36e86d90c2a 0x174c65ac3550739 0x11642b986c4996f) (w 0x32ee1f285469973 0x151a65ec6310b71 0x6462e4cbf8a1e 0x330e009832e9983)))) (q (q (q (w 0x18b437d86770b65 0x16c2662c5d10e1a 0x18b414786fb0cee 0x331638685d1198a) (w 0x331e27482b10d91 0x332628585010f31 0x332e28585010f39 0x28763178a1d0b71)) (q (w 0x30e25e1c4391785 0x745ed4ccd8586 0x1c3453d4bdb92f2 0x3346207854c999f) (w 0x25e2669c4e90a8d 0x33562fe86010df6 0x3e466bc335093d 0x127c33e85b699b3))) (q (q (w 0x337627088e699b7 0x337e07880f3003d 0x32161a783571909 0x26da670c0eb05fd) (w 0xabc1784ce38886 0x27fc199839a99cb 0x337e0758cde99cf 0x16dc2d882090329)) (q (w 0x1e4217839c99d3 0x15a62ff856880f3 0x33ae1ce80350729 0x11b2676c3330729) (w 0xe2c17f8cef81d6 0x33c6671844306ae 0x33ce27189fb1035 0x33d61ab810b092d))))) (q (q (q (q (w 0x29da67bc44b0601 0x184c4d54cf98c66 0x143c16a86ec99f7 0x1c0c340825c99fb) (w 0x1a14386869c99ff 0x1a0c37786589a03 0x158430181df07ae 0x15f42c0817b065e)) (q (w 0x340e182815f007e 0xfa460bcc170431 0xe141be854b00e6 0x180c3038659080a) (w 0x31640f786350426 0x2ff414d8ac905e2 0x31d407883051a06 0x22bc44f88170b8a))) (q (q (w 0x216c45588ad1136 0x13a4347823304de 0x12f422184d709ca 0xfa43a24d038a82) (w 0x10140f9837d0a96 0x1b0c32c82f105d6 0x135c27286030c0e 0x8d417087049a0b)) (q (w 0x9740c384870cf6 0x32440af85b30b62 0x89c6318d050b02 0x1a3c2a0814b107a) (w 0x3c443088e111a2 0x13a440d8c75060a 0x1cc6324c918c5a 0x167c19c874498cb)))) (q (q (q (w 0x341417886211842 0x158c2bc86070d86 0x20f46488c6311be 0x110c26b84e517d2) (w 0x218447088d111aa 0x13a440d8c75060a 0x152a648c2271722 0x1de4682c37d07d2)) (q (w 0x86432c876d080a 0x7bc31a86030c0e 0xa6c56482f118b2 0x31943fc82271922) (w 0x206c5c88c75060a 0x218c47188d111c2 0x340c44c88e511aa 0x12f426b84e509d2))) (q (q (w 0x9bc46e4c918a82 0x2f5c40b4d03914e 0x2f5c46b4d079142 0x3244683826f1036) (w 0x2f5e68184e109d2 0x1b24503863518f1 0x324614d82bf1592 0x19645a4862d1151)) (q (w 0xbbc10981f103ee 0x22ac281874505a2 0x20e4684c89b10b2 0x57c5d686030c0e) (w 0x1a3c0788c9117fa 0x227c2e288ad10b6 0x342e27e8c1d115e 0x2fc436686031a11)))))) (q (q (q (q (q (w 0x22ac54782b10d96 0x10142a38c1d1136 0x34242924d0d8a9a 0x295c21c82af0c06) (w 0x22841858459159a 0x103468688171a16 0x15342a38405080e 0x22bc44f85c5183a)) (q (w 0x1b7c13788ab1136 0x94457081ca9a13 0x2b242b48683046a 0x196431a862d0dde) (w 0x2b863aa816484a3 0x75c2bc83b3061e 0x2eb436686610d46 0x140c3a24bad8d8a))) (q (q (w 0x2dfc5478bf11842 0x218447088d11036 0x2f42685c547183a 0x9442be811b0d02) (w 0x342c564836b06e6 0x18b446f85630b3e 0x181c32c86210c6a 0x1fe41138bad0c06)) (q (w 0x10142088407081a 0x23444708b910a9a 0x239446a886311c6 0x8fc5eb8d091132) (w 0x340c2a0871b0d1e 0x2f462038d0484a3 0xbc417581f30431 0x2ff25ebc6070d86)))) (q (q (q (w 0x160462c815f0536 0x2f441d9877117ae 0x3c463a830518ca 0x139426b88a1102e) (w 0x226c45584e109d2 0xed41dc80809a0b 0x5ec19781b9037a 0x3c463a813b007e)) (q (w 0x1fd40788bfd0e06 0x462040c89f0822 0x2ebc51e8d0980da 0x116406880dd0872) (w 0x20251ec30b08be 0x22b442d868f1922 0x103451e88a109fa 0x34142a3854d080e))) (q (q (w 0x22ac42c889b113e 0x7cc3a240818dbe 0xac45f882eb0a06 0x181c0408817151e) (w 0x151c203840d175a 0x227c6828c1d0a9a 0x9bc45588591136 0x2b8a040c5bd047e)) (q (w 0x1afc610866d098e 0x1c1416582eb05de 0x13f42b1822b0cf6 0x1a7c54e46bf8c0e) (w 0x3c435f868304ba 0x181c46b8d0b0886 0x101c2068bad147a 0x1b7c11f854d0a8e))))) (q (q (q (q (w 0x218447088d10d1e 0xecc3b88bd68d7f 0xc146328bd10af2 0x135c46b881b18ea) (w 0x1afc27084e909ca 0x6a42b488df0ac6 0x235446888e10baa 0x194c32480811132)) (q (w 0x1c6c12885bd0ca2 0x1252040cd030a82 0x94622184a319e2 0x2b8c324c21518f9) (w 0x19461f28c070a4a 0x8540358095014d 0x6dc00580850826 0x1dcc3b287390f4a))) (q (q (w 0x116c336831301a2 0x194421c86a308b2 0x3392042c3e5183a 0x36459940958d96) (w 0x19440428439014f 0x13f412888a1012a 0x158c2a68547183e 0x22ac42c889b1152)) (q (w 0x16f42f585d310b6 0x20e2042c369047e 0x307c32882518a06 0x1b7c04a854d0a8e) (w 0x226c42c88ab06d2 0x22a45398c988827 0x104e45784130b7e 0x307c32885031079)))) (q (q (q (w 0x1b7c04a854d0a8e 0x218447088d106d2 0x14c400e409584de 0x30244ff89950fce) (w 0xd5447184a319c6 0x7ac01e825c8ca3 0x19641ed861f0666 0x19f43288a930732)) (q (w 0x67c0c681a10cfe 0x18b463985b10336 0x2542df88df06aa 0x214209826f11ca) (w 0x150438d868f0dbe 0x2282042c0811a06 0x31841378d070946 0xda404284e109d2))) (q (q (w 0x308417740818102 0x25619c8c26810b 0x104e18486050af1 0x6b2328c3db065d) (w 0x1b41a6465382be 0xce41be46bf86fa 0x1afe35f83848d97 0xd2239ccc290a95)) (q (w 0x1e343ec477180a2 0xb43b9c609062e 0x262a3d2c45b03ba 0x1b224ffc6050622) (w 0x32ec2a64a3d8d46 0x2a4e601821894e7 0x167a54ec0690359 0x1ce4571c3e707c6))))))))) (q (q (q (q (q (q (q (q (w 0x2eb63ee862a8e73 0xbdc17a837d11d5 0x2fc6316865897af 0x85c1784c038baa) (w 0x309e286854a983f 0x592614c5310929 0x1a3c6214c7383b6 0x2e8e2ea8ba29887)) (q (w 0x31f618980dd08bd 0x1b7c2d885ab0b65 0xfec1b145ab8d0a 0x12441b045a98b52) (w 0x20e2648c06307f2 0x10442a54cbb8a12 0x2dbe5b788b299c7 0x2bca672c3f906cd))) (q (q (w 0x1c5c36a4cf18d22 0x341e30686d49a0b 0x2d72685c30b0701 0x183c32f4b5d80ae) (w 0x205c27488b09a1b 0x344630185789a1f 0xd8a689c5090a8d 0x22a268ac49907f2)) (q (w 0x32e268bc89f0b86 0x1e1c18b4cb98d42 0x11142374d198e3a 0x2d365a689809a37) (w 0x347630881750b1d 0xa3e2d8828f0b65 0x163a68fc5090a95 0x159c2c64d218ace)))) (q (q (q (w 0x110c24d4d238b96 0x349e07387c29a4b 0x34a607980eb0f85 0x2ec2695c1931671) (w 0x76c5ff4bb18616 0x1cb2697c57d1a5b 0xecc5c380fd0206 0xfb41f94d318f3a)) (q (w 0xfce221846887db 0x11a2699c30b0af9 0x34de2568d35863e 0x2d7a69cc4a113ed) (w 0x10ac32f4b5f8202 0x34f60858d249a77 0x151a693c0ed1a4d 0x350626b8d3f89fe))) (q (q (w 0x30661578c1905e1 0x350e26084c708b5 0x10c41bf80730ff5 0xdfe17a82f7080a) (w 0xbd417c80df08b9 0x351e2b386829a8b 0x11aa6a4c6a10cd9 0x2fda6a5c469007a)) (q (w 0x35c08a4d4d89c2 0x354625385549a9f 0xc842384d538856 0x17142bc4d5581de) (w 0xbd4301860d11f6 0x10c42ad4d5785f6 0x23aa6adc7171ab3 0x35144774d5d8856))))) (q (q (q (q (w 0x35861a885b09abf 0x1bea6b1c68d0c72 0x292a6b2c68d0c5a 0x31026b3c2f905ee) (w 0xbdc2404d698d26 0x14bc3804d6b85f2 0x4c1794d6d8c66 0x38450f4d6f803a)) (q (w 0x35ce0f481789ae3 0x11ba4ecc69313b1 0xc7c2364d758b16 0x33b66758cec9aef) (w 0x34ec21584a70c26 0x35ee3a881669af3 0x16521bfc37f1ab9 0x184c36a4d5d863e))) (q (q (w 0x12641fc849a9afb 0x1a2425284989aff 0x360e2f38d009b03 0x1a725eacbd50931) (w 0x12bc2354d858d0e 0x362615582489b0f 0x167a6c5c2231629 0xa4437f4d8d8c42)) (q (w 0x174434e4297852e 0x172c6c24d8f8d0e 0x125403184989b0b 0x1a2422184a51b23) (w 0x1a411381ac9b27 0x12a438c869c9b2b 0x18342c74d978d12 0x366e19685909b33)))) (q (q (q (w 0x15526cec2550b1d 0x161c34e4d9f89fa 0x36864d484710ce6 0x368e3068613065d) (w 0x19726d2c31f0b19 0x104431087fb044e 0xbdc1be859f080a 0x2eaa6d3c2fb05ea)) (q (w 0x128c4f04bab8886 0xe7a6d5c4431b53 0x18cc3804dad8832 0x36c60d4825c9b5f) (w 0x36ce33786791b21 0x226a6dac31f08e1 0x111c2354db78bc2 0x241400c8d6e9b73))) (q (q (w 0x36ee100865a9adf 0x283a6dec5670b21 0xbdc1c04dbf8a4e 0x1acc2694dc185ea) (w 0xbe46a44dc38a52 0x19e436a4d4985f6 0x37161eb83d908d2 0x371e34983550b71)) (q (w 0x2ba6e4c4491b21 0x27ca057c4290116 0x106432e4dcb8586 0x240c4328a929b9b) (w 0x2a4e0af859490cb 0x19726e7c6370cad 0xd8c24a4dd18c66 0xbd42df85789ba7)))))) (q (q (q (q (q (w 0xc7c1f94dd585f6 0x3766165826c9baf 0x16326edc4490931 0x19f46b9c5911ae6) (w 0x377e215839e9bbb 0x9b26f0c71713e5 0x1c2436a4de38d2e 0x18aa6f2c6ad0c1a)) (q (w 0x1c2c4d54de783f6 0x37ae1dc853a9bd3 0x32026f6c52d0df5 0x170c2cf4c818a5e) (w 0x1204080883e9bdf 0x37c647982f705f2 0x72c6b786b71645 0x16340b6832518ba))) (q (q (w 0x234448288690b1e 0x72c52e8d6e9be7 0x18c46f986110c1e 0x2da42d9835b06be) (w 0x1a5c48288690ace 0x23440c585d50886 0x15f4113865294bb 0x370403480730ff6)) (q (w 0x62c52e88fb0b8a 0x234417d82f50baa 0x1aec38d46539136 0x180c0ed865b0c16) (w 0xbec17a8dd50afa 0x1c6a1d1c6990746 0x36dc6d386591aae 0x18ac36f83a311f6)))) (q (q (q (w 0x1d5c3ae87ad0fca 0x18840fd84050302 0x167c2d18bd7044e 0x170c6e080730ff6) (w 0x23ac44d865311fe 0xbdc25084a311ee 0x1a6417d80070752 0x9bc44d43a39be2)) (q (w 0x23bc4688d45116e 0xb0c12e43a38746 0xed420d8cf88ca7 0x743e447ad8e22) (w 0x297649980190026 0x125c24c835f19ed 0x87432b4b698d26 0x2f5e36e8a530c62))) (q (q (w 0xe7c1fd805906cd 0x1a342d84cf7872a 0xf4c26083b299f3 0x31b63498c6c9aaf) (w 0x16e252dc69514b5 0x1a726b7c62d0d1a 0xfc0bc4da7895e 0x37562c681e51b6f)) (q (w 0x27cc36a86770b1e 0x6026f8c7130c1a 0x37ce2cf85a303f6 0x32a26fac56711f1) (w 0x1cb2654c1cb14a6 0x2b326fbc0d301c6 0x11246df4df989c2 0x105c21080189b7f))))) (q (q (q (q (w 0x33c65038cf09bf7 0x1b540f582870395 0x234c1254dfd8db2 0x1a3c2248c2891a7) (w 0x37fe080847e9853 0x173c6fa4e01886e 0x35ee6bd87629beb 0x3622701c3e30695)) (q (w 0x381642e814f02a6 0x381e28d82d51431 0xbaa704c26f10b1 0x180c5ee4e0b8562) (w 0x381e0808e0697bb 0x63c5a74835906a 0x27764ee847e969f 0x4c00c801d0f09))) (q (q (w 0x38360ba8ae68f0b 0x383e22184a31aed 0x2bca704ce0910c1 0x3102708c62d0d1a) (w 0xf441be4c418ace 0x1e6e3bd879a9c27 0xcb270ac00d065d 0x141c3734e1787b6)) (q (w 0x61c65e4e198d42 0x16cc1fd8360997b 0x38167048e049c37 0x23e270ec31f08dd) (w 0x18cc6e64e1f9c36 0x3886065824c9b9b 0x2162711c4b11b05 0x18b42d54e2584e6)))) (q (q (q (w 0x3824577885c8b57 0x53c0a9824c9c4f 0x2182714ce0910ba 0x32c1274e259c4a) (w 0xfdc2af4e2b8536 0x38be1e584f89c5b 0x157a718c5070a8d 0x292a719c42b095a)) (q (w 0x38d662783e30cc6 0x9225a7c695169d 0x10142a54e378536 0x1b6271dc4fd1c73) (w 0x1ab4124829b0e12 0x53c0a988351126 0x382442e8e05111e 0x16ae2e885aa906b))) (q (q (w 0x1e12449c2a9049d 0xfc1964785910a 0x38fe57788709c7b 0x197c31b83d70f09) (w 0xfc0bc821d0cae 0xb14529858f0b1a 0x341c4f986770d5e 0x3824442814d0c1a)) (q (w 0x53c0a98e36829b 0x15fa442ce0910ba 0x21c4221846f060a 0x53c71480cb01be) (w 0x217441a887502aa 0x221436e86031c12 0x1b720a6c14d10fa 0x109432f457f8c2a))))))) (q (q (q (q (q (q (w 0x35c71448858c26 0x382442e814d1026 0x1b744f98bdc829b 0x53c0a982490536) (w 0x382442e814d0b7a 0x223a0a6ce05111e 0x534409ce050e12 0x1e141ad8df4911f)) (q (w 0x311c357832510c2 0x20d443a860d0db6 0x21f4447871b10c3 0xa6c2e185c51102) (w 0x21c425080cb0492 0x93441a887515de 0x3894445814d10b2 0x382442e814f02a6))) (q (q (w 0x534712871a9117 0x223e41a88750942 0x21c2555c6211555 0x382442e8aef111e) (w 0x1e1420f8658911f 0x1b6c2d086af0c42 0x183419282271102 0x21f43f885e110c2)) (q (w 0x311c182857d18ca 0xa6c0aa8151111e 0x54c12680cb0492 0x21c42508879029e) (w 0x382442e885915de 0x204c445883510ea 0x128c71f414d829a 0x20d443a814d10da)))) (q (q (q (w 0x21c20a6ce0910ba 0x21d40658e2713ee 0x536714814d106a 0x1e7a0a7c2fb0ac9) (w 0xbec3d0415185f6 0x55617d87a282a7 0x38422b2c4431b01 0x128c6eb47858e12)) (q (w 0x1e863888b988f3f 0x2d223d1c5bf16e1 0x16fc62247f18b7e 0x20d63468cc49027) (w 0x2e8a147c687051d 0x1a1c6a348598d1a 0x218634b8d3c90bb 0x32f2436c5f31aad))) (q (q (w 0x12b443548718baa 0x21d62df8c2290d7 0x1eb243cc4eb13fd 0x1c4443347ad8782) (w 0x21f62518ca090cf 0x323a440c1cf148d 0x1a34634488b8d1e 0x27fe38b8d78911f)) (q (w 0x14f2523c5d517ad 0x16e229cc539077e 0x306a29ec5b50ce2 0xf2c63b45b589d6) (w 0x2bbe2ee8df08b73 0x242a5b8c4eb190d 0xeca5ccc8af00f6 0x2f625d1c4d509be))))) (q (q (q (q (w 0x35d25ebc14d01aa 0x1b6436e8c390cf2 0x33025ecc0f10586 0x197431b8bdd803a) (w 0xcbc0d481a50726 0x72c01f83db02f6 0x55c0f4846b08de 0x180433c86b10d5e)) (q (w 0xb0c4fd8c390dba 0x58c12641a981e2 0x308e0a68d189837 0x3562634c70b1475) (w 0x3c0964c778e22 0x321e381817b0276 0x1b72647c6af13f5 0x3f42404ca187b6))) (q (q (w 0x330619e8cbd887e 0x53410c88650edd 0x331619e859e8edf 0x10d45d34d198ac6) (w 0x31425d3c47d06fa 0x1a443414c5192ba 0x1b726a3c6ad1a7b 0x1552160c6150582)) (q (w 0x6026abc42b095a 0x3f423f4d598092 0x35e63dd85229aeb 0xcf42404d818ef2) (w 0x28de51b84709baf 0x11aa670c0f319c1 0x338423783898712 0x1a3c224849e9be3)))) (q (q (q (w 0x13ac55484589c0b 0x13a4208854c9c13 0x3896197846e9c23 0x389e28785091291) (w 0x389c423850710ad 0x1bcc37786829c4f 0x15e40ed860a8ddf 0x1562379c6670afa)) (q (w 0x14b424f4e299c5a 0x12842344e2d8d1e 0x15402c84969c6f 0x1a4c1aa8b3e9c7f) (w 0x1a9c28886e69c83 0x40428d89dc9c87 0x404289847e9c8b 0x39263cb834a9c8f))) (q (q (w 0x53428885170e89 0x39362e2837c9c97 0x11ba4c9c22d1325 0x40408c4e4f8cfa) (w 0x152c1e585469ca3 0x26c634489b09ca7 0x29d254bc14d152d 0x5344fc4a75829a)) (q (w 0x1c760a6871c93f3 0x1c82005c14d0015 0x5345d74721829a 0x1cb60a6872c975f) (w 0x1ca2391c14d0e45 0x5343b34729829a 0x1da60a687688ecf 0x1c9a3b1c14d0ec5)))))) (q (q (q (q (q (w 0x5343af4727829a 0x6de0a681b68ebf 0x30925c3c14d170d 0x5343a14c25829a) (w 0x32960a68ca48e87 0x30da3a2c14d0e89 0x5340724c37829a 0x316e0a68c5a81cb)) (q (w 0x34c261dc14d1875 0x5344694d31829a 0x37de0a68df691a7 0x1d120a6c14d1af5) (w 0x3a43e14d7b880e 0x395e2df88de9cab 0x1dec3da4e5991ba 0x310272ece2f1cb7))) (q (q (w 0x1ca43b34c418b9a 0x39863a681669cbf 0xcfc31487230fbd 0x398e4c08a4b07d6) (w 0x85e60382170e89 0x16ca732c10508fd 0x399e2b3818b0b9e 0xec01b812d0275)) (q (w 0x77c32c4037801e 0x1c74398412d83d2 0x1d640c04e6980ea 0x643f54e6b8ec6) (w 0x39b64a8801d0026 0x39be30984230ca9 0x1262738c72d0765 0x39ce22586970212)))) (q (q (q (w 0x1a9435186050e89 0x2ac273ac6c90d9a 0x39de29e8ab182b2 0x39e63bb87af09e5) (w 0x2da65b48363092d 0x39ee28b833708f9 0x234a73ec1010229 0x93c0818027039e)) (q (w 0x92273fc1150236 0xd7c2db4e8182c2 0x1e72741c693031a 0x18a2742c50509fe) (w 0x281c3824e8783ee 0x3a2e1838e709d13 0x37fa746c0f308dd 0x38f42c74e8f8a36))) (q (q (w 0x17fc2fd83bb0b1a 0x399e34a8e669d23 0xd82749ce27130d 0x1a545d04e9580b2) (w 0x3a5e2e485b29743 0x3a663ce87930695 0x36962ff85fb1b49 0x1ba44c3851514e9)) (q (w 0x3a7606f81169d37 0x1a246c984431ba5 0x3a8606f89e29d3f 0x180422186970d05) (w 0x3a961198ea38bfe 0x1bf2753c13f0229 0x1cb47244ea98d1a 0x9b419a8aec9c93))))) (q (q (q (q (w 0x3aae36d897495db 0x17fc2d9818b11c5 0x36dc2c64ead8bfa 0x2fc17f4db78b1e) (w 0x279c2c74eaf807a 0x17ec0e481c512ba 0x17f45d041c58bfe 0x12cc1b041c98bfe)) (q (w 0x110c71b49e78952 0x38de2218d4a9743 0x3aaa758c21305dd 0x17ec300829b0556) (w 0x3ace06f8bb49d57 0xbc275ac24708bd 0x238a75bc2131d56 0x3adc75cc8c904de))) (q (q (w 0x3aee01581649d6f 0x3af60eb81dd0af5 0x170c4ae8da51241 0xf44d04ebf8b7e) (w 0x1a3c6f649a18072 0x1da26f6c5fd0c02 0x1d12760c29d054e 0x3e41364ec3855e)) (q (w 0xcf45a64ec58596 0x3ade75b88ac969b 0x3b1e35184db0d89 0x1f92764c22b0491) (w 0x12b44894ecb8ed2 0x3b3e03283629d9b 0x3b4647182731159 0x1d6a769c6a10d8d)))) (q (q (q (w 0x29d276acdf30e52 0x57c1274ed789ae 0x26043338cc49db3 0x3b7628385449db7) (w 0x28de49080f1146d 0x117276fc05f06c5 0x3b8e06f8ee18616 0x37b41c1833d1285)) (q (w 0xeec404843300e6 0xeee49084050782 0x8bc08b80bb0cd9 0xe141878723019e) (w 0x10ce39684408783 0x15e2220c0db1835 0x39c26f6c57d18e6 0x8b41244ee5819e))) (q (q (w 0x142c31186e69dcf 0x12ec5f38e7e9dd3 0x1c14339868f1286 0xbc417582cb03e6) (w 0x17c42fe86010556 0x39fe7688369120a 0x1aec76880811285 0xcf425d8a368103)) (q (w 0x15ac0408473146f 0x13a44168369038a 0x152c27e8e7f1192 0x24cc2a086bb0e36) (w 0x25c42e1854d09c2 0xb462d4eeb9da2 0x101477588ac98b7 0x3adc2fd85fd0cb2)))))))) (q (q (q (q (q (q (q (w 0x1db467182189dd7 0x135c73f877909fa 0x220420987391cea 0x17c42f0895d0ac6) (w 0x24cc2e18541120a 0xbc417581f3157a 0x39d676889710556 0x15042a584fd1cfd)) (q (w 0x22b273fcabd1266 0x35043bc4e759cea 0x34640fd862b0fba 0x104c39c808116e6) (w 0x17c42f0895d0ac6 0x150438d86df120a 0x3b444b885c30d76 0x3bac73a88ad1192))) (q (q (w 0x3b4435d85410e36 0x17540e488e28103 0x2044b388ad0393 0x46440983c08103) (w 0x1d7c3b6821900e6 0x314c1788bf50ec6 0x181c2b189050be2 0x3b444b882ab0d8e)) (q (w 0xc2c5da43c18d42 0x243c4284e7581be 0x3a9447148518556 0x3bae3a981649d4b) (w 0xc2c776c4db194d 0x10f4288847c9ddf 0x214475c4ef1867a 0x21464a8871112f2)))) (q (q (q (w 0x1d0a779c7270fa5 0x301420a4ef5845e 0x20442888ac980b 0x21461658a7e8103) (w 0x1a3c5f787051192 0x37ca77bc5fd0c02 0x3be62b1881308f6 0x15f42bc80cf18e5)) (q (w 0x9403583150e5a 0x250c77c8119022a 0x1d4c3ad878b1dee 0x1ce43cc83b30f3a) (w 0x3afc6d2895d0ac6 0x13a427e8933105a 0x152c26b84e109ca 0x248448285f10a9a))) (q (q (w 0x3ab2639ced112e2 0x202463989670d1a 0x10ac21789510e36 0x17f42f58659080a) (w 0x3b4435d8eb70bf6 0x37c1274c739242 0x3bde28b83b29d5b 0x2060408c731159)) (q (w 0xeec4bc83c11d71 0x24842de84050862 0x25742ea89670bd6 0x195c32d88ad0bc2) (w 0xeee2fd85fd1d6e 0x141c4648ea51285 0x1384499854b0782 0x28dc4a143c18a9a))))) (q (q (q (q (w 0x335473f868f1192 0x24cc41683c112f2 0x152c27084e909fa 0x25741dd89510a9a) (w 0x17542f0892112ce 0x16f420288ad0bd6 0x17f404086570cb6 0x2067688eb70bf6)) (q (w 0x10341c283cf0a99 0x30dc40981c48777 0x17c406f80dd1192 0x137c7688971120a) (w 0x46c0658bed1266 0x17fc6b489670232 0x117449943c18bfa 0x158c34b8317181a))) (q (q (w 0x2ec07c8df311c6 0x1e4c39181150692 0x332c61b87590f16 0x130449089050be2) (w 0x141c4a1850b09fa 0x3694617895c946f 0x137c1e783d31266 0xf04037806b146e)) (q (w 0x141c4a18d6912ce 0x152c40484c10a16 0x1964202842f0a9a 0x17ec2fe89210bd6) (w 0x15f251bceb70bfe 0x2cc391830f0056 0x241408c811b1026 0x2ce2b18ed112e2)))) (q (q (q (w 0x2ebc18580d108b9 0x335a639c9050be2 0x3e44718df30d2e 0xb0c36d4cd58eb2) (w 0x33c06688c9105a 0x24cc2218cd5022a 0x1c4036872318e6 0x17c43008ccb0166)) (q (w 0x13f42b189050bf6 0x1532416c5071286 0x31ce206830903ea 0x238c1158ea31285) (w 0x19b4499898111c7 0x151c2628bc70986 0x1b41b98df299ab 0x1e643ce875b0166))) (q (q (w 0x31cc416854b19aa 0x24142f885630e72 0x238c12440b392ea 0x57c2a58eab0a0e) (w 0x3a442c784051192 0x25742f08659038a 0x3adc2ff85fb0bfa 0x1b4390876c905b)) (q (w 0x259a471c21900e2 0xda441680b30392 0x25443848979146e 0x1172059c9750e2e) (w 0x2e8c5d78df7148a 0x71449988c909be 0x1ac4b385bf1d7e 0xf046b4880900de)))))) (q (q (q (q (q (w 0x17fc2f88921085e 0x19647688971120a 0x17ec2fe8eb70b7a 0xda42e2882c838b) (w 0x142c2838943038a 0x10142a6854b0982 0x254405985bd0cb2 0x17f4384871712f2)) (q (w 0x3b444b88eb70bf6 0x25d445686d512ea 0x2062fd86010102 0x155a059c2cf18fd) (w 0x130436241c5885a 0x40c39641c98d46 0xa9436343c181fa 0xa6c36e442d8d4a))) (q (q (w 0x17ee01280e48be3 0x278a2fec0250e45 0x137c2a645ff860a 0xf941f4837c8c03) (w 0xb4c16787669013 0x22b621b8e08905b 0xeca464c08f0279 0x3bc589490587d6)) (q (w 0x24ce3ae81809243 0x1d124a1c6610b41 0x1394668495187ce 0x7e40fe85a092bb) (w 0x1924205874492cf 0xe5e202839692e3 0x298a4bac30b13a5 0x1c8a4bccd710cd6)))) (q (q (q (w 0xfa424049d381c6 0x298e38589fc946f 0xf0439683470901 0xa1414082e89627) (w 0x1c5c4fd4c7f8eea 0xc440fa845899a3 0x6d43b2866c83eb 0x1c5c6664cd58bf2)) (q (w 0x335e262866c999b 0x11f46d2c3eb13b5 0x1ed427b4e098a2e 0x1ee427b47b58ef6) (w 0x120423e83c11a86 0x116c22e83cf05ea 0x10ac25b4e7f886e 0x13da748c39b0732))) (q (q (w 0x2b5c7484ea38756 0x11f2752c473066a 0x39f441c4eab9c06 0x33562fb8cd49d6f) (w 0x1e7251ec4db1479 0x394c2a383e309aa 0x3ae621b854b08fa 0x3a145d185b90a99)) (q (w 0x2c66a8eb90a0a 0x10dc08183c10e46 0xecc72388388017 0x7d458784810686) (w 0x226c21b85631626 0x3bbc1a54cd59156 0x20e275cc7970766 0x3b464598ebf9c0e))))) (q (q (q (q (w 0x3bee1618ef993d2 0x1b1a75cc72d1d71 0x394441c4efd8c0e 0x16d475c804b1dff) (w 0x12041f48efb1162 0x229466a8b0f1312 0x226c06880dd086e 0x3adc06c88171156)) (q (w 0xecc188845899ab 0x141427f872d1746 0x4644c484810096 0x226c4558cd50016) (w 0x10dc75b80dd01a2 0xa143ba400b847e 0x1ebc1f4877699ab 0xf3c6a184f71cfe))) (q (q (w 0x1ebe21b845b08ba 0x45473fc3c11745 0x3ae621b845b0a0a 0x2292780cb0f1311) (w 0x1c5c6e54f039976 0x3c1635286c69b97 0x308a748c5df1d21 0x2912783c02906de)) (q (w 0x45c1f4802906de 0xa408d4f098902 0x10dc22e8eb91e17 0x26246a18f089d73) (w 0x10dc22d845d079e 0x22ac44d8b0f1e13 0x319c2a64f0d8016 0xdbc748889e98cf)))) (q (q (q (w 0xc1441c8e5100d2 0x229c23984510d32 0x2c3c24083350016 0x12c08c400b886e) (w 0x226c1d98e918e5a 0x130424083e91156 0x13ac77d88b09e1f 0x229400584591e1e)) (q (w 0x36440b80d101ba 0x10dc58789891e1a 0x3bee1e4854c8017 0x319e1d98ba318cd) (w 0x13fc08c804b0e5a 0x374455889b0016 0x12041f48f0d01a2 0x2e5878989086e))) (q (q (w 0x93a786c1770f85 0x40441d4f0f8d86 0x3c4e39487749e23 0x3c561538161049d) (w 0x1bac37684c51209 0x3c541e08729105a 0x3f41e780df0626 0x37c75b49058206)) (q (w 0x2e0058f17912e 0x145c1d983c10229 0xc4c6a1845b079e 0x350e21b80df08ba) (w 0xe5277ec2af1df9 0x3c6e2e98f198856 0x3c7630685df0cbd 0x39c2782c2a11e09))))))) (q (q (q (q (q (q (w 0x16da78fc30d066e 0x1c2c4fd4f218326 0x3c8e35688db1036 0x3c962fc85f70cd9) (w 0xb5a793c5d31add 0x9fc37542d78d52 0xf8c2a5427f8d52 0x18b42b38cf88d53)) (q (w 0x1e640a74f298b92 0x3cb6348826c9e57 0x3cbe27584db0f39 0x3cc630685df0b29) (w 0x1d8a773c2a51dcd 0x3a8a799c2cd05a2 0xf3c6114ea38742 0x1aaa79ac45b08ba))) (q (q (w 0x2332141c4c50506 0x1aae46788c31bca 0x3b6614d8ed91705 0x3cde3068de10e2e) (w 0x3b663068ed913e5 0x3c7e183833f1e3d 0xecc24081051bed 0x34c21b83071e3e)) (q (w 0x3bda78fc5190a26 0x18b474b4ef78a22 0x35e279cc68d0ace 0x38c52287791e3e) (w 0x3c7e28c88489af3 0x1c5c4604f3b8a0a 0xc5c3c687529e7b 0x3d0633b858c9e7f)))) (q (q (q (w 0x16327a1c71711b5 0x3ce44624f458b92 0x159c7a24f47919e 0x72e04081ca9e8b) (w 0x294a048c0810121 0x2045644a538102 0x29de0408a769593 0x2902503c081140d)) (q (w 0x2040094a418102 0x78e04081e28027 0x7200cc0810031 0x204483401d8102) (w 0x32ce0408cb2920f 0x3212661c0811985 0x2046fe4c858102 0x33c60408cf09bfb))) (q (q (w 0x37ea523c081148d 0x2046544dfb8102 0x2f760408bdc9953 0x39da744c0811d11) (w 0x2045584e778102 0x225479c88828103 0x1fb2558c15910fe 0x743f34f498026)) (q (w 0x356c3fc4f4b8026 0x3d3e00e87ce9e9b 0x4c00e80190fd1 0x3d4e2ea8d6e9ea3) (w 0x116a7aac0df1075 0x3d664678f5781be 0x3d227adc5091ea9 0x163a7a4c01d0032))))) (q (q (q (q (w 0x3d7e0b68f5d8c22 0x18442ca4f618bc2 0x3d962f0816d1ec7 0x148a44ec29b1139) (w 0x1f0a291c3a1074a 0x2e127b3c013003a 0x22d27b4c675046a 0x3445894f6b81be)) (q (w 0x26b27b6c437118a 0x1d046f94f5b9eb6 0x10604380409edf 0x239c043c2ab0d99) (w 0x12c2404f71916a 0xf0408c8f738e5a 0xecc7bac43701a2 0xb45fb84ff0a0a))) (q (q (w 0x9227bbc43708b2 0x3bec7bb4f798cca 0x3dde4d6843708b2 0x39427bdc26f0015) (w 0x10dc06881011ee6 0x3df66c083b31ee7 0x18b453b4f7f91a2 0x3dfc28c883c9f03)) (q (w 0x3ddc21b8459005a 0x144c41e4f7f935a 0x19fc2c84f7f9efe 0x5c42f2829b04ba) (w 0x237446a86cd1132 0x3dfc188830707a2 0x116418289ad0196 0x173c6de4f7f886e)))) (q (q (q (w 0x3dfe7bf88e69b7b 0x3d3e00980191e9d 0x16542cf85cf11bd 0x35e446e83e907de) (w 0x1984124815f0aee 0x180c3648a3d0cca 0x226445a8f710556 0xc1422d88d11eee)) (q (w 0x35e621b8f7f08b2 0x3dc27c1c5191075 0x3dfc22c8d7907a2 0xa9c3b34d79886e) (w 0x37c4664f71853a 0x3dfc22d8d791f0b 0xac440b4d79886e 0x3e1e7bd8d789eff))) (q (q (w 0x3d527c4c0df1181 0x3ddc1888f7d0a32 0x26b422c802d17ee 0x308a188c4371f0e) (w 0x120408881030706 0x3447be83e907ca 0x11640168bf71eee 0x3e2e18889ad086e)) (q (w 0x1d8c398864900e9 0x148c391871d1ca2 0x3db446287c1068e 0x1cc606883351bea) (w 0x4041e087c10a45 0x230c15787310902 0xc1c1e880870d9a 0x35e47bb83111f16)))))) (q (q (q (q (q (w 0x11640168c1d17ee 0x2c7c389ad086e 0xc442898f548623 0x1b22188cf87135a) (w 0x1cc62bb85139ef2 0xc447c38f571199 0x3647918311886e 0x23a47bb843708b6)) (q (w 0x35e6306859497ef 0x3dec5fb4f6d8bc2 0x3dde19f848097ef 0x116a7c3c5630af9) (w 0x3e2e21b8bf71ed6 0x271a7c6ca530db9 0x271e385885f14a6 0x1c2c4fe82df01be))) (q (q (w 0x1a444d68a911f12 0x3e3e2f58d3a935b 0x26b27c8c2a70e89 0x2fdc18884fd1eb6) (w 0x10dc5fb8f591f16 0x26b606e8f748623 0xc4428288d11746 0x2fdc4688eb897ef)) (q (w 0x3747be4bf79ef6 0x234418884c11cfa 0xc442758f598a32 0x3d627adc8e7107a) (w 0xc447ad8f2309da 0x3d66189845c9e47 0x2fde5fb8f231079 0x36f2791c20b0e09)))) (q (q (q (w 0x3dec5fb4dbd82e2 0x3d6e4d68eb897ef 0x46255acbf71569 0x3747b94f7580d6) (w 0x13041d98d811cfa 0x22dc7c18f738622 0x2fdc18884eb156a 0x39f44e38a909efb)) (q (w 0x1c2c35686ff05be 0x233441d86911182 0x2fdc45a8ab51efa 0x40442449c789fa) (w 0x130473e8d80956b 0x3c7c5fbc4eb09c2 0x23dc4e3823f1f12 0x72a78fc31109c2))) (q (q (w 0x6b47bec21d0446 0x8fc7aa4f8b8bd6 0x271c6a285091d72 0x130479d87b49d73) (w 0x23dc21b845d079e 0x3e4e0808d4e9e77 0x3ae47c48f3b1092 0x3c7c4e3823f0622)) (q (w 0x15dc0ed8e609d73 0x199401786c70e3a 0x3f4759824b049e 0x1c7c730c0df0206) (w 0x13046c083e90556 0x13ac75c8541138e 0x3c7e4e38d450622 0x117479dcf0b0f5d))))) (q (q (q (q (w 0x10dc78f80df1a8a 0x3c7e75c8541138e 0x3c245fb8f590f5d 0x10dc06f81011ad6) (w 0x3ae42a089c70622 0x23c23d7cf1f0a32 0x7644698083042a 0x1cec3a381230262)) (q (w 0x264c127802f0e46 0x120408180fd0552 0x351422e8d8107d2 0x3ae42a084c1086e) (w 0x1ebc27689c701c2 0x1ebc0708e7d0622 0x4147bb47af938e 0x271e2b18df2820b))) (q (q (w 0x1ebc4748f7b119d 0x3dcc7308a3697ef 0x13ac2708911086e 0x2fdc3d782ab0622) (w 0x14147ad8ba2946f 0x1ebc7bd88e897ef 0x2fdc51b8f3a9d73 0x11743d783111222)) (q (w 0x20a51bc43701be 0x4c417381d90146 0x1d1c13681230596 0x1c8c34a818b0e76) (w 0x93c2cf802912da 0x8ac334822d0236 0x3f451b8d710552 0xfbc24080f90206)))) (q (q (q (w 0x11741e78f7307d2 0x3ae446780df1cfa 0xc44260843717ee 0x1ebc47489111166) (w 0xf04785845c8107 0x2e8a051c437135a 0xbdc051854b07c6 0x10dc2a3898908fa)) (q (w 0x1a41cb40a38106 0x271a0ecc11b0a96 0xffc29b42e78eae 0x26aa188c9fd15e6) (w 0xa0c33643978c2a 0x92c60d872d0ae2 0xe5a141c45d049a 0x6400f45378e12))) (q (q (w 0x230239dc013003a 0x18ec57947af84de 0x28de5328988935b 0x26225fbcc2105d9) (w 0x3dec5324ab5956a 0x20c4c48f111312 0x3c7e10989ee9d73 0x3cee21585eb0cb9)) (q (w 0x3cd2730c2ab1cc1 0x20c55a4f59805e 0xa0c7ac40a38146 0xa0e22e845b049a) (w 0x398255ac2a71d01 0x37c75c4e619a8a 0x62c2d0884c9d03 0x33c4136862102fe)))))))))) (q (q (q (q (q (w 0x19a41158691140e 0x20dc6a282830c2a 0x21346fa884a8507 0x26ac141833d0616) (w 0x3e400588550e16 0x11f4730804f066a 0x3f4080843708ba 0x28c7408a371312)) (q (w 0x1162005c0831d72 0x88c32b40a39e5e 0x3d9a141c5d50c5a 0x647a54e618032) (w 0x262408088569d03 0x20e2005c00b0106 0xf8c1d940838a36 0x152c5e38e530782))) (q (q (w 0x3ae617b850701ba 0x3d2e0af86030af5 0x3d6e3f485db11f1 0x20e2745c30d1d15) (w 0x3743964f6796ea 0x3d6c3e34f7381a2 0xc2c7844f5b8606 0x3dec41e4f7788ba)) (q (w 0x3e5e0e782f09f2b 0xbb23d7c7af11b5 0x381c7ca42ed9d7a 0x158c0fa4f958016) (w 0x3e66703883a83eb 0x11727cac00b1f2a 0x3e5411f84371eaa 0xba27cdc00b0a36)))) (q (q (q (w 0x156a7cec6e91d0e 0x3e8638b8f9f8836 0x2c027d1cbf505d1 0x350c78483c10052) (w 0xf3c1d984571f2a 0xbd400585170a22 0x2ba67ca8ae91f36 0x3d026a1cea11f29)) (q (w 0x3c2668385e10c1a 0x241407e8f070235 0x13c1e7845705ea 0x10dc23e8f950016) (w 0x2e6a18ae91312 0x1e72482ca750dd9 0x2c7ab4ae98eb2 0x59a005c4371f2a))) (q (q (w 0x9341258d4383ae 0x3e561e5837c9eaf 0x5fc0c585a112c9 0x23827cdc5f70bea) (w 0x3dee00588c71ef6 0x2c06f8e7d109d 0x386c2db400b9ef6 0x3dee16f8dfc9c37)) (q (w 0x254c7d2c50910a5 0x3ea65ba883a9f4f 0x10dc4c48eb908f9 0x3eae16a88529d73) (w 0x214a7d6cb7510a5 0xf3c3da4faf8a36 0x3ec638a86d88f6b 0x2b9a7d9c1cd0e89))))) (q (q (q (q (w 0x18c42d94ae782da 0x1c5c218855e9f6b 0x3ee638b8d069f6f 0x3eee30685e10b1d) (w 0x163a7dec61b0395 0x18842d94fbf9c2e 0xf470b4fc18dd2 0x206a70bc5910b1e)) (q (w 0x3942073c7e701ce 0x10dc22c4fc380e6 0x3f1e73e883a9f8b 0x3f26342870f0d39) (w 0xd0c7e5c51708f9 0x18d410e8b629f9b 0x183c18e859496c7 0x14a429788ec9f9f))) (q (q (w 0x72c0408fb49fa3 0x3f5633b86b11fa7 0x3e8a7ebc2450af9 0xc145e04fa385a6) (w 0xaac55b8afc9783 0x3f6619a847c956f 0x188429e4fdb8736 0x3f7e73e88529fbb)) (q (w 0x20f27f0c02f1769 0x19c42c84fe396ea 0x3f9e5ba88489fcb 0x3fa606f8e7d10a9) (w 0x1d127f5c0490b45 0x11727f6c4eb09b6 0xbc22e45718ae2 0x3bce77986089fdf)))) (q (q (q (w 0x3cca7f8c4250659 0x3aac2a24ff38e46 0x197420d8e949d57 0x3fd6212855e9d2b) (w 0x20f27fbc4230cbd 0x3fee06f8ff99cfa 0x39c27fecabd11b5 0x3f727ffc3470686)) (q (w 0x3fbc79a4fdd866a 0x86c0e54fef849a 0x1ed422d421b8442 0x1ca441647b588ba) (w 0x116c1898e7ea003 0x76273fc43708ba 0x19dc7dd41d9866a 0x1bc58050039f72))) (q (q (w 0x106c2128bdca00b 0x400c47e8f090d5e 0x3d6412748fd9f72 0x9c1274f59976a) (w 0x40262088382a00f 0x32ce4388a531965 0x6ac7dd88850665 0x244c6758395034e)) (w 0x1ab8856 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(27,8043627195132965789829),(32,59243416400319521383055493),(60,8560262138234951311495),(64,1040433780048076967),(65,92367500337239),(66,468430992873865263),(67,68726725247029),(72,4422080338314117699579800034803847),(74,3837386691975651647561),(76,77380661420844622678540462),(81,980486293956976729561779175490),(83,68725181661213),(87,7563957791726800871560),(89,8523726907),(114,207993875794555023565875363844),(115,6715430076285440786460),(130,391858252457172999),(147,1126021967331434643),(150,1071984268623061157),(162,423365306162077718),(166,32040223829836485148057604),(167,222108194734179),(168,218259904036963),(169,224307217989731),(170,216060880781411),(178,1315079681447600132),(179,1315106069726666756),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(192,161631296610310),(202,819750800968704134),(203,1035927981531652230),(212,9445872501803636400285),(213,42540427889219522644771485935644229801),(219,1806001728584532012),(223,77380034150470326601253037),(226,8302034751047320469649),(228,68726725271643),(229,102266259734690),(236,65289410733066466261262356),(241,9445872479810987868322),(250,3837386693624248025165),(267,17614096561584327188257083268694155310),(269,837766848812695697),(280,1842004136921817106),(296,92365487071323),(309,105014636109975),(319,69825297096763),(321,9445881513402145546409),(327,9187550532977523703905),(330,1108009767241474203),(331,9445881518899099820187),(352,140754468380845),(356,1135011022027194523),(363,69825297080351),(371,14462715784781162397702),(374,3837377684774182060077),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(392,633902378470275643323539177662),(394,11953868503918762827780),(395,11953940561512800755716),(396,11953940565911115702276),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(420,12027664488512367419398),(421,12027736546106405347334),(422,12027736550504854511622),(432,963883583378350214),(433,1035941177416278150),(434,1035945575462789254),(435,1035945575865442438),(447,15101206595),(452,7859258841836291661972),(459,140754603188397),(465,14563614787),(473,15053020595190753755202),(475,923326993851793540),(477,468427692728459272),(478,932334193106534532),(480,1842020080779714564),(481,986377388634980484),(482,119860593524899),(502,38387453479846891496267846),(504,7933005284632488460420),(505,118761685950660),(521,4612154448320548937801),(534,68726724976693),(537,222855202075917003446466691076),(544,55528894382085),(551,981902380739747986),(553,4501446957881608413234),(578,9335174028461703037104),(587,999917878962077846),(590,1013428127551529110),(616,75868175800576053846638739),(649,563000534983155748),(657,12913288357932668919838),(658,2555846082063747991168796903096350),(667,17114833069),(668,139653010940118),(670,1071984270166769830),(686,9445746394417134690464),(690,1121518367436087446),(692,15436906723),(696,3726688205987186515988),(703,140754468438189),(724,1076488417469587590),(725,140204444541154),(726,436896998315434013),(730,563007134804648013),(732,468429892288651341),(760,140754468831293),(765,207993875794555023565875388422),(766,14647012043646870560774),(767,108307734503444),(768,53332018856013),(772,1639370194458083372),(773,1639378441399271468),(782,69825297104947),(783,1135037413527748780),(788,1648378493358686254),(789,1648386740299874350),(800,1144045712428351662),(804,3154370577),(808,1067478469435760772),(809,9334867750697129189524),(852,53332622827591),(853,810717210481557556),(860,1144052860663316666),(863,807168341448901064183173947460),(869,3837386682078973206596),(887,9482775003198496850098),(889,110016824845891427021455428),(896,1153061708313116862),(897,125355601207437),(910,1751936540138848260),(911,47834460635158),(912,1769950938648330244),(913,1787965337157812228),(914,9076816018191838306482),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,7748447747163028619411),(920,37782953708079374922121269),(922,3252489),(923,3318025),(924,468430992672825423),(925,981897982155915292),(926,3318031),(927,3350799),(928,468430992672219143),(929,25994340227052891329839108),(930,262470492037476332793191841836),(933,3350811),(935,3219749),(936,3252517),(938,3350821),(940,3252519),(942,3350823),(943,1769972931565568044),(944,1787960941393371154),(945,1783483730447679532),(946,1801471740275482642),(947,1819512527466643500),(948,1842030525603495980),(951,143615855595693014157250052100),(952,12027664488512367419431),(953,32946918275626545650696196),(954,1819486138784964626),(955,14352044320389790793794),(956,14499618272979467206722),(957,14794766178158820032578),(960,14757962747159198941214),(961,3350847),(962,140204712976574),(964,3219781),(965,3252549),(966,3318085),(969,3252551),(970,3318087),(972,14942340130748496445506),(973,2150158273189152981948456065581074),(974,14610298737421724516418),(975,125908511531209),(976,140202833805519),(977,544992186539229222),(978,2211030262614319319231187575676989),(980,3318097),(981,3219805),(982,9408974512256620175567),(983,123156644495412),(984,3252585),(985,119688231353262817271185436),(986,20605184107795874617124120365495451668),(987,3318109),(991,80273342496875),(993,92368775725188),(994,1026900988382969956),(995,900800198816596040),(996,954843394345042004),(999,1134987379439861884),(1002,1143994578694602878),(1008,963850593599782998),(1011,100065357119620),(1012,1035908187637710950),(1013,1008886589873487968),(1014,810728206269186100),(1016,544996034964398118),(1017,657604719426961424),(1022,9445872496856035664072),(1028,468426593351049284),(1033,544992186538844167),(1039,54429382639636),(1046,1819524075560099884),(1050,1148554809681100897),(1056,80273342496798),(1064,12818817077),(1068,1148544913740587177),(1070,9224493560170953719986),(1072,7969961830873688367239),(1074,2472124941596589654032),(1075,77078356066362584630313108),(1077,8301994210401719582854),(1078,15053034108739421585474),(1080,1108012515215138985),(1082,544994935452770340),(1084,68726255427661),(1086,77078171553884201188122744),(1088,563007134804353069),(1090,9445872504003465158832),(1092,1031448572636463213),(1093,5172633490890096238072543470485671),(1095,1148555359436914878),(1097,29139474292756),(1102,69219341984068278789578844),(1110,563017029469773901),(1116,3837377668281373466660),(1124,505136361888357663348114980996),(1129,2150098844208105591415719610859524),(1137,180759194819677270513513791497),(1142,1117012568181407864),(1144,3557163037),(1146,8560329705973257527462),(1148,8560329705973257527465),(1150,77380587539285586021261468),(1152,9445804950009323200717),(1154,2576121063724932449364843182899244),(1155,1148541615004549255),(1157,1116972980930379896),(1159,8523317279),(1161,8302007721203017785480),(1168,1031443076219117701),(1177,224853215207430),(1185,554003234286264358),(1192,2251609936497483573855380341899308),(1198,68725986926609),(1203,468430992672546863),(1208,17614238560735380151424580822768017425),(1210,3837377677628765970468),(1212,53332018634781),(1216,463922444504809545),(1217,463924093772251215),(1218,5704687638),(1219,69827377741886),(1220,51682885672982),(1221,563009333223923780),(1222,69825297276990),(1223,69823140833611887920095368),(1224,53332152991775),(1225,46733271195701),(1226,9408812373322977894601),(1227,68725987065933),(1228,1071984270166614182),(1229,1153061708313116883),(1230,69822545387549),(1231,102265387180181),(1232,8043667713235424002181),(1233,4899127313),(1234,51682885394454),(1235,9076811516241478590614),(1236,9445872506201884500116),(1237,140754603188460),(1238,77380661434359820211175599),(1239,9408839395470833500310),(1240,1139547610493419735),(1241,69827377725500),(1242,7969952822025367224453),(1243,7969952822025367494789),(1244,5570469917),(1245,126456656355462),(1246,140204713124076),(1247,495453140528439366),(1248,8006697641899207491636),(1249,1153013872040312932),(1250,12950091770787864870978),(1251,10847153946334090280966),(1252,51682885673030),(1253,140204712566957),(1254,1148557008301367469),(1255,64987179143083960426365063),(1256,54432134520902),(1257,119989023840511190087385094),(1258,1139538264443338948),(1259,74357498236005668642955430),(1260,8523368657784919367830),(1261,69827377872990),(1262,572017632124526614),(1263,140754468945981),(1264,972894631594926281),(1265,47834460618772),(1266,69827377872958),(1267,9187491977934352736390),(1268,140204712927420),(1269,8412724170455587283040),(1270,972894631259349140),(1271,1564720),(1272,787363113913812898912548536350),(1273,140754468774076),(1274,1148549309102653602),(1275,118761685950612),(1276,17282012711237326575327518455906025508),(1277,1153060609606459549),(1278,9445881522749001416894),(1279,5132024102819174754963721633185968),(1280,140754468577468),(1281,7969952819276588228755),(1282,8781695141206178586793),(1283,1148522920622260386),(1284,140754468438125),(1285,69825498669118),(1286,9445872507302470000848),(1287,1139532766213980314),(1288,46733808001044),(1289,1144045712428294318),(1290,9445804950007913750725),(1291,9445872504002324045993),(1292,572008835561537558),(1293,69825498578975),(1294,74357498235995219993215048),(1295,29140413816852),(1296,819740900598718549),(1297,1044961022799618212),(1298,69827377725493),(1299,12214853695),(1300,8560320698775009566884),(1301,9076816018191502762162),(1302,45633759518740),(1303,68725651447861),(1304,13540387581146570522690),(1305,274854729019115366590001463342),(1306,2576140874392781259207890914787391),(1307,100061867073621),(1308,8523218975),(1309,9445881522749001547998),(1310,68725584339004),(1311,8486403092793753395252),(1312,1139514621721690274),(1313,633900564823228747904940826758),(1314,2150183033198643116711202311913476),(1315,77380587570814081209483421),(1316,103912238432364),(1317,572010484829143110),(1318,454914145604223049),(1319,572010484829167686),(1320,9335097462319832735940),(1321,1139514621251829917),(1322,486445941139333188),(1323,3984965149814021595204),(1324,130300517498972),(1325,9224412492627606724791),(1326,981901280825409620),(1327,69827377856604),(1328,9335160511064878760114),(1329,9408979023552627589310),(1330,12214525975),(1331,90713266470932),(1332,68725987065941),(1333,1148555905367113890),(1334,454914145604149268),(1335,1134975282328625239),(1336,68725986730013),(1337,6510313551),(1338,314470321470415540720478142508),(1339,77380550686333686760734924),(1340,1153052362061512877),(1341,1153058409375523029),(1342,118761551200325),(1343,8389115957),(1344,972895731307806868),(1345,8412616116498780954676),(1346,1237000),(1347,100067437764742),(1348,8389042224),(1349,9445854497302006997193),(1350,9445804950007913095221),(1351,8389001245),(1352,98966516178965),(1353,1062977070777794597),(1354,414377898519330836),(1355,38387896255756103330676780),(1356,1071984268623085677),(1357,1071984266475053137),(1358,8560081976655523119113),(1359,70126147164337935236169813),(1360,810701265079681076),(1361,1237012),(1362,1026930678417760325),(1363,16711590056),(1364,563017029805252677),(1365,1062977067220328529),(1366,53332622876701),(1367,81919790981188),(1368,89618654216292),(1369,105011884277870),(1370,55528894382125),(1371,68726724927508),(1372,810740300292784213),(1373,9408947487359112798355),(1374,68725986992181),(1375,69827176357919),(1376,9408947493956987347007),(1377,563009333223923732),(1378,572025877857533981),(1379,554002134774620228),(1380,851279847053607069),(1381,68725651431484),(1382,563000536661000252),(1383,50583239688245),(1384,454914145604149301),(1385,136903627808916),(1386,105015575691437),(1387,1122324),(1388,382843355278901268),(1389,92367500353631),(1390,900812295524917382),(1391,46732801359908),(1392,1842000837849948164),(1393,468430992672694351),(1394,92368641007625),(1395,9335097462319832473769),(1396,10884056434532395089986),(1397,563003285574426677),(1398,609126650398519927660924878935),(1399,1139547610291798184),(1400,1220630),(1401,9445881522749001547966),(1402,136901480054836),(1403,15503581351),(1404,1067457028019355804),(1405,4899110917),(1406,68727664902197),(1407,8560320698775009263749),(1408,3556835333),(1409,14966071376),(1410,100062068465751),(1411,3556950035),(1412,563000534983155732),(1413,98410317651988),(1414,68725315903517),(1415,11275001879),(1416,16711483444),(1417,123616465476733269268643844),(1418,1153052362061488304),(1419,6936669407430662406172),(1420,117659019255878),(1421,1564732),(1422,117112082825237),(1423,7859258839078183280690),(1424,1144031964371361887),(1425,9224480046622218576019),(1426,138555176706172),(1427,16913473660),(1428,16711606324),(1429,14362632343),(1430,572013783363952671),(1431,4058752127208035762198),(1432,100066027806741),(1433,562996688168656916),(1434,139650795946157),(1435,17047216301),(1436,1121523316177813670),(1437,14362534021),(1438,74357239914028594649227462),(1439,9076811514592278274246),(1440,972895730301067411),(1441,9150553435095270719608),(1442,138546787311639),(1443,116554071703575),(1444,495453140528439334),(1445,9445881513402145570985),(1446,3837386689776091471910),(1447,8781695141208258961583),(1448,9445746394416463552672),(1449,9445746396066469306528),(1450,463922444504735766),(1451,9076843046387409870919),(1452,1153060609606852796),(1453,572025877991768095),(1454,9076843046387410083975),(1455,69824827531295),(1456,9445881518900173889726),(1457,77380661326261882268803241),(1458,9408911461862038323366),(1459,8302021240249378193558),(1460,4503229787095005882048728666259588),(1461,9408852906269715611798),(1462,9076816013242291151026),(1463,1144006672718143517),(1464,68725181653069),(1465,463926292795432998),(1466,69827377684511),(1467,8523409190730717003911),(1468,1044961022799618249),(1469,810717758291107892),(1470,9076870068535266418886),(1471,138550680191037),(1472,77380661402821425928437922),(1473,9445872506202756776100),(1474,77380661434359819607163062),(1475,119989355976491107170304004),(1476,122407650373614628820762655),(1477,139650191056927),(1478,9371972920119112179817),(1479,1026930674324283422),(1480,1026930678418055273),(1481,8412670170691841892436),(1482,98966516506685),(1483,1153045214564909263),(1484,9150490364358582894712),(1485,8412616116501197168692),(1486,9298185943824139755625),(1487,887268507200036962),(1488,123709488275652),(1489,123314344747336099095494722),(1490,1148544913941913769),(1491,527407190828243891917175726150),(1492,131400163344446),(1493,968391031363502228),(1494,1765480330611507246),(1495,262468981064678267941168398340),(1496,454914145604149277),(1497,53332018757661),(1498,382843355748802580),(1499,4685972948162437439538),(1500,1946222597),(1501,53332488708127),(1502,9445881521099733065823),(1503,572018182081609791),(1504,108311895253074),(1505,53332421550148),(1506,69825498669085),(1507,69825498669141),(1508,9445881522747390746814),(1509,53332421550111),(1510,5704507411),(1511,77078171589914098054824056),(1512,468427692862677060),(1513,140754468438203),(1514,609131789255712075314554159166),(1515,1823994134915096582),(1516,9445872502353392214173),(1517,1144034165945630846),(1518,981897982156251301),(1519,76774722469722402436710526),(1520,1116962534630105183),(1521,68725986992208),(1522,16912310332),(1523,118761551708181),(1524,564565040962561218607280554141),(1525,8389484636),(1526,118211795820692),(1527,968391031363379357),(1528,9408902454662783434928),(1529,68725651243067),(1530,69827176046639),(1531,3837386693622704341039),(1532,69825296998447),(1533,1220616),(1534,9150431836806961201300),(1535,37480722203628425615786028),(1536,110621398422651286210592814),(1537,9408902454111483855017),(1538,262472305868950137102397882384),(1539,262470492148165809933201719312),(1540,1040453574143418569),(1541,1639378441399271473),(1542,9076798001594171465878),(1543,1148557009711120606),(1544,1148557008100319422),(1545,468430990793400358),(1546,9298127387684947132540),(1547,2150158270771006118236879765995536),(1548,8389361709),(1549,454892702778163205),(1550,8389361723),(1551,4026900497),(1552,468430992873758767),(1553,247610980104290664207699984388),(1554,262473817100029646078455365636),(1555,53331683303455),(1556,1148538315999994054),(1557,1639378441399312433),(1558,9445881511203122577584),(1559,486445941273698372),(1560,980480551227314684194674253890),(1561,1513259508011958288),(1562,468429892825489444),(1563,20605184100368234123130393486312914948),(1564,9445872479811256221844),(1565,37480722140567033904218156),(1566,8523702366),(1567,8523595835),(1568,9076870067985376272585),(1569,1148544913740849353),(1570,468430992873545735),(1571,118211795779732),(1572,8560194582591139094664),(1573,1548350),(1574,140754468946111),(1575,69827176439887),(1576,1026940575633997924),(1577,8523849787),(1578,32947065962173524326260744),(1579,37782953708079925550268453),(1580,4612172464368527114300),(1581,207994783005536658841307095046),(1582,108312969494662),(1583,37782769240639187515318308),(1584,7932919706338728673308),(1585,8389091359),(1586,468427692459982865),(1587,1010191112170163812991679184962),(1588,9408979023553500029150),(1589,118211795386437),(1590,1040449725718405270),(1591,572025878662856735),(1592,76170185763930494244798588),(1593,3837377684776531107913),(1594,968391031027835037),(1595,1148541614937079953),(1596,9408947493956987895931),(1597,1783486482179801134),(1598,55531511914501),(1599,1819482840182947858),(1600,9445881522749001441487),(1601,17114833084),(1602,65894390187793823386845316),(1603,4624929188316085767854326434472084),(1604,269902968788186869195566759980),(1605,1837529677708247086),(1606,76471494859125663271723153),(1607,1153060607526084765),(1608,122608969900183),(1609,8523218991),(1610,9076843046387410460847),(1611,981902380337037398),(1612,9408879931166014644392),(1613,9408947493957323702462),(1614,614085362838499057492575682680),(1615,7969961829224622252167),(1616,1153060606586691772),(1617,9076798001594171441302),(1618,2576128491365168170659189658861612),(1619,50583642480708),(1620,9335115446478148223133),(1621,3837377671030823256069),(1622,1819515279198765102),(1623,131400163344478),(1624,999917878961684551),(1625,5192923330552204266939867678916765),(1626,70126220906306276918108296),(1627,8523368657784785150088),(1628,38388006931716396070641746),(1629,92365487071319),(1630,5839044627),(1631,69825498677279),(1632,56630687899667),(1633,8412697195593711812805),(1634,4058752127208774099017),(1635,68727664812061),(1636,122408425186410819356295234),(1637,119688342092277903713206338),(1638,9335065910730000933012),(1639,1148554809748152533),(1640,1139548159779184797),(1641,68725987065885),(1642,1819488887564034066),(1643,441403896880578610),(1644,9076798001593969074199),(1645,609136625549340423124380074134),(1646,1135007168165814357),(1647,959366236432547868),(1648,7859209291242790887558),(1649,53332622778385),(1650,1035950524204638342),(1651,574473094970082794893887996036),(1652,609136625549358428175966994566),(1653,8560262142083443769477),(1654,574473094970082798742581878982),(1655,7969952822025031950483),(1656,77380661434355418943291554),(1657,633901773896397117542921642069),(1658,8191327264457543311495),(1659,591805464962424588981524570308),(1660,9408911461862038323398),(1661,140754603188429),(1662,69826371133471),(1663,68916557090809215412502669),(1664,140204444549336),(1665,15302303844),(1666,139105000063201),(1667,140754468946149),(1668,4899127303),(1669,3837377677628094857224),(1670,9445777926760882086064),(1671,1134999475543875677),(1672,1067410293070250052),(1673,53332488675359),(1674,4990042280206309504225034221305990),(1675,1035937876733272169),(1676,4058752127208975425609),(1677,120410819035284),(1678,1044961022799421613),(1679,53332153073695),(1680,1062977070912282788),(1681,1121526065091354820),(1682,9076770979996407218326),(1683,815243902068105350),(1684,959366237707739270),(1685,9187519006128649724039),(1686,37480722203628425615786021),(1687,20605244974835051226356791550004461634),(1688,2150168177918503742550628840783876),(1689,3837377684775725768740),(1690,1031443076219551945),(1691,1031448024021876937),(1692,123709488275604),(1693,9445795942809799827632),(1694,9408965501757622247602),(1695,53332488708183),(1696,68725987041367),(1697,1315106070867517444),(1698,5704802357),(1699,9408979012556504359090),(1700,69827377520690),(1701,118761551708293),(1702,68725986992195),(1703,3557007382),(1704,9445746397715669582025),(1705,1153045214564901065),(1706,972894630990553221),(1707,1153045214564884681),(1708,161631296610313),(1709,1139534415682338961),(1710,8707908163812835532964),(1711,14227628085),(1712,74357719601440902302261449),(1713,9408884439714182586569),(1714,1153061709118496990),(1715,69825498636355),(1716,8781695141208057897161),(1717,5839020054),(1718,1153061707440578750),(1719,1148545463832068262),(1720,46732801359901),(1721,70126147164355531113824388),(1722,51682885648403),(1723,8449581680390569533588),(1724,1139538264443093156),(1725,17614238560735380151456110419145769004),(1726,140754468946125),(1727,9076770979996205965462),(1728,2555846082366163931527589801771038),(1729,140204444418249),(1730,1153058409308528856),(1731,1121520016569286804),(1732,68723033915428),(1733,9445804950007712161961),(1734,1076417492459208774),(1735,140754200355032),(1736,9076798002144061571207),(1737,1121518367436087431),(1738,8560050449808729710601),(1739,136904768757975),(1740,1139538264443338916),(1741,574473397570472581674774593668),(1742,8707908163813707849909),(1743,1153045214162190431),(1744,633901773859715317827228033172),(1745,1139541011276013700),(1746,572025878461669447),(1747,9445854497302006997205),(1748,968391031967555785),(1749,118211795853513),(1750,8560262141533687939208),(1751,1153061707239252158),(1752,8597029514596345782420),(1753,1130525566757953671),(1754,1031443076219478164),(1755,71335183677961894102401192),(1756,118761551200403),(1757,9445804952206936891567),(1758,1040457421158785193),(1759,1139534415481462938),(1760,57179504140296),(1761,1148541614736162970),(1762,9445872495206566863053),(1763,8781695141207319584934),(1764,9076798003793396162695),(1765,1139536614907093149),(1766,9445881511201511907504),(1767,9445795942808591663279),(1768,9445881511201579065520),(1769,4990042282019735149658621567631494),(1770,584377824689863841435209760933),(1771,463918595878494230),(1772,9076622340864584368191),(1773,9076798003793396162710),(1774,70126147096801536703266948),(1775,8560302678878136598664),(1776,139103590686908),(1777,7932955736241568268438),(1778,17114833125),(1779,1648386740299874343),(1780,140204713017569),(1781,1144037465621381325),(1782,88255422209552704338296836),(1783,4464607518428148342854),(1784,64383048432322900221247622),(1785,10847153946333888954374),(1786,1040457421293019305),(1787,15089819494550180372486),(1788,563003285440069692),(1789,1013429776953188487),(1790,9445872513896787853474),(1791,51682885648415),(1792,51682885672991),(1793,12027736547755672788998),(1794,9408839397120100843670),(1795,8523538463),(1796,572025877991931983),(1797,8389115933),(1798,9335097462319832539309),(1799,1031442526463664276),(1800,563003284634443793),(1801,4021858626415561875526),(1802,1026932878649892999),(1803,70126147164364328548991125),(1804,572025879535558743),(1805,609136625549358436973267959942),(1806,1031441426750709908),(1807,40878466961410820634091620507504132230),(1808,81917173448740),(1809,140204444393673),(1810,68916630976877348584063108),(1811,139652338819167),(1812,1153045214162182304),(1813,103913848479780),(1814,9408852905719624155286),(1815,105181121517887267174752284),(1816,69825498677335),(1817,1153045213960806560),(1818,572010484829134927),(1819,118761685950597),(1820,14026547294),(1821,14966988897),(1822,954875284611965093),(1823,999917878961578119),(1824,8523409192380991725769),(1825,69826371084375),(1826,69826371051551),(1827,50033618206751),(1828,252563344724350999821138575364),(1829,2576128491667288936085707345477676),(1830,4464566973385440542788),(1831,124808865546388),(1832,5838725128),(1833,6510329933),(1834,7859069666459330330756),(1835,1035927977974374501),(1836,1035953270835585129),(1837,12876304794493026664514),(1838,20605184100368234344513846969725632540),(1839,262463237744553761983627837444),(1840,119860593524904),(1841,172881887401904745725890694958196736540676),(1842,423386199231815687),(1843,1071983720276615337),(1844,21763099804354644795244548),(1845,3910970977696532979718),(1846,1008926177124515936),(1847,9445872507302469804233),(1848,262470492037476332790507159556),(1849,999917878961954963),(1850,454910296508039221),(1851,71939646596761015184359593),(1852,2150173130585465956269840052797468),(1853,572004986935435337),(1854,5838725140),(1855,2150185511194673953726374917365780),(1856,119860593524918),(1857,8560329705974398263431),(1858,119687567288493311217205314),(1859,1648378493358686257),(1860,631424986976139917556459077794),(1861,2150158272886700121074969509773318),(1862,959382182505652357),(1863,69824827506719),(1864,15089756444153316786180),(1865,9371909829592087273534),(1866,5192886188119527005903294519705737),(1867,9076870067985376362662),(1868,2150187984958800258232302042628102),(1869,21104030036374498170841165133007650847),(1870,46732801130504),(1871,616563660990074482535658275016),(1872,47834460618805),(1873,12839492374438441771036),(1874,614088385005411083378028503060),(1875,52231030431764),(1876,9445881521099197178046),(1877,6612318099878378303702498200322054),(1878,46733271146532),(1879,7342691439533838475398),(1880,1450046),(1881,46733808074805),(1882,3394583752918373408805),(1883,11275001876),(1884,38387305919408949462474773),(1885,1315079681447600149),(1886,468429893160902701),(1887,11275329623),(1888,1842030525804879918),(1889,2535563670948496279326199804018734),(1890,9076622340864583655447),(1891,68726725238869),(1892,98410317652004),(1893,1652879341253935148),(1894,8301994210404135673992),(1895,1035941177416278183),(1896,17047027799),(1897,69827377856572),(1898,257522661627091300586346299396),(1899,21104030009139818081447655068085469228),(1900,9445872502352250314772),(1901,4058752127208505663561),(1902,572010485164728400),(1903,1035941177416278159),(1904,454910297112125460),(1905,454910297112125493),(1906,2150158270771006118239077111218180),(1907,68723436593188),(1908,572024229798355023),(1909,1819482839713095684),(1910,68725584339012),(1911,563005484866117705),(1912,572013783632502857),(1913,32947139744644019507281964),(1914,212945635988693620552458354692),(1915,123315119551120691188826178),(1916,1139534413400703063),(1917,53332488593477),(1918,68727664844845),(1919,11275001864),(1920,92365285679189),(1921,123156577378391),(1922,8389492795),(1923,247610980067397176060280905734),(1924,1153060608197296297),(1925,4630675461),(1926,8449424029661579591814),(1927,4612176961917619044372),(1928,98961885397015),(1929,19949416080169151068422148),(1930,55528894341140),(1931,98967321501781),(1932,8560302678878136615108),(1933,8523409190730717511876),(1934,9445872502353056833712),(1935,1564849),(1936,74357498236005667501957255),(1937,77078245480485829779775631),(1938,7181320242),(1939,1148544912062988454),(1940,140203236565190),(1941,262474119626695511910847709250),(1942,9408695262138332397718),(1943,119688268305299409180672066),(1944,1139536613296603300),(1945,1783483730783207455),(1946,2028451434957481487536541967368196),(1947,9335083949319912857620),(1948,140203236565158),(1949,9445804946159153053865),(1950,1157564204535513140),(1951,10810242428942808555524),(1952,1130533264413204676),(1953,141304224202848),(1954,129757876101316),(1955,8449419524959822987316),(1956,981897982156111924),(1957,1067443828376248418),(1958,9335065933271197286416),(1959,1135026966690889852),(1960,1035947774888738918),(1961,1148544911861424294),(1962,98961750999061),(1963,10773348928149528936452),(1964,16617074155171688346079515024168206342),(1965,490279570148915054280358805576),(1966,1044961022799356068),(1967,1044961022799356073),(1968,125909249401001),(1969,1044961020786090148),(1970,125907236135081),(1971,92367500582999),(1972,77380661434346622783234227),(1973,100067638419477),(1974,1139536612960837796),(1975,10847153946333888954391),(1976,1819512527668027438),(1977,1842018981268070406),(1978,1476534279),(1979,262469585601393064299836129300),(1980,67623992074276),(1981,77380661434362016550019234),(1982,102266461036706),(1983,92369446740029),(1984,633902378433319108630298624204),(1985,810700165568127028),(1986,1135006070466060309),(1987,468430992873914404),(1988,1008905279020638229),(1989,60755385385630143480086664),(1990,9445872506199065510045),(1991,9445795938959898312873),(1992,2150158270771006118243477641142318),(1993,47832312832029),(1994,3837341644433029382212),(1995,4026900517),(1996,98964570038324),(1997,824251651749404776),(1998,110621398517228526578942012),(1999,1153045214564835488),(2000,1139534415682724000),(2001,69827176136751),(2002,1116958684795887703),(2003,1117015860944035927),(2004,810717760304373812),(2005,136347965653055),(2006,1116962534965837911),(2007,1116962534630088791),(2008,1139548161390158012),(2009,428359293447726618612752400430),(2010,9076843046387410395302),(2011,1139534415279685777),(2012,139105000005857),(2013,1139536614974103716),(2014,9335119980315284979874),(2015,574473397570472579475550011524),(2016,609136625549358410580089585726),(2017,47833655009297),(2018,50583374045252),(2019,98961885397012),(2020,1148554809748234456),(2021,572004986935435334),(2022,572013783364026447),(2023,1044961021390299300),(2024,9408956494009484279928),(2025,609136625549358421578226147490),(2026,626473529050426283463456137378),(2027,31435797993673398306627605),(2028,109407715909714),(2029,574469467639149535459931775058),(2030,1044962118283944007),(2031,136347495620628),(2032,3136216737647807332357),(2033,100064081977431),(2034,1112516666678870180),(2035,1008876143908749399),(2036,1134975281657454645),(2037,3837386691973973352455),(2038,2535563671855448907461402672087084),(2039,16617074155171688346047988177509171206),(2040,8301989711202689261700),(2041,262463237929012188374643032068),(2042,1153045214162165920),(2043,9445795942808457650352),(2044,12214525972),(2045,100061397295157),(2046,1008906380478423093),(2047,2150190460839210870385628521054212),(2048,314468808947960346194156240900),(2049,1139536614906994852),(2050,3556909061),(2051,270245116042616837),(2052,3837359656632313847816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402e0818347165d 0x3eea806ca530db1 0x32bc147500f82ae 0xfe41fa855a995f) (w 0x1bf41ff89fca023 0x175c54550138d5a 0x3a2e17a8e8aa02b 0x2a2a80bc0d90229)) (q (w 0x18bc29e4a8b8bc6 0x406e2ba845ca033 0x407646d84b311a9 0x407e19181770b21) (w 0x1e5a810c0610b6d 0x10dc22d8eab1bee 0x408e31d85b29d57 0x3cd278ec42b1e39))) (q (q (w 0x272279acd45045e 0x643e349c985ee 0x308a812c01d0026 0x116a785c9e31e16) (w 0x13b621b8f0b09da 0x13b2785c5bf1151 0xbd408a810301fa 0x18c479d44ed93c6)) (q (w 0x409e5c888db11be 0xa0a80cc3512031 0x20481142838c2a 0x2942811c68d0396) (w 0x184c32f4a51863a 0x40ae30a81caa053 0x19dc3588c950dba 0x78432b502d8db2)))) (q (q (q (w 0x4a426941e18c2a 0x35863178d60a05f 0xb14818c63519e1 0x77c32f503394a6) (w 0x36dc2c78393206b 0x163a1c9c5dd0b1a 0x163a81acdb7206a 0x1b6a81bcdb703be)) (q (w 0xb3c53a50398d5e 0x72a81dc6eb0dce 0x19dc358903d992a 0x163c6508e3ca07f) (w 0x1c4c5ac86770b1a 0x3482820c5dd0c1a 0x18ec5294d218b92 0x1a7c657504399e2))) (q (q (w 0x98c29e4caf8cee 0x411e31d8cf0a08b 0x40527acc0fd1eb1 0x102c2a550158d0e) (w 0x3ef63588fbca093 0x92230cc6190da9 0x2e2c41e49f193e2 0x412e11687449717)) (q (w 0x294c36c8fbd0db9 0xa1e14382c69f7b 0x2d3a826c69f13bd 0x133c227463b8c76) (w 0x296c14c80c7818e 0x129c72044cf8472 0x38162988e049c83 0x38da620c6931881))))) (q (q (q (q (w 0x177c7e74e378942 0x40662e990189f9f 0x2212640c70b1901 0x57480748858e2e) (w 0x3c7638b8f1ca01f 0x358264ac6951929 0xbe45d74d618ba6 0x30ee0ea8c3a975f)) (q (w 0x308a723c43d1c8d 0x1a447444c2385ea 0x3a7e2528e9e9d13 0x392266dc69319b5) (w 0xbdc7834e4985ee 0x2d8e3888b629e0f 0x2912819c7092065 0xbdc74c4a4585ea))) (q (q (w 0x3da61198f689d33 0x27fa7ffc2f71ffd 0x30f454b49ff9e3a 0x32ce2ea8cb2952f) (w 0x6a20d5c7170355 0x170468c41a997b2 0x34660258f0697b3 0x20e20d5c5eb0355)) (q (w 0x9cc7fc4f079a26 0x1ac4815504f9d6e 0x40ae52986d90dba 0x46a828c6370cb9) (w 0x3f24459505380e6 0x33de67b8654a0ab 0x9b2827d04f1fbd 0x1b6a82bc66f0cf6)))) (q (q (q (w 0x3d0436d50598cee 0x177c4ea4f41860a 0x27348238a40a0b7 0x36440b49cd93d2) (w 0x22bc5538f16a0bb 0x417e03483989e2f 0x36440a50618232 0x8161028f38902b)) (q (w 0x30e435881e9190d 0x1972643cc8f0dba 0x27ea100cdfd0402 0x321e38b82c3190e) (w 0x3daa831c7131b1d 0x9d48278f1704e6 0x37c46550659e2e 0x2392827d065209e))) (q (q (w 0x413c8328f1704de 0x3c2e78588a69e2f 0x2c2de8f4113c5 0x7645254f419e2e) (w 0x379478541d98a0e 0x216c4e58a070f0a 0x9f413d800b1da2 0x3ae2827cf170d32)) (q (w 0x1e12832c507187a 0x229a833c9cb140e 0x1b5a834c89f0b8a 0x18b4503861503c2) (w 0x78635687090f0a 0x10dc28386a91495 0x137c26a8e988d53 0x10dc23f804f1d56)))))) (q (q (q (q (q (w 0x141c52586a90daf 0x183436d46a9886e 0x141c61e86a89d57 0x13f47ec8cf88d53) (w 0x159c6ea8d209fb3 0x1aa66a286a89bab 0x347c23e83e30dad 0x233c42b8e270b8a)) (q (w 0x11cc4b189771222 0x281a36bc00b086e 0xa0e38487850506 0x408a36bc6d712ad) (w 0x35920dfcf7d037e 0x1ab4384862d1fb2 0x2c2de84370dae 0x37f27eccf170b2e))) (q (q (w 0x13f423e833510e2 0x1b5c38487851aca 0x3f64338867702ba 0x3c5c2cb904f086e) (w 0x39f406f88ce8daf 0x5646fe4fd990ae 0x11f419a8d6f10e2 0x1e146b2868d09fa)) (q (w 0x1b5c38b8fd90d5a 0x3c5c00585bd086e 0x57442c46d7a09e 0x16fc4b642838506) (w 0x16fc4624fd992c6 0xf8c74c506b9186 0x2f2c23e8e651ca6 0x253442685091a3e)))) (q (q (q (w 0x10dc2e285bf12ca 0x14246ff4e658016 0x10dc732894b1096 0x2532732cf170dae) (w 0x395c00549eb93d6 0x13f46ff4e579e2e 0x10ac50b8a071702 0x220c48e884d142f)) (q (w 0x16f421b85c50b7e 0x1c248278f170016 0x285c48d506d8d22 0x256443f884b0b86) (w 0x16f421b869120da 0x2c7ec8709209e 0x395c46e4a179e2e 0x1b5e73286d7142e))) (q (q (w 0x1c7c23e83c11ded 0xc141e783131d4a 0x114406f89e308b6 0x2c2de8699086e) (w 0xb2c3764a179a8a 0x14f433f862104da 0x11fc19a80f90b6e 0x395e28386951496)) (q (w 0x1aa446d4e659296 0x237400585c50b2e 0x285c48c4ea5916a 0x17142cb86a9129e) (w 0x3e6436b46a98016 0x3bdc3548e649def 0x16f421b8ea50316 0x3c5c36b904f0016))))) (q (q (q (q (w 0x39964708a168d53 0x3a96703884f142d 0x3c5a77bc3351965 0x3bdc23e4ea59d4a) (w 0x2e3c4ce851b1042 0x413c21b8ea510de 0x3c5c00585c50e2e 0x1aa436b8f990d2a)) (q (w 0x2c7328b908d53 0x3c5c36b86a9116a 0x3996703884a8d53 0x2472354c6d70d52) (w 0x17142df8965142e 0x41ac7328f170016 0x3c5c00586d70d52 0x16b452988328d53))) (q (q (w 0x325481f89571d56 0x2b9c8078695174a 0x2c2de8567209e 0x379447445ad9e2e) (w 0x3ce40cc8b4a8daf 0x285e3068d210e12 0x285c46785ad0dad 0x3e622d6d04f0d52)) (q (w 0x163418285ad1d42 0x16f4354860d0ace 0x291a2d6cf170016 0x1b5e38b900f0c1a) (w 0x16b438b88fd91fa 0x3d622d6c6a9209e 0x45414d804706f2 0x37c4f18f410236)))) (q (q (q (w 0x35142b5800b086e 0x285e354860d1e2e 0x13b640c8a9109d9 0x15ac35d8a170d55) (w 0x166423e46ab8d52 0x399616a883a9697 0x10dc52585990dda 0x1aac46085070016)) (q (w 0x285c78b85ad118a 0x25b4819882a8d57 0x8747de84ec9d43 0x23142e188bb1e3a) (w 0x16b43558717142e 0x2c354856b201e 0x23a2276d04f1e2e 0x413c27685ad84de))) (q (q (w 0x20f46798d128d53 0x1ab438484ed11b6 0x413c276826f0d52 0x13b4137904e8d53) (w 0xc140ec8aa48d57 0x114423984b713c6 0x1aa446d8699086e 0x236a0ecc6ab1e2e)) (q (w 0x1aa435581d920ca 0x34641f18e7e83b3 0x46c5258c3d0a96 0x4542a380fd09be) (w 0x141c4e4843713c6 0x27262df88288d53 0x3aac1618b3113c5 0x3db433b830504de))))))) (q (q (q (q (q (q (w 0x413c0ec81711f76 0x2f4c0e541d989da 0x16fc4414a179482 0x16fc48e4b3190fe) (w 0x170c4ac4bd38b8a 0x2d92679cbd31236 0x5640ae88950c5a 0x165c10e902696cb)) (q (w 0x39fc4318a169cff 0x1aac2a0904f0016 0x1c5c2768f170582 0x1fc0a44e7f83b2) (w 0x2c73f8e589d4b 0xc0a355c6ab1e2e 0x39fe00c801d0026 0x76435581712005))) (q (q (w 0x1b620ecd04f09da 0x8e481144ed8cee 0x12c434e46ab8cfe 0x3bde38988ae9d57) (w 0x26343738c4f1469 0x3c5e1b9854a946b 0x4527a0c22f0499 0xb5441c4f5981fa)) (q (w 0x400e08181149edb 0x3c54127816311a5 0x419617582d3204f 0x1e6470184c308f9) (w 0x40c23f4e038f2a 0x1e6470184c320db 0x41be41682ea9c07 0x2294838c7151b4d)))) (q (q (q (w 0x11c2839c8af1142 0x3a46dc50758076 0x41de318865c9b73 0x41e6195907515fd) (w 0x40b46b086130789 0x1b7427686950ba6 0x292a83dc6d90d5e 0xdcc698907d887a)) (q (w 0x152a83fc071080e 0x8ac13650819c6a 0x1c5c3848956a107 0x421e07a846aa10b) (w 0x1abc2228b231a96 0x6de0db8780a113 0x1e060c586951c3d 0x92c62782d31f21))) (q (q (w 0x19ac331843d131a 0x141c72b8c3f1ca6 0x13b400b87809c3f 0x1a54239907b205a) (w 0x45476282ea9f23 0x46c1098a9ca05b 0x2a76127815f05e2 0x3e4414d8fc70316)) (q (w 0x395c17c8e1e9f23 0x62c42b8507187a 0x387e73e88491cfa 0x40b61548b0b2059) (w 0x28d270fc7091c3d 0x394c72b8663087a 0x22dc46088cf0a0e 0x165c3848e1f118e))))) (q (q (q (q (w 0x5cc57f4a358316 0x28d47c84e1f8ace 0x26645764a359d6e 0x1b9c16586210a7a) (w 0x141c72b8663131a 0x8341714aed8d2a 0x13b435890570b66 0x1c5c0c586950db2)) (q (w 0x45407c8a9d0536 0x5746fe4e578316 0xbfc47c4f918cee 0x7ac821507b8606) (w 0x1c2c36a8811106e 0x40b472b89e90d5a 0x3f1c0c586951cfa 0x89c21890769caf))) (q (q (w 0x3ada7e3c7172056 0x1d9a51aca351cae 0x3ada14fc29f055a 0xcba51aca350baa) (w 0xa42be4e5787ae 0x278433c8d04a087 0x28d47fc50778c26 0x422e116824a946b)) (q (w 0x242a846c0e90fd9 0x39f4424508f81d2 0xa9c7cb824ea123 0x424e815881a9f2f) (w 0x61e0ac818b030e 0x19bc33b869f1f81 0x5c7be88849f83 0x11bc31783611986)))) (q (q (q (w 0x1ac435785b30b6e 0x175433786770cf2 0x6b43188e94a12b 0x1a546598f7d0396) (w 0x204415e883d106e 0xa6c0f5824902be 0x61c84a86d90daa 0x35c06584730baa)) (q (w 0x3a561b4856b0a36 0x180c4298b8f0af5 0x9140c390950daa 0x32c2398e950cd2) (w 0xda42b5851b01ae 0x3a546ab88429d2b 0x212a74ac51b09fa 0x36d247ec51b11fa))) (q (q (w 0x3a5447e4db5895a 0x23f628d8849146a 0x11aa74ace071021 0x425633c9095095a) (w 0xcd432e8405174d 0x294c6598f7d0c62 0x214c41b8b8f0d2a 0x210c15e85d5107a)) (q (w 0x2e9e23990950db2 0x406423584450a7d 0x39da84bc4ad1aae 0x39142418621066a) (w 0xb1415e8ba70202 0x425c2ea90950db2 0x3a5436b84730dbe 0x28d406b80cb030e)))))) (q (q (q (q (q (w 0x2e9e70388488daf 0x356a36bc8fd0dae 0x7417e48fd828e 0xcac19283c50032) (w 0x74180846e9ab7 0xf1400c80131986 0x1b5e36b827c9987 0x76473bce071089)) (q (w 0x62c57646d78dae 0x1b5c2ea82791d2b 0x175474a46d784fa 0x37040888d6aa12b) (w 0xbdc17c847ca133 0x2e1c1f58c7aa137 0x20f263dc48313ba 0x1c5c5d3509d9c0e))) (q (q (w 0x12c72446d78dae 0x425684a909ca13f 0x390c50582d31cc5 0x398e2038d31087a) (w 0x398a84ad0951d7d 0x425436b4e638a0e 0x42561e483808daf 0x342236bc6d71f31)) (q (w 0x7f44c64d098206 0x277663d89dd08fe 0xfd4197800d1485 0x184c30684851c9e) (w 0x32cc318821d1f6a 0x218c40d902b148e 0x1c4c13984b1030e 0x35c34380cb20c6)))) (q (q (q (w 0x61e36b85d9146a 0x7640c3827311ad 0x174483941878dae 0x1b5c343869903b2) (w 0x398c2a543f5830e 0x12162838c3d0776 0x5640c7900d102d 0x141c06b8aed195e)) (q (w 0xfd438985d104ee 0x61e0c38a350dae 0x1b5c1facaf51169 0x411c8064187830e) (w 0x722ecc6ad072e 0x14a439d46d7824e 0x37a46b28c810c26 0x20cc41386ad0d1a))) (q (q (w 0x17547e3473ba10a 0x225403988b3101e 0x290c72888569487 0x61c51a80d70e76) (w 0x184c2948cc2948f 0x37a46b28c811bca 0x32c52386ad0d1a 0xda40c38a35210a)) (q (w 0x255c2ec88da948f 0x64484b45d990f6 0x2254493886b2056 0x330c1e2886a8323) (w 0x379430985290032 0x1a346f48d651902 0x176452381910d5a 0x35c06584730e76))))) (q (q (q (q (w 0x6460c39085146a 0x235c2ecd0331401 0x3594640852914ba 0x208c49586ad0d1a) (w 0x42140c888731272 0x28d406b818703b2 0x1204282909e8323 0xf8c61b473b88fe)) (q (w 0x4642a58e530096 0x4044c88e471a26 0x25dc4888e2710ae 0x31343c2486b88e6) (w 0x21ac523c6ad0e12 0x28d406d81870d76 0x9cc45941918322 0x28d613988a090d7))) (q (q (w 0x61c0c88a47119d 0x16ec0d185b0830f 0x11fa57ac66f0cee 0x31ee2888c4d887a) (w 0x394c2a58bc51861 0x1b5411c8af89863 0x2be682b826d0db2 0x322a657c2a905d5)) (q (w 0xcbc2344c8b8ed2 0x216c8078b309967 0x398e2df895a9bd3 0x37527e3c3f906c1) (w 0x411e3068dd58b92 0x120a5cfc603173d 0x1cc4915073866a 0x16404850979016)))) (q (q (q (w 0x427e22286828123 0x42860ad815d078a 0x15a416382890d05 0xc442228de5072e) (w 0x1b6480686ad0f0a 0xa263568af30c6a 0x292a56ac1b915a9 0x179c7554af38cd6)) (q (w 0x429606b811aa147 0x341c78486af1ab5 0x429e3578d069e13 0x42a6009801d01e9) (w 0x3b62855c67908d1 0xa22856c46f0196 0x42be43d8691140e 0xb1c858d0331131))) (q (q (w 0x11144598dc30516 0x42d62948d64a167 0x802859c6152165 0x12b434687010bde) (w 0x1e84640852f0c66 0x42cc73088b30836 0x22ca100c6d10c26 0x216c10045ef9356)) (q (w 0x379445942018bde 0x42848188a168bdf 0x1ab416086911902 0x1aec4e146d199f6) (w 0xe5c85782789357 0x18d467888daa063 0x11cc1cb9031142e 0x373c0e54cf190f6)))))))) (q (q (q (q (q (q (q (w 0x19dc3588ae71efa 0x218a6e7c5e10c1a 0x3f0c7a650318d22 0x40cc09a883d11aa) (w 0x14a46e1828b058e 0x3d361cb89e9088a 0x330c00e903301e9 0x27a47a68e810026)) (q (w 0xcf44b64f4d99f6 0x394441984831486 0x13f442b8f930202 0x215c7e1880e9487) (w 0x134c14582c711fa 0x341436c86151486 0xb1e46786af088a 0x17543108bd912d9))) (q (q (w 0x1ac47be88850cb6 0x2f6c30984251a0a 0x3d344b18927058e 0x14a409b90a8858f) (w 0x219e67d89e910ce 0x11ac42b80cb1cf9 0x3ac7124f4d888a 0x11146e1812b001e)) (q (w 0x42a673e88409c4b 0x6400e90af8196 0x33ec71280131986 0xb0450b81c30352) (w 0x3d345ed4cc38b5a 0x3cec44286351c4b 0x87466184ad0bd6 0x11ba661c2c1142e)))) (q (q (q (w 0x100c09b83651c2a 0x3e846fe820b050e 0x14bc339868d0e02 0x27a46408633072e) (w 0xe5e20d83b50d5a 0x20cc03988fd101d 0x290c42b8f931ca2 0x11cc1cb8927119e)) (q (w 0x18cc2978098872f 0x7040e388950d5a 0xd921cbc3970133 0x52410584030122) (w 0xed429787011f42 0x285c31b841b077e 0x131c5c340918582 0x1f7c3bc83c11626))) (q (q (w 0xc2431587dd0fca 0x15e466089bf061e 0x249c4b68563067a 0x2444b189771222) (w 0x197430185bd0baa 0x7bc10e86370cb6 0x106c1f08473142e 0xe5c0d480990582)) (q (w 0x78c52981488123 0x225479d821d044e 0x38cc6ab87a107fe 0x32ca048c091095a) (w 0x373c78440999a96 0x78e20b85548353 0x3672105c0bd01e9 0x341c4f98aef0cee))))) (q (q (q (q (w 0x2621b2c5dd0c1a 0x2e7c23843978cf2 0x32c75b44c79352 0x12bc2b184c71353) (w 0x131e25790631152 0x361a521c66f20e1 0x42aa577c4af1b42 0x161e36e86d90b0e)) (q (w 0x290a5cfc3c50601 0x161e25786d90b0e 0x285a521c69111ad 0x13f42414a178582) (w 0xc561e883149b0f 0x19ac6cecab51cd5 0x373e273854c9b43 0x1bc3964e15881a))) (q (q (w 0x400c784c3b3180e 0x2f1406b811b1eb2 0x3cee283854b1ca6 0x216c2398f7b0511) (w 0x3d3644c86910d5a 0x427c1884f7b9166 0x8cc8338a070ad2 0x3dec35689cb0d22)) (q (w 0x11cc42d88b31132 0x272e2b187388623 0x20e4487904d157d 0x30ec12288749ef7) (w 0x307a61dc2f1204e 0x38d46038745055a 0xc467bd8310855b 0x152c7298bc50559)))) (q (q (q (w 0x415a156c507187e 0xb2c44c80f902fe 0x227c3758b55169a 0x11cc4e18b211152) (w 0x42b418f8d170d3e 0x15ac35d823f208e 0x27cc68386791bca 0x2e0c12d846e9387)) (q (w 0x26ae2b589aa9707 0xbc41098e390cb5 0x285c5c18d5b0c6e 0x19e4306885b112e) (w 0x27cc14d8d070d5e 0xc444e189ab0a0e 0x87e10f81ca8623 0x3872188c3111149))) (q (q (w 0x42ac36c49ab8196 0x41fc5dc8d309387 0xb4c5fc82ee9707 0x152c71a8b83055a) (w 0x22cc5908bc51ca6 0x22ac44d84730e12 0x46c0118130855b 0xab4188402381aa)) (q (w 0x2afc41c40d58a82 0x38d472e86a70263 0x1aec72985470a96 0x22cc455889b03b2) (w 0x150418887091642 0x30ca06ac0d508e6 0x1ea43948981200a 0x1a9c1538f71152e)))))) (q (q (q (q (q (w 0x11fc07e8a0b05a6 0x33fc09e42ad887a 0x396c27c431197d2 0x2a5e61e89768f53) (w 0x420255fce031959 0x188432c4b838a0e 0x1b9c0fe86289773 0x11fc0278e9897d3)) (q (w 0x3a1c3764c3388fa 0x199c7b78482995b 0x151a67fc981067a 0x418271ac4ff09b2) (w 0x1bb272dc33508f6 0x1eac7174e9985b2 0x260467f843d0eae 0x20f434882889c5f))) (q (q (w 0x40aa7bdc83710ae 0x20f47bd881105be 0x1e727bdc709106e 0x198c21e87591dd2) (w 0x33fe61e898119fe 0x400e2fa8bd912c9 0x2dcc3bc81fb1759 0xc625b9d00317b2)) (q (w 0x2eb61c1837d0052 0x400e06d80cf0e59 0x3a142a583730905 0x136461b50059c2a) (w 0x151c729848307c6 0x103c6e7504d8a96 0x401403a904d1d0a 0x33439187210e66)))) (q (q (q (w 0x294178440f804a 0x179418f83988e67 0x199c23a859e9b9f 0x10fc06d8e68a00b) (w 0x426c23f81150232 0x30da826c483068e 0x11fc08a843d01b6 0x418672985472136)) (q (w 0x391c4c883431cb9 0x238441e90679f26 0xa22838c1d90d76 0xbac16590132142) (w 0x1c2467d8c830536 0x1a44356854108e6 0x26044dc8e2e8513 0x102c02590609c5f))) (q (q (w 0x152c82681190906 0x301c0378ffea027 0xd0c06b8e350236 0x26e439c8e5ca09b) (w 0x41c24dcc667087a 0x151c729909b0512 0x10fc07250618a96 0x120c012804b081e)) (q (w 0x426c08c811508fe 0x7644638f11081f 0x1962830d0610d76 0x30ec48d85e10c1a) (w 0x166c178866d0426 0x390c15682d30c42 0x10144938c3f1416 0x397426284790206))))) (q (q (q (q (w 0x426c80980fd209a 0xd0c2a58e53152e 0x166e2a386bb03b2 0x158c1698c3b0cd9) (w 0x212c61f8a0b055a 0xab654b909b10ae 0x410e58081632085 0x131472982ad0a95)) (q (w 0x69c2ca42ad8a8e 0xab4306831f1b9e 0x419c202859b0bd6 0x397423c83350206) (w 0x38bc80980fd209a 0x394c54b909b01aa 0x7641a185470a96 0x1aec4dc847d0d76))) (q (q (w 0x152c729909b03b2 0x233a156ca970a8e 0x4184156859b9f32 0xab414488de855b) (w 0x33c2424289830e 0x426c83f811b1602 0x18a2242ce530a96 0x39745058e4305a6)) (q (w 0x12147018f3b0fc6 0x2314144896d1706 0x151c72982ad12ca 0x76435d909b0a96) (w 0x207c7b74289830e 0x46c23d83c1004e 0x1ea43ac80d7022a 0x13fc2828e850766)))) (q (q (q (w 0xab42738f7a855b 0x15040ec84730d76 0xab614485090a0e 0x40c05280270edd) (w 0x3e5c0f98285045e 0x93c12581150236 0x23c415480d705d6 0x11cc156854d1ef6)) (q (w 0xa2428485070a82 0xa24284884f107e 0x20ec14484731c4e 0x142442682890a12) (w 0x103a052c1870512 0x764052823f14ca 0x354052826f0d76 0xa1413788e0850b))) (q (q (w 0xa1658280a501aa 0xa12144c5e51451 0x29606a80a504de 0xa162cb8de51cb1) (w 0x292156c5bf1095 0xf5c2c64285850a 0x166452543d987b2 0x3cec3d4843d1c86)) (q (w 0x141c5c18e311ca6 0x76435d88e111d2 0xa1405285c311a2 0xa160c388df116a) (w 0x20f42848101081d 0x238411f81d90d76 0x2d2c7214285850a 0x3cec3d4440f887a))))))) (q (q (q (q (q (q (w 0x141c84085471ca6 0x1216009830088f7 0x67c6a38dcd088a 0x1ab4591818904be) (w 0x97e3848cfb0d22 0x3a82273c0d72059 0x1b7c59890331392 0x1ab405282850db2)) (q (w 0x97c27345998e12 0x16f406a86910b32 0x2cc42b48cf3050a 0x2afa12fc0a520d6) (w 0x282c721840f05a6 0x38c42a58e5308f6 0x141c5c18c3d1ace 0x1aec835825f1fb2))) (q (q (w 0x294679836903b2 0x97e14280d504de 0x11ee4b685c3124d 0x394c1b8907d1cb9) (w 0x141c5c185470a96 0x23142e188ba86e3 0x73c31089f08b33 0x2fe441687830cb2)) (q (w 0xecc3cc84050426 0x152c72982f105d6 0xaa44ce8e351706 0x18a62838c3d1ace) (w 0xdc472e840f1239 0x2e0c2a3854b1ca6 0x18a42838c3d1ace 0x1aec2cc8de508f6)))) (q (q (q (w 0x183405285bd03b2 0x35c449437184be 0x66c1364783919e 0x3e62449c67f0ce2) (w 0x18a60af87830c52 0x60c14d80cb1539 0x20cc65486db1c9e 0x1b6a4dcc677119e)) (q (w 0x27c633b8e4f1c56 0x379431489b91f32 0x3d94798858d02be 0x2942de8371063e) (w 0x97c807860d050a 0xa1406a826f01aa 0x354142826f030e 0x35605f80f4814b))) (q (q (w 0x1d3438e89030e4d 0x8b4117810302ce 0x4547cb824f03e6 0x35c17882eb0496) (w 0x401c08d425f8552 0xaa406b825f050b 0xdc60af89f084bf 0x20e2314c0a51149)) (q (w 0xa6c10089b9921e 0x80677c87170d32 0x1a7c0984a9d8c52 0x18a454e8fb90bde) (w 0x22cc59688388263 0x1c5c36888a9113e 0x4c631488990262 0x183418f85df19ed))))) (q (q (q (q (w 0x2a7625690768bdf 0x17bc10086d11da1 0x1c5c09884ad0856 0x4c623988990c52) (w 0xe52100c3c10f1d 0x1c822f7c39f00b2 0x6043368757045e 0x330a314c9670dc6)) (q (w 0x4282368c7170122 0x22543568cfb0d22 0x33c44ab46e390c6 0x1e3e0528699210a) (w 0x1b9c1a386651b39 0xb4c1678b49137e 0x11f44098da0957f 0x3c522cec59d0906))) (q (q (w 0xd1c3148e6b01b6 0x1b945a489bf200a 0x18a616982cf0ac6 0x2ad440980fd1cbd) (w 0x30fc30e8a190c4a 0x108c0094a198dda 0x110450c4cc38832 0x2e9c3c744418c3a)) (q (w 0x2cac796478f814a 0x56443188951433 0x219c7124b2b82b6 0x12b454e8d571c66) (w 0x24437186d1058e 0xb1e098878f0e2e 0x269421f8ab52001 0xf4461d46e388fe)))) (q (q (q (w 0x3dc40b0857d10ea 0x11e4394866d105a 0x168c1a386e301fa 0x30f455f86e10b3a) (w 0x11e616982cf0ac6 0x1b943148bd9123d 0x11e682184788b3b 0x426a2cec5630b3a)) (q (w 0xdfe1bf83a31b3e 0x426c23c459d8b3a 0x158c2ce8d5709fa 0x110661e844088f3) (w 0x91c33684770229 0x1b644fc869f0482 0xbac610829b053a 0x145c288856305de))) (q (q (w 0x1aec23c87170882 0x32aa1bfc71706fe 0x9bc41e444180e2 0x381c1bf883b08f3) (w 0x212c098878f058e 0x219a1bfc2c71c0e 0x381c7ec80910da2 0x12b46ab8e331096)) (q (w 0x16fc6798b310e2e 0x4c4052837f13d6 0x40c1a384828123 0x10fe21f8d7486ff) (w 0x167619e8cc11da9 0x712314c26f119d 0x6a47dc41c5828e 0x255a0d4c717201e)))))) (q (q (q (q (q (w 0x1b460528de5174e 0x1c417c86670b39 0x4047288dd700da 0x1c845eb8afa8dc3) (w 0x1b42371c7570eb6 0x24609880910352 0x2132368c29b121d 0xb1e04882c71c0e)) (q (w 0x253416381a90261 0xd82048c0a50122 0x2962d885b300ca 0x61c04841319c9e) (w 0xb1e10982108353 0x2264459870b1399 0x1e3c0d4809110b6 0x2f5c57d87288eb7))) (q (q (w 0x1d6e75f875a90cf 0x27360e381c3142d 0x23a4346870b1359 0x2c6c5958a4104de) (w 0x16b24d6c4730536 0x11e22d6c9ad13d2 0x1e3c04885ad1c0e 0x6b2048c75b0352)) (q (w 0x171443741a984b2 0x80c0d6447990fe 0x2040e58b5d1332 0x19d411b823505fa) (w 0x8de04888ae8103 0x16b610c87270ed5 0x17042a5840d19fd 0x229c44d8b211166)))) (q (q (q (w 0x3d3445284731152 0x1d6c0488ef68eb7 0x1704263475b913e 0x1c5c04888af114e) (w 0x131e44f88a90eb6 0x131e2638aa7046d 0x8dc2638aa7030d 0x14b42538494846f)) (q (w 0x1d6e14d8be4898f 0x22aa3c7c1470ab5 0x176c2db49ad84de 0x1be429e49f986aa) (w 0x9cc4554a9d99b6 0x2afe2548fc8956b 0x22ac57e828312e5 0x23844bb85f90be6))) (q (q (w 0x26b44634afb92ca 0x2bee4708afb1643 0x2cae2f985f915f9 0x23845908b5d92e6) (w 0x1c8421d845c9643 0x37c08d807106de 0x6043ab87ab09f2 0x6cc4d688c70552)) (q (w 0x238448183b1074e 0x2d644ad4ba78d76 0x15341b58709185e 0x168435685f3174e) (w 0x17d42e1859f0682 0x2c8414d896f0bee 0x2bec4708977156a 0x341c617895a974f))))) (q (q (q (q (w 0x304427e854b06d6 0x2e9c17582cb0e12 0x17d42f985c30b3e 0x25bc59086ad0bee) (w 0x23844a08977156a 0x24cc3cb436b95f6 0x167c2d080510692 0x17dc2fa81b3075a)) (q (w 0x256a1b5c36b15f6 0x2c841b585bf1bca 0x23844bb8ab512de 0x221c6fe436b95f6) (w 0xb7c2968bc90d5a 0xb7e296870b1792 0x26b4499cafd118d 0x17e42f982df12e6))) (q (q (w 0x125216fc8e1129e 0xb7a57dc4430942 0xb7e4bb894106d6 0x24c21b5c50f109d) (w 0x2c8606580df1a72 0x25ba5d3c0f9022d 0x18bc5be4ab5956a 0xb542fa89e496fb)) (q (w 0x213e16f8973109e 0x247c18680470e85 0x129c22f81150236 0x35c424c843b09ee) (w 0xe9c11586810cda 0x1eac35d89030bee 0x1ba475385210f76 0xeb41d885f50bf2)))) (q (q (q (w 0x2a8c4d38931152e 0x26b446386971642 0x250416f86df109e 0x244a1d3c54111c2) (w 0x169c48f8335094e 0x62c7cd89650b86 0xe9c13681a102fe 0x2a8c37482cb1156)) (q (w 0x17e44d688c71642 0xb7c34b85f70bea 0x238455a88e11282 0xeb616a8a7e874f) (w 0xb7c1d384fd1879 0x1b7c1b58a96874f 0xb7e1d3894f05be 0xdae2fb85f51bdd))) (q (q (w 0x2bf21d3ca2d08b5 0xf4430444f78c06 0x2b8c1f289d08b4f 0x1eee28488448f57) (w 0x4aa427c4371eed 0x240e062828b026a 0x10ac3fe49ad8db2 0xc2c2e08c2e93a3)) (q (w 0x2ad614d82f0945b 0x15520e3c1c70255 0x541b14b218856 0xa2c481812b092e) (w 0xaa45da412b8db2 0x37c08d40e181c2 0x245c45f890380e6 0x4d436c4bc99002))))))))) (q (q (q (q (q (q (q (q (w 0x4d635785591b7e 0x27ec09a81d91791 0x1abc59085590292 0x376a5e4c5550862) (w 0xefc0958693135a 0x4d46df85590d5e 0x24a47e189148257 0x4d64e888450ffe)) (q (w 0x22fc26982bb133d 0x1abc048844508d6 0xb2c52189fc8577 0x24a470382eb1272) (w 0x1b6414d82bb108a 0x2f2409585590d5e 0x24a47c988228577 0x35426947ff908a))) (q (q (w 0x1ffc222846b1a96 0x4d40a382bb047e 0x2f242ac85550d5e 0xa2c4cf40d58256) (w 0x1abc222846b09a6 0x1554326869c8257 0x1a2c46b41358daa 0x1b640958935026a)) (q (w 0x2f242ac86af01aa 0xe0a06ac5550856 0x3bd2095c11919b2 0x46c125804700e2) (w 0x5743414135822a 0x6c0e3428b82b6 0xaee032826c838f 0x193644f8ae50235)))) (q (q (q (w 0x1b5645e81d9117d 0x1f223ffc0911141 0x21dc4cfc09103b2 0x26b600d8011002e) (w 0x421a4e8c34f0929 0x27f622184a11c6e 0x30ba0f1c52b03c5 0x79c6db4a438616)) (q (w 0x7644514bc98b1e 0x14ac25389d097b3 0x39cc675830093a3 0x105c1a789d119ea) (w 0x30ee2958697094e 0x1b7422e860314a9 0x3c6a61eceb30536 0x4c7a882fd190a))) (q (q (w 0x32ae2538019003a 0x29725eccbd91141 0x31a2678cc9703b2 0x149c06a4c698d1e) (w 0x131e34784c699ef 0x33fe31c835b19f1 0x351e085810905f9 0x1c447948fc70e01)) (q (w 0x276c7ee847c9ae3 0x46401281149aeb 0xabc1508e4a9b3b 0x306460e87629b3f) (w 0x1a3c2968a629b43 0x46c0238c2494c7 0x16c26f7cc7d022a 0x380e34385670b96))))) (q (q (q (q (w 0x389679480651e71 0x2f52715cd5b08d1 0x2f5633786790d3e 0xeca717c5d51fa9) (w 0xa45d74e3589ae 0x46c22f845b008e 0x12c2d14e4b822a 0x3a8640981190092)) (q (w 0x3b0a753c215180d 0x34e276acacd183a 0x4240644ef581e2 0x125277bc44b0476) (w 0x197a77cc2ff0602 0x17546018f3b8e36 0x23640ec88d69807 0x3dde2e585909e9b))) (q (q (w 0x3dee155890f1089 0x2ef65978bbd0905 0x16527ccc0bd021d 0x92c0af866509ee) (w 0x24aa27bc2ab049e 0x16da7cdc1d90122 0xd547e3c15902ba 0x3d227e4c8770d26)) (q (w 0x1b527eac5330a62 0x363a36ac8bf0122 0x17746b94fdd8e32 0x40063068d209ae7) (w 0x386a145c4430515 0x386e0ae8159002e 0x401621e84c108f9 0x39e27cac3cf1f29)))) (q (q (q (w 0x1ab41454e7987a6 0x27164e28520a00f 0x2102634c52d18d1 0x1acc850500f85aa) (w 0x40b616a8836a027 0x163a826c5eb0f85 0x1b2a830c15d02ae 0x419e3a286cb95c6)) (q (w 0x21ba803c68f200d 0x55c2de85c31452 0x14cc1e2507182ba 0x1c245ac50778a62) (w 0x18342c94b598d5a 0x21ba83ec15d02ae 0x55c2e18b311f9e 0x34c4e9507f8b2e))) (q (q (w 0x274e21d845a81a7 0x41c62cb90711661 0x5740ab85df1451 0x42161b18afaa103) (w 0x1512843cacb08b5 0x337c12e509f8a1a 0x55c51150a190be 0x9cc3f34a2382ba)) (q (w 0x6c00b80112157 0x42ce086849ea15b 0x404e1df83b92025 0x217a85bc6970fcd) (w 0x32c06f88150ca6 0x167a329c15702b6 0x1f9a3b8c5a10ee2 0x1b04125481584de)))))) (q (q (q (q (q (w 0x14b44d346c18cca 0xaac15890a0a173 0x55c00b815b0536 0xefc2939084a143) (w 0x13bc5658b32a10b 0x42ee48788369667 0x27e285ec26f0f85 0x144483650bf8d26)) (q (w 0x33c2798729087a 0x1edc06d80df01ae 0x43067038836a0db 0x45a808d01106c1) (w 0x28242bc50c38092 0x1a242548494a18b 0x129455e87c8a18f 0x432e5788470a193))) (q (q (w 0x1a0a866c9850f91 0x3d6c3e1426184c2 0x34406e87289eb7 0x431e29690c6a19f) (w 0x11ba868cad70731 0x34f266fc4e919be 0x11dc2a54d3d8466 0x434e689884088ef)) (q (w 0x1f0a86ac4bb08d1 0x364240ac7ed102a 0x149c6c850d78a56 0x1ad40df8cf8a1b3) (w 0x18b42ea86770d66 0x12020dfc7111aca 0x316c08d4cf98cc6 0x1c2c06a4c5b8232)))) (q (q (q (w 0x159c7f285b6a1b7 0x33c39050dd8b92 0x158c4b38bf6a1bf 0x158c4b3808497ef) (w 0x175c1a88cec810b 0x259e4ba84588baf 0x16724bac0850e89 0x15322cec07100da)) (q (w 0x2df2870c40d09ca 0xfc83a4b7d86b6 0x438e307858ca0eb 0x23a2872c5050905) (w 0x22cc4be90e784e6 0x159c74188b2a1d3 0x1f52875c5bd08f6 0x43ae87588b302e6))) (q (q (w 0x62c0e582931bc5 0x42464a823b1646 0x5c445950ed8d26 0x43c63cf8938a1df) (w 0x32a2879c2ab119d 0x1c8c3b181ef0c1a 0x46c459807102da 0x1f5407a80431f2e)) (q (w 0x8bc4888977112a 0xec879897f045a 0x32c467824f049a 0xaa441950f382be) (w 0x233c12790f301d2 0x249c0af893921de 0x23a2877c0cb21e2 0x43d644a90f39a8e))))) (q (q (q (q (w 0x125a87bc2271165 0x27da87cc3fb07fe 0x23a287dc93921de 0x39c287ec49f0d2e) (w 0x101c20684bf0162 0x2f743ea806d00e2 0xd6c1af838106fa 0x25dc349849f066a)) (q (w 0x43fe01f83051222 0xc141c0833521f9 0x24e422190f1124e 0x60425f8ae8a1fb) (w 0x284c2d28bdd03de 0x89c32c862107f6 0xdf42028407081a 0x23a434b849f066a))) (q (q (w 0x25b4182891112ee 0x162c87e806d1166 0x43fc1828c65101e 0x43ec2508957064a) (w 0x24e422190f1124e 0x94c12488ce95d3 0x197c36786830456 0xbc42a58213080a)) (q (w 0x87a129c15f0536 0xffc1fb8659025a 0x1b6c35886af1ab6 0x255c221889504a6) (w 0x24e42c585850942 0x87e87d848909fa 0x43dc2a584051e75 0x1a6427e880f12ae)))) (q (q (q (w 0x255c1828c650b16 0x31944078ae9043e 0x255c87490f1124e 0x43ec49c83050942) (w 0x5b487688e8843f 0x87c23d90eb1166 0x43a487888950b0a 0x13408c421f9272)) (q (w 0x87c623425380da 0x311a10fc93921de 0x43bc49c821f0b12 0xfde0848bde843f) (w 0x87c459817311d2 0x12268108ce8843f 0x1616349835b1679 0xb8c474818b1bc5))) (q (q (w 0x1b3e7c3896c8b13 0x2ba64b68fd91f0d 0xed41dc853b0931 0x8ec1718de2967b) (w 0x6e40de835f0faa 0x9bc29d817d093e 0x23a434b86cf0316 0xcbc1da83b921ea)) (q (w 0x27dc25184a1171a 0xc144b1844302be 0x6f42c442e3807e 0x3384060817d0372) (w 0x1a4c24d835f0faa 0x119c01f8443112a 0x258c0af8ae905c6 0x43a410f88b3060a))))))) (q (q (q (q (q (q (w 0x225401f90f31272 0x27e405e8e4e85c7 0xcc02a819d0faa 0x1a4c63683550736) (w 0x16f45c68fd90946 0x24e417183f2833b 0x162658e824c87e7 0x1eca367cb1d0235)) (q (w 0x93c11782ab0e46 0x9bc46787830b12 0x57c22189110222 0x1304036830f0612) (w 0x249c1bb854b0a9a 0x22cc17189630946 0xfcc2508957043e 0x2c7408a43099272))) (q (q (w 0x110c17186cf0612 0x1624334857d1272 0x110c0af826f119e 0x22cc171819d12c6) (w 0x67649c90e9043e 0x87e0ee81d505e1 0x23d20cec19d11d1 0xad412742e38ace)) (q (w 0x111c677430981ae 0x40c7ba8218861f 0x1d9c3af87290eda 0xfce17882eb03e6) (w 0x8bc116824f01b6 0x25dc45986290556 0x2444bf815f1222 0x2444bf86071292)))) (q (q (q (w 0x43a40ce89491272 0x2e244d2458991d2 0x1ca43bf810305b6 0xbac0f987670ebe) (w 0x36c1e9821f05e2 0x8bc116824f0a26 0x22cc0b888cf0556 0x24444bb858912c6)) (q (w 0x24e4048897f02be 0xb6e874819d1292 0x233c2c4c26f1165 0x25fc33282db15fa) (w 0x6744a489390122 0x23a216dc8e921d2 0xb6c6c488cf0b12 0x2524048897f02be))) (q (q (w 0x67649c90e9033a 0x4e609c82c90279 0x3cda09ec3c90631 0x378414d8eb3060a) (w 0xb6e2938dda8593 0x93c27b857512c5 0x2c4f185bd060a 0x15d615580df12fa)) (q (w 0x3c6a2c4c5671eed 0x3ac23546cf86aa 0x19bc269477f888e 0x27dc16d8527017e) (w 0x179c4d840bf8886 0x30417f47838956 0x1c4461647b38076 0x82c05f80f493f3))))) (q (q (q (q (w 0x1124250846b1a96 0x13845b8854c817f 0x2e2630b8ff695d3 0x2f7e30785e10cbd) (w 0x4a616c50f1075 0x3d22642cc85069e 0x27220ec427083a 0x17b4755420f841e)) (q (w 0x33be38990a299d3 0x152a755c4292051 0x3407a4f1b985a 0x3dde105846a9e77) (w 0x3f6620d84251e91 0x19e46d985a9218d 0x36ce1a083808b53 0x21820f1c1e31e91))) (q (q (w 0x1384689486186be 0x1a145b0828ea043 0x31e063829496c3 0x4042814c4ab1b05) (w 0x159c70185b300ca 0x380e3438a8b0b96 0x2d5e4ed8b5708f9 0x322863c4231a19)) (q (w 0xc6c7a440c9847a 0x110c2c286cf1c82 0x8f43cf906a847b 0x2f4235423d8942) (w 0x387c3f68e2b05b6 0x159c2c288971d06 0x8f42cc8b9b0d26 0x8f62de84430942)))) (q (q (q (w 0x30424c84cd0d05 0x110c23580c1817a 0x2df22c2c5670d26 0x183c7a24b7d8d26) (w 0x3d24875cd5b21d3 0x387c3f6858516fa 0x16642b388971d06 0x4622c2c79f0b7a)) (q (w 0x276407c8cb700d2 0x302427e8e390886 0x16162c28b9b20d6 0x9b24ecc1091169) (w 0x325411d90ed166a 0x1a4c42f88b50316 0x3a0c70f87ed0dbe 0x387c3f689d90ace))) (q (q (w 0x159c44b85bd1d06 0x16142518b9b0b32 0x2aee55d902293b3 0x3d7c55d89d9119d) (w 0x225c7418e1f0fda 0x16645cd86930ace 0x110c42f85850946 0x8f446045858b7a)) (q (w 0x2fe43a2423d8b0a 0x30a46e483628b0b 0x2aee16a898693b3 0x83a59ac4fd1076) (w 0x1b4391420f8802 0x5cc1444dc980e2 0x3ca471283608513 0x38e661685449c3f)))))) (q (q (q (q (q (w 0x22d22a4c50f0a91 0x110c24a4f5f8d2e 0x225a876c689094a 0x3c6c46750ef8bd6) (w 0x3f546b250f18e12 0x43d62858deea1e7 0x27fc46084e3155a 0x16f446382f10426)) (q (w 0x22f4548829b1186 0x21c45298819047a 0x41ac1aa88970d26 0x217c1fa88cb0daa) (w 0x18b473790f290e3 0x1b542de86ad0e12 0x233a87bc3f51196 0x232c83590f710e2))) (q (q (w 0x190c36c487187ea 0x35a433c90f78db6 0x23e445a4d698cfa 0x43f60c588b4a1f7) (w 0x43f433b90f70a79 0xd5444b85bd21f6 0x232c83586d510e2 0x429c7a4487187ea)) (q (w 0x16f4863865f0832 0x43c2853c8710c1a 0x21c478e88c1080a 0x33f441d50f1a14e) (w 0x233c78e88c121f7 0x196431090a70e12 0x16f4438860d21e2 0x3cf42538cf6a14f)))) (q (q (q (w 0xfd446586d51182 0x28e46f288cea1e3 0x43fe10990fd9076 0x1b52438c871214e) (w 0x429e1fa88cb0f3e 0x85c87dc3e721f5 0x30fc729854b17f2 0x43f41b488c7116e)) (q (w 0x23046f288cf178e 0x429c45e90ff1e3a 0x43f60168a44a14f 0x37944678c2d214d) (w 0x429e87f8f1d1182 0x167a87fc0691509 0x10d43338495066a 0x1460288e6aa203))) (q (q (w 0x303a6f5c3b51bd5 0x3cf46a94c0f8d1e 0xfd446586d51182 0x2ab484488bca207) (w 0x50a844c5691032 0x14049c0930242 0x4bc2d181811ede 0x1e743a487592112)) (q (w 0x394c31288b50ef6 0x12fc4df873905ae 0x231c45b85410a76 0x158c1a7833510e2) (w 0x429c4618355118a 0x123c27e883b0fee 0xfd446586d5090e 0x1b4436e41218dbe))))) (q (q (q (q (w 0x43c4642834f8c26 0x20ec42f81211e7a 0x4861fa88cb0daa 0x17ac7378621137d) (w 0xcd485388c310e2 0x232c36a8355118a 0x233c384889707ea 0x1b5409088cf1faa)) (q (w 0xbb2090c3f51196 0x152c5058a75042e 0x143c16a82d71ca6 0x18840fd8c0f119e) (w 0x22dc4df87390b46 0xcd44388369118e 0x230c1aa88c50ac6 0x1b540909103214e))) (q (q (w 0x48641d83f51196 0x1fc32c8f4b0359 0x5fc44b85eb044e 0x21c44df85a30c42) (w 0xd544628563066a 0x230c1fa88cb0daa 0x486090842f214e 0xbb614d890f1075)) (q (w 0x78c79e86130dba 0x23042538f3d21e2 0x78e1fa88cb0daa 0x78c467852d2205) (w 0xfd446586d51182 0x83442f8dfc83c7 0x1ab436a8c0f1822 0xfd446588cf0e12)))) (q (q (q (w 0x2ab47c68818891f 0x217c32f8e6f0406 0x22f430984230e12 0x232c0f186d51b56) (w 0x13f47ea90ef07ea 0x232c36a88cf091e 0x30b4556448f87ea 0x78c36a8dab117a)) (q (w 0x1172368c3f51196 0xe6418287498de6 0x3046021807b1ee6 0x3af27a5cc2d03c5) (w 0xade15b81af1802 0xadc1788215042d 0x1de4603877d0fba 0x43ec2a58c3f0eee))) (q (q (w 0x22dc5e3854b056f 0x3d2c1e38369118e 0x1b546d588bd0da2 0x232c85388c310e2) (w 0x123c0f186bb07ea 0x1abc17686da8da3 0x137c2dc8e3885db 0x429c43881e31186)) (q (w 0x3d2c55682b68efb 0xda446388b71e36 0x21c40f184bf1186 0xade3be86bb214e) (w 0xb543becac70dd5 0x11a41828c2d1076 0x180c15b88bd0946 0x1b447a4844905da)))))))) (q (q (q (q (q (q (q (w 0x429c46188710daa 0x78c1fa88cb091e 0xbb68778cea856f 0x233a247c633181d) (w 0x1b5415b848f1e96 0x3dca368c3f51196 0x1bcc22e80d10126 0x17ac03e8399060a)) (q (w 0x1ddc3a587d3112e 0x2ab45e38ba3180e 0xb5c2a3854b1ca6 0x42408588bd0fda) (w 0x125424f84a301f2 0x1b4441d88b50d2e 0x231c45b848f119e 0x230c43883690daa))) (q (q (w 0x1aec1fa88cb214e 0x10641f081e30242 0x26841cc4093856e 0x2322368c7ed00fa) (w 0x196432e86150da6 0x3c77b81251efa 0xccc1cc806917f6 0x30440a586d1001e)) (q (w 0x27c3e988970bd6 0x2e8c40c8c070eee 0x128c45e8aad178e 0xda442f88c7116e) (w 0xed42a081211186 0xffc20c83e1077e 0x21c42a38e530a96 0x1b5429988cf214e)))) (q (q (q (w 0xfd446584fd056e 0x1fb21ffc1e30d76 0xffc5a08c9f05da 0x1b5404984190242) (w 0x22d41fa88cb056e 0xc146978c2e8127 0x30443f6807d0732 0x22dc3bb83b30fa6)) (q (w 0x2f1c44b8563118e 0xffc24788cf03ea 0xed4090887119da 0x112c21a841907c2) (w 0x78c36a8443117a 0x231435d83f51196 0x19cc15b867d1ac2 0x22d485388c30126))) (q (q (w 0x14cc6074093a1de 0x17245be41218c66 0x7d65f486ea83c7 0x101c37383eb06f9) (w 0x3f642aa42b78a16 0xfae203854485db 0x173c74143ff8a16 0x316c632448f8ace)) (q (w 0x1b460398043116e 0x1612369c7231861 0xbac0e882d71416 0x101c28782d505de) (w 0x143c72988b7118e 0xd4c6e745859436 0x327c45a46f380f6 0x21c622188bb0946))))) (q (q (q (q (w 0x3412464c5030e89 0x3bc84649a18ca2 0x159405e82fe958f 0x16022b2d0ed1b26) (w 0x89c44b4b7d83ae 0x30067af89a697d3 0xc8426980c50785 0x2cf2608c443190a)) (q (w 0x1b7c22188b50d2e 0x16162c2883a967b 0xb544c38c0b0ef9 0x1ca43ec88c31472) (w 0x13f408d806d00e2 0x540588b691076 0x22dc182803d01ea 0xf1c1da80cb10be))) (q (q (w 0x8f42348369025e 0x38ac4fb83f51196 0x1df61dc8443076a 0x22ea5b4c44313c1) (w 0x1b6a3becb690efa 0xb54487829b17aa 0x2cf45d083db1076 0x51c59a855696d3)) (q (w 0x32c82987f7083a 0xee459e8b69119a 0x1df440c8ac710e2 0x3e4578441d93ee) (w 0x21c220ec9f7083a 0x1df64fb8ac70b0a 0x1262578c0151e75 0x45407c84431ebe)))) (q (q (q (w 0x134a59ac9f70196 0x1b4a59ec4691d5e 0x3ec04988bb00e2 0x13f4669883b119a) (w 0x45408d8047166a 0x231c45b877d1032 0x3d22369c9f70196 0x30023bec5270a56)) (q (w 0x27dc065811501f2 0x107436988c10efa 0x17540c581ac883b 0x2cd60e882ee8da7) (w 0x230425185851175 0x225a20ec41d0942 0x2b1c235421b8436 0x110c1b484a310e2))) (q (q (w 0x17ee2fd81188b0b 0x4625b4c32b188d 0x1acc0934bd59b92 0xc6c56384709803) (w 0x21c645d88710946 0x24c40c84e91199 0x23047ea88bb10e2 0x302e20e88cf0a5a)) (q (w 0x30bc042821f0e89 0x84c6018896985b 0xbc41688ec29807 0x11a262dcc6305de) (w 0x17541ed8d6f090e 0x1aec45a8c030316 0x101c62d8897080a 0xf1c60584fd0a96)))))) (q (q (q (q (q (w 0x3f5446384d7116e 0x14b4460883b0886 0x300e1fa841d119e 0xf7a4bac88112e9) (w 0x25d44618d5b0c1e 0x22c62d8c03118a 0x338c20284070fee 0x232c11e8c630a96)) (q (w 0x13a426b881907ea 0x14cc27e88c7116e 0x23041e3883b0a62 0x10744678fd50a5a) (w 0x1c2467d43df9816 0x3f541ef88cd1807 0x28ea1efc41d119e 0x1ab437f8dfd041a))) (q (q (w 0x107460188ce9817 0x15945694ceb919a 0x159622184a51a96 0x233c250871105d9) (w 0x2b2176c3df083a 0x127c214808b00be 0x3e403487f7044e 0x45408d9053112e)) (q (w 0x233c34780cb158e 0x13a440c8871083a 0x110c1dc82ed1182 0x2b2045c3df19d6) (w 0x10a602c805f17d2 0x127c5f4c10b1169 0x1a3c22184291a5f 0x31943fb841d119e)))) (q (q (q (w 0xf7c2b288cb047a 0x33641c0442990be 0x2c466ccdc90232 0x2f443ce84290fda) (w 0xc1419383dd07ae 0x2064438808b188e 0xbb446084e909ae 0x1a3c22188c7116e)) (q (w 0xf1c11e841d119e 0xf7c2b288cb0772 0x155a045cceb10be 0x25d462d4429828e) (w 0x158c41d873918c6 0x231c45b835f118a 0xf7c2b288cb047a 0x34bc26b84e510be))) (q (q (w 0x1074467868f0886 0x101c613455787be 0x25d6391879d10e3 0xff404e820f1e45) (w 0x225c2028227015a 0x2312107c33506fa 0x43463186d3185a 0x89c46388b71076)) (q (w 0x83c24f86d3912e 0x2f4400780350fee 0xcbc01f803918ca 0x1a3c2218c47060a) (w 0x22ec045841d119e 0x1594465823d0b0a 0x13942b5885f07be 0x23042ab8ac709ae))))) (q (q (q (q (w 0x1fdc1f086d2841f 0x86c05646d398ca 0x107c369849f07fa 0x319400780350fee) (w 0xc14197803f0072 0x1acc35a8c471e92 0x233c3478443041e 0x161445d808b083a)) (q (w 0xf7c2b288cb047a 0x135c272856b10be 0x83e4608557158e 0x1e7210dc7091815) (w 0xc140588bd119b2 0x2b1c5b48c470fda 0x1a3c22188c7116e 0x161445d841d119e))) (q (q (w 0xf7c2b288cb047a 0x31ac1be455790be 0x2b405584050266 0x4ce4fa8e888157) (w 0x22604482250155 0x4a404481331169 0x17c7a486b309a6 0x127c19a835d00b2)) (q (w 0x155c36887f717d2 0x139426b820f1186 0x8f422184511182 0x161445d812f0116) (w 0x86c46685651196 0x1074467868f07be 0x43cc842408990be 0xbb43888d910d66)))) (q (q (q (w 0x1a3c22180890942 0x1614045841d119e 0x86c466408987be 0x1a3c46084e90157) (w 0x217c1ef841d119e 0x2fa107c0891032 0x1e7205fc20f0112 0x13c426e80cd1b92)) (q (w 0x31a446681150232 0x2fc7a483e107f6 0x206404588c7116e 0x1a3c1ef8afb0112) (w 0x10744678b6b01f2 0x22610784a10886 0x32143598c112195 0x22c42f80891176))) (q (q (w 0xf7c3478d9115f6 0x10744678b6b01f2 0x22610784a10886 0x1b2417586211581) (w 0x16144618b95137e 0x1074467868f0f3e 0x231404988cd0112 0x31b2045c23d1812)) (q (w 0x397a05fc3211a8e 0x3362b18c211d42 0x83e2b385cf15cd 0xe601c83dd0659) (w 0x3df2112c0db21bd 0xbb632e86fb0d6a 0x9b21aec3e30f55 0x62c4cc853d1922))))))) (q (q (q (w 0x2dca1efc6950baa 0x7f476544dd8b2e 0x390c4c381f504fe 0x3fca13fc6a10a22) (w 0x1c8a2abc0fb01fe 0x1c9a2c2c0fb01fe 0x13d2368c2d1059a 0x23ba27ac4fb074a)) (q (w 0x3c8227dc90d0122 0x28aa369c69506b2 0x99c39747ab889a 0x2d3c106826c8e5f) (w 0xd82106c695031e 0xfec40cc01d16f2 0x112c00a856711ea 0x358400e49f5889a))) (w 0x163c1ed832d1457 0x1a5426782550b22 0x111c33c800f0ace 0x12ac44d0896)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,32987295203333),(27,8043627195132965789829),(28,116561655931021),(32,59243416400319521383055493),(40,3911029531088892821543),(60,8560262138234951311495),(64,315820422545321557051095735418349363150980),(65,92367500337239),(66,57181517684783),(67,68726725247029),(68,968391029953372212),(69,549710365064731426262889316404),(72,139102516093015),(73,139101711269940),(74,3837386691975651647561),(76,8412688192243150454984),(81,980486293956976729561779175490),(82,609138438975003871660595593416),(83,68725181661213),(85,77078097798414959182315572),(87,7563957791726800871560),(89,8523726907),(95,69823399142073764716929186),(96,609134811717862121814629720211),(99,9076816015442857910427),(100,7748474768760792842387),(102,164714279970304011407267974590503579697156),(105,14647097636781151133702),(106,9445872500154973249752),(112,46733808017437),(114,207993875794555023565875363844),(115,6715430076285440786460),(130,391858252457172999),(144,140204712845519),(147,1126021967331434643),(149,609133602644441471966394261512),(150,1071984268623061157),(152,40878588658345833780018002468898635924),(153,77078245372370848803291298),(154,25994598643619853163020308),(156,76168968238295280820322444),(158,11953940565911451246596),(162,423365306162077718),(166,32040223829836485148057604),(167,222108194734179),(168,218259904036963),(169,224307217989731),(170,216060880781411),(178,1315079681447600132),(179,1315106069726666756),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(192,161631296610310),(195,139103724535895),(200,1139537711398051893),(202,819750800968704134),(203,1035927981531652230),(206,139649050722388),(212,70124376051729629281689736),(213,626465972489218372897861058729),(219,38085074311363110877102110),(223,9408879932815751585954),(226,8302034751047320445073),(227,10940022939),(228,68726725271643),(229,102266259734690),(236,16979255381),(240,9408979015856448528546),(241,127008962699471),(250,13503588686185123004494),(256,1463717712080592900),(258,1148544913941979311),(261,810733704968315012),(262,70126220964835477874401430),(263,1139537714687090857),(267,17614096561584327188257083268694155310),(269,1148557009710989474),(271,892973),(274,1769950940997263366),(280,1842004136921817106),(283,9335079439123485098071),(286,7933059317379904643124),(296,92365487071323),(297,4899266567),(298,4706091025564125938766137196454035),(303,54981420294173),(304,9224480046622017249431),(309,105014636109975),(319,2576175536713881254364135654137900),(321,1148557008704037033),(322,32988905766917),(323,860291444757594268),(324,8449626716386238996613),(325,1126035161202991267),(327,9187550532977523703905),(330,1108009767241474203),(331,9445881518899099820187),(335,1819512527667970077),(342,1026887242541228062),(347,38387896246746154290192452),(349,74356280566225577106915463),(352,140754468380845),(355,8781505959233355628593),(356,9335083949312463773716),(363,69825297080351),(365,9076811514592278274198),(367,876630),(369,8560329707622524969126),(371,14462715784781162397702),(374,5192928282312582773906648174239906),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(388,68723033800733),(391,972894630655205523),(392,4624916812542544200404156116344980),(394,11953981098307493601284),(395,11953940561512800755716),(396,11953940565911115702276),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(420,12027664488512367419398),(421,12027736546106405347334),(422,12027736550504854511622),(423,1153060606586118175),(430,468430991934496847),(432,963883583378350214),(433,1035941177416278150),(434,1153060609539743912),(435,1035945575865442438),(437,544994385696727110),(440,76473265976262312764678197),(447,56631157776391),(452,7859258841836291661972),(457,5192913424009464731889102663090344),(459,9261292464478787043528),(465,14563614787),(467,414377898989232148),(470,69827377405983),(473,15053020595190753755202),(475,923326993851793540),(477,468427692728459272),(478,932334193106534532),(480,1842020080779714564),(481,986377388634980484),(482,119860593524899),(492,1044961022799651021),(495,71939609667245170526445737),(501,436900847076106313),(502,38387453479846891496267846),(504,7933005284632488460420),(505,262469584900317702059257380868),(506,16711581748),(507,9371914363979785339006),(511,572010485164662857),(519,4685945929314257821783),(521,4612154448320548937801),(526,968391029953650740),(532,8302034751047790207121),(534,68726724976693),(537,222855202075917003446466691076),(543,6308945939),(544,468429891483254789),(551,981902380739747986),(553,4501446957881608413234),(571,436896998181437463),(572,1026930677142986857),(573,9371981927318366920809),(578,65894242622850079749456006),(580,609136625549358428175966994583),(583,1040457422433755271),(587,999917878962077846),(590,1013428127551529110),(611,9408852905719624179910),(616,75868175800576053846638739),(622,2555838656236901012812690897838146),(627,1107986124787589149),(630,140754468757692),(634,12839492374438441811996),(635,8560320682276428357652),(637,558512880086581315),(649,563000534983155748),(657,12913288357932668919838),(658,2555846082063747991168796903096350),(667,17114833069),(668,139653010940118),(670,1071984270166769830),(676,572010485164671007),(683,32038969473756370651242500),(686,9445746394417134690464),(690,1121518367436087458),(692,15436906723),(696,3726688205987186515988),(698,76775939698111790896029749),(703,140754468438189),(706,1787965338030366724),(707,77380587629359780612186300),(708,1121523316177797284),(716,8486403092796035375156),(717,139650057035828),(718,31435871780660139847598089),(723,1639370194458026028),(724,42374233867021091497122782124558704840),(725,140204444541154),(726,3910970979345934680080),(730,563007134804648013),(732,468429892288651341),(747,5050891988524157447601058555199689),(748,77380661434337277001351325),(759,8560262142083443753095),(760,140754468831293),(765,207993875794555024115832602630),(766,14647012043646870560774),(767,108307734503444),(768,53332018856013),(772,1639370194458083372),(773,1639378441399271468),(780,1153060609606852813),(782,69825297104947),(783,1135037413527748780),(788,1144014922008477748),(789,1648386740299874350),(797,9408884439714383716527),(800,1144045712428351662),(804,3154370577),(806,109962438246420),(808,1067478469435760772),(809,139099160354837),(852,572010484829167636),(853,631419546256301607894142754978),(860,1144052860663316666),(863,807168341448901064183173947460),(864,563017579627978772),(869,3837386691974577856580),(871,8523409190731657060548),(872,1751958533391613983),(873,8560329705973458854023),(874,1139528365549494324),(875,9224371949235441213587),(880,468430991934431263),(881,10883907802547263520774),(887,9482775003198496850098),(889,69218862422775455957721223),(896,1153061708313116862),(897,125355601207437),(910,1751936540138848260),(911,47834460635158),(912,1769950938648330244),(913,1787965337157812228),(914,9076816018191838306482),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,63475357853342361478922387),(920,37782953708079374922121269),(921,44534247596041),(922,3252489),(923,3318025),(924,468430992672825423),(925,2069045966237253913933491984211972),(926,3318031),(927,3350799),(928,468430992672219143),(929,25994340227052891329839108),(930,262470492037476332793191841836),(932,901257829137542571259274493972),(933,3350811),(935,3219749),(936,3252517),(938,3350821),(940,3252519),(941,16912982123),(942,3350823),(943,1769972931565568044),(944,1787960941393371154),(945,1783483730447679532),(946,1801471740275482642),(947,1819512527466643500),(948,1842030525603495980),(951,143615855595693014157250052100),(952,807170154911494033511581073480),(953,32946918275626545650696196),(954,1819486138784964626),(955,14352044320389790793794),(956,14499618272979467206722),(957,14794766178158820032578),(958,8302039254097393516596),(959,118761551470739),(960,574474002033391393988452622470),(961,139104932782281),(962,140204712976574),(964,3219781),(965,3252549),(966,3318085),(967,9445746397715199402129),(969,3252551),(970,3318087),(972,14942340130748496445506),(973,2150158273189152981948456065581074),(974,14610298737421724516418),(975,125908511531209),(976,140202833805519),(977,544992186539229222),(978,2211030262614319319231187575676989),(980,2515281262251981731506388558430236),(981,9076816018189959184531),(982,9408974512256620175567),(983,123156644495412),(984,3252585),(985,7342610376390283010182),(986,20605184107795874617124120365495451668),(987,3318109),(989,954816453692547156),(991,80273342496875),(993,92368775725188),(994,1026900988382969956),(995,900800198816596040),(996,954843394345042004),(999,1134987379439861884),(1002,1143994578694602878),(1008,963850593599782998),(1011,100065357119620),(1012,1035908187637710950),(1013,1008886589873487968),(1014,810728206269186100),(1016,544996034964398118),(1017,657604719426961424),(1022,9445872496856035664072),(1023,1139503072822354004),(1028,468426593351049284),(1033,544992186538844167),(1034,80273342496820),(1036,4706086072897532795047935143469190),(1039,54429382639636),(1046,1819524075560099884),(1050,1148554809681100897),(1056,80273342496798),(1063,32039744336102603521966100),(1064,12818817077),(1068,1148544913740587177),(1070,9224493560170953719986),(1072,8523368657785120546951),(1074,2472124941596589654032),(1075,14942191498763364876294),(1077,139654688333950),(1078,15053034108739421585474),(1080,53331616145439),(1082,544994935452770340),(1084,68726255427661),(1086,77078171553884201188122744),(1088,563007134804353069),(1090,1139538264174731440),(1092,1031448572636463213),(1093,5172633490890096238072543470485671),(1095,1148555359436914878),(1097,8375677594009993519254),(1102,69219341984068278789578844),(1110,563017029469773901),(1116,3837377668281373466660),(1124,17614238573113873849913672600012554271),(1129,2150098844208105591415719610859524),(1137,180759194819677270513513791497),(1142,1117012568181407864),(1144,3557163037),(1146,8560329705973257527462),(1148,8560329705973257527465),(1150,1139534415682314385),(1152,9445804950009323200717),(1153,46734143561745),(1154,2576121063724932449364843182899244),(1155,1148541615004549255),(1157,1116972980930379896),(1159,8523317279),(1161,8302007721203017785480),(1168,1031443076219117701),(1177,810716660591591531),(1185,554003234286264358),(1192,2251609936497483573855380341899308),(1198,68725986926609),(1203,31435797966661147733557284),(1208,17614238560735380151424580822768017425),(1210,17614238560733868883469583248890314756),(1212,53332018634781),(1216,463922444504809545),(1217,463924093772251215),(1218,5704687638),(1219,69827377741886),(1220,51682885672982),(1221,563009333223923780),(1222,69825297276990),(1223,69823140833611887920095368),(1224,53332152991775),(1225,46733271195701),(1226,9408812373322977894601),(1227,68725987065933),(1228,1071984270166614182),(1229,1153061708313116883),(1230,69822545387549),(1231,9334710100518767632471),(1232,76473782489606573597958276),(1233,4899127313),(1234,51682885394454),(1235,9076811516241478590614),(1236,11275509847),(1237,1031441426750709781),(1238,139102583545977),(1239,9408839395470833500310),(1240,1139547610493419735),(1241,69827377725500),(1242,7969952822025367224453),(1243,7969952822025367494789),(1244,11275329596),(1245,126456656355462),(1246,140204713124076),(1247,495453140528439366),(1248,8006697641899207491636),(1249,9445872495206566756540),(1250,2150173131189928875084353894891550),(1251,10847153946334090280966),(1252,8412417925680926089244),(1253,468430992874152015),(1254,140754468430005),(1255,64987179143083960426365063),(1256,9076811512392852299977),(1257,50583239294995),(1258,1139538264443338948),(1259,74357498236005668642955430),(1260,5172623584951930333818784113606856),(1261,69827377872990),(1262,314467601055266502029913276420),(1263,140754468945981),(1264,972894631594926281),(1265,47834460618772),(1266,69827377872958),(1267,9187491977934352736390),(1268,140204712927420),(1269,8486529217774857560160),(1270,972894631259349140),(1271,1564720),(1272,76473265976262312763760676),(1273,140754468774076),(1274,591805464999376622273154039955),(1275,118761685950612),(1276,9408884439714115485872),(1277,1153060609606459549),(1278,8302003224199252115602),(1279,626467785877943291241995747504),(1280,140754468577468),(1281,7969952819276588228755),(1282,8781695141206178586793),(1283,1148522920622260386),(1284,140754468438125),(1285,69825498669118),(1286,9445872507302470000848),(1287,1139532766213980314),(1288,46733808001044),(1289,1144045712428294318),(1290,9445804950007913750725),(1291,1153060604975890594),(1292,77076917062680704036683939),(1293,69825498578975),(1294,74357498235995219993215048),(1295,29140413816852),(1296,819740900598718549),(1297,127558718431395),(1298,69827377725493),(1299,12214853695),(1300,8560320698775009566884),(1301,74357461319995124302291091),(1302,486445391383535689),(1303,68725651447861),(1304,13540387581146570522690),(1305,274854729019115366590001463342),(1306,136903426236500),(1307,100061867073621),(1308,8523218975),(1309,9445881522749001547998),(1310,68725584339004),(1311,8486403092793753395252),(1312,1139514621721690274),(1313,3984965150914137202761),(1314,262473514794756239832910438404),(1315,17114833127),(1316,103912238432364),(1317,572010484829143110),(1318,454914145604223049),(1319,572010484829167686),(1320,9335097462319832735945),(1321,1139514621251829917),(1322,486445941139333188),(1323,3984965149814021595204),(1324,130300517498972),(1325,9224412492627606724791),(1326,981901280825409620),(1327,69827377856604),(1328,9335160511064878760114),(1329,1148557008301646014),(1330,12214525975),(1331,90713266470932),(1332,68725987065941),(1333,1148555905367113890),(1334,454914145604149268),(1335,1134975282328625239),(1336,68725986730013),(1337,6510313551),(1338,314470321470415540720478142508),(1339,77380550686333686760734924),(1340,1153052362061512877),(1341,1153058409375523029),(1342,118761551200325),(1343,8389115957),(1344,972895731307806868),(1345,8412616116498780954676),(1346,1237000),(1347,100067437764742),(1348,8389042224),(1349,9445854497301805670601),(1350,9445804950007913095221),(1351,8389001245),(1352,98966516178965),(1353,1062977070777794597),(1354,414377898519330836),(1355,17046528094),(1356,1071984268623085677),(1357,1071984266475053137),(1358,631419546256445733528854118550),(1359,70126147164337935236169813),(1360,810701265079681076),(1361,1237012),(1362,1026930678417760325),(1363,16711590056),(1364,563017029805252677),(1365,1062977067220328529),(1366,53332622876701),(1367,81919790981188),(1368,89618654216292),(1369,105011884277870),(1370,1548336),(1371,68726724927508),(1372,810740300292784213),(1373,69827377741855),(1374,68725986992181),(1375,1148554809748234455),(1377,563009333223923732),(1378,572025877857533981),(1379,7859123709654858776628),(1380,851279847053607069),(1381,68725651431484),(1382,563000536661000252),(1383,50583239688245),(1384,454914145604149301),(1385,136903627808916),(1386,12819284141),(1387,1122324),(1388,382843355278901268),(1389,92367500353631),(1390,900812295524917382),(1391,46732801359908),(1392,1842000837849948164),(1393,468430992672694351),(1394,92368641007625),(1396,68725986992205),(1397,563003285574426677),(1398,70126220757660545743331415),(1399,77380587629359780612186260),(1400,98966516703367),(1401,572010484829044787),(1402,1130534363857469609),(1403,15503581351),(1404,5192923330550654524254998156771478),(1405,9076811516241478590662),(1406,68727664902197),(1407,8560320698775009263749),(1408,3556835333),(1409,14966071376),(1410,100062068465751),(1411,3556950035),(1412,563000534983155732),(1413,98410317651988),(1414,68725315903517),(1415,11275001879),(1416,16711483444),(1417,123616465476733269268643844),(1418,1153052362061488304),(1419,6936669407430662406172),(1420,117659019255878),(1421,1564732),(1422,117112082825237),(1423,7859258839078183280690),(1424,1153045214564909257),(1425,9224480046622218576019),(1426,138555176706172),(1427,16913473660),(1428,16711606324),(1429,8389484597),(1430,572013783363952671),(1431,4058752127208035762198),(1432,1035953269560516713),(1433,562996686692261908),(1434,4161249325),(1435,17047216301),(1436,1121523316177813670),(1437,14362534021),(1438,41542878105493658759592678039093420166),(1439,9076811514592278274246),(1440,972895730301067411),(1441,9150553435095270719608),(1442,138546787311639),(1443,116554071703575),(1444,495453140528439334),(1445,4095650118955552137298),(1446,3837386689776091471910),(1447,8781695141208258961583),(1448,9445746394416463552672),(1449,9445746396066469306528),(1450,463922444504735766),(1451,4990047236500343923830607028346962),(1452,140204712960188),(1453,572025877991768095),(1454,16912310325),(1455,69824827531295),(1456,633902378322665666335762530401),(1457,9408870925615087607977),(1458,127558852305022),(1459,8302021240249378193558),(1460,1031442526463230085),(1462,9076816013242291151026),(1463,1144006672718143517),(1464,68725181653069),(1466,69827377684511),(1467,8523409190730717003911),(1469,810717758291107892),(1470,3984965149812410785837),(1471,138550680191037),(1472,77380661402821425928437922),(1473,69825498636367),(1474,77380661434359819607163062),(1475,119989355976491107170304004),(1476,9445777913566272553133),(1477,17047142463),(1478,9371972920119112179817),(1479,1026930674324283422),(1480,1026930678418055273),(1481,8412670170691841892436),(1482,98966516506685),(1483,1153045214564909263),(1484,9150490364358582894712),(1485,8412616116501197168692),(1486,9298185943824139755625),(1487,65894242622850078675615876),(1488,123709488275652),(1489,123314344747336099095494722),(1490,1148544913941913769),(1491,10133602312),(1492,131400163344446),(1493,968391031363502228),(1494,802216581217963559589350285382),(1495,32039670540121858879045636),(1496,454914145604149277),(1497,53332018757661),(1498,382843355748802580),(1499,4685972948162437439538),(1500,1062977069368344687),(1501,53332488708127),(1502,5192928283521803164900275335512086),(1503,572018182081609791),(1504,108311895253074),(1505,53332421550148),(1506,69825498669085),(1507,69825498669141),(1508,71335183677961894102368397),(1509,53332421550111),(1510,5704507411),(1511,77078171589914098054824056),(1512,468427692862677060),(1513,1035937873579024485),(1514,1787969188669866002),(1515,1823994134915096582),(1516,139102583947432),(1517,1144034165945630846),(1518,981897982156251301),(1519,9445764404416926318761),(1520,1116962534630105183),(1521,68725986992208),(1522,16912310332),(1523,118761551708181),(1525,8389484636),(1526,118211795820692),(1527,968391031363379357),(1528,9408902454662783434928),(1529,68725651243067),(1530,69827176046639),(1531,468430992873848879),(1532,69825296998447),(1533,1220616),(1534,9150431836806961201300),(1535,37480722203628425615786028),(1536,1148539965468287123),(1537,17114833101),(1538,262472305868950137102397882384),(1539,262470492148165809933201719312),(1540,1040453574143418569),(1541,9445881522749001416866),(1542,9076798001594171465878),(1543,1148557009174118615),(1545,468430990793400358),(1546,9298127387684947132540),(1547,2150158270771006118236879765995536),(1548,8389361709),(1549,454892702778163205),(1550,8389361723),(1551,4026900497),(1553,30225949719762040749342724),(1554,262473817100029646078455365636),(1556,1148538315999994054),(1557,1639378441399312433),(1559,486445941273698372),(1560,980486898419940586668629180445),(1561,2150187986168168849249794175631432),(1562,468429892825489444),(1563,20605184100368234123130393486312914948),(1564,9445872479811256221844),(1565,70125999540869394259697826),(1566,633901768509583003671410941972),(1567,8523595835),(1568,1071983720276877513),(1569,1148544913740849353),(1570,468430992873545735),(1571,118211795779732),(1572,8560194582591139094664),(1573,1548350),(1574,51683154124822),(1575,69827176439887),(1576,1026940575633997924),(1577,8523849787),(1578,32947065962173524326260744),(1579,37782953708079925550268453),(1580,4612172464368527114300),(1581,309517049676330112222436392991),(1582,108312969494662),(1583,37782769240639187515318308),(1584,7932919706338728673308),(1585,8389091359),(1586,468427692459982865),(1587,1010191112170163812991679184962),(1588,1148557009174143191),(1590,1040449725718405270),(1591,572025878662856735),(1592,76170185763930494244798588),(1593,3837377684776531107913),(1594,968391031027835037),(1595,1148541614937079953),(1596,9408947493956987895931),(1597,69825095983126),(1598,55531511914501),(1599,1819482840182947858),(1600,1148557009711014095),(1601,17114833084),(1602,8043748802220925706402),(1603,76472970819332340091953300),(1604,269902968788186869195566759980),(1605,33551602663459632861003820),(1606,76471494859125663271723153),(1607,1153060607526084765),(1608,122608969900183),(1609,8523218991),(1610,1044962122311065775),(1611,981902380337037398),(1612,9408879931166014644392),(1613,9408947493957323702462),(1614,614085362838499057492575682680),(1615,7969961829224622252167),(1616,1153060606586691772),(1617,9076798001594171441302),(1618,2576128491365168170659189658861612),(1619,50583642480708),(1620,9335115446478148223133),(1621,557138912068617926376649146470),(1622,110621398427152135985020977),(1623,4161183773),(1624,999917878961684551),(1625,68916741670855888527229060),(1626,70126220906306276918108296),(1627,8523368657784785150088),(1628,38388006931716396070641746),(1629,92365487071319),(1630,5839044627),(1631,69825498677279),(1632,56630687899667),(1633,119860794826885),(1634,4058752127208774099017),(1635,68727664812061),(1636,122408425186410819356295234),(1637,119688342092277903713206338),(1638,9335065910730000933012),(1639,1148554809748152533),(1640,1139548159779184797),(1641,68725987065885),(1642,1819488887564034066),(1643,441403896880578610),(1645,70126220933327874010955926),(1646,1135007168165814357),(1647,527425932573040667241065750621),(1648,7859209291242790887558),(1649,53332622778385),(1650,1035950524204638342),(1651,574473094970082794893887996036),(1652,9445854497300731732137),(1654,574473094970082798742581878982),(1655,1139547611432919241),(1656,9335034403677772824780),(1657,1035953272043544681),(1658,8191327264457543311495),(1659,9445872500154771898583),(1660,67625804152854),(1661,140754603188429),(1662,69826371133471),(1663,9408884439714182652111),(1664,140204444549336),(1665,15302303844),(1666,139105000063201),(1667,140754468946149),(1668,5839069191),(1669,3837377677628094857224),(1670,9445777926760882086064),(1671,1134999475543875677),(1672,1067410293070250052),(1673,53332488675359),(1674,4990042280206309504225034221305990),(1675,1035937876733272169),(1676,3689691127350883926025),(1677,120410819035284),(1678,1044961022799421613),(1679,53332153073695),(1680,129757876101284),(1681,1121526065091354820),(1682,9076770979996407218326),(1683,815243902068105350),(1684,959366237707739270),(1685,9187519006128649724039),(1686,37480722203628425615786021),(1688,2150168177918503742550628840783876),(1689,3837377684775725768740),(1690,1031443076219551945),(1691,1031448024021876937),(1692,123709488275604),(1693,9445795942809799827632),(1694,9408965501757622247605),(1695,53332488708183),(1696,68725987041367),(1697,1315106070867517444),(1698,5704802357),(1699,7932987261437885997188),(1700,69827377520690),(1701,118761551708293),(1702,68725986992195),(1703,3557007382),(1704,9445746397715669582025),(1705,1153045214564901065),(1706,972894630990553221),(1707,1153045214564884681),(1708,161631296610313),(1709,1031444175731146949),(1710,8707908163812835532964),(1711,14227628085),(1712,1108012517094449353),(1713,9408884439714182586569),(1714,1153061709118496990),(1715,69825498636355),(1716,76473118420325222116303036),(1717,5839020054),(1718,1153061707440578750),(1719,1148545463832068262),(1720,5172603778213791504075572200849542),(1721,75264081897717705106325636),(1722,574473999819390250738065793106),(1723,8449581680390569533588),(1724,1139538264443093156),(1725,17614238560735380151456110419145769004),(1726,140754468946125),(1727,9076770979996205965462),(1728,2555846082366163931527589801771038),(1729,140204444418249),(1730,1153058409308528856),(1731,122601385541654),(1732,68723033915428),(1733,9445804950007712161961),(1734,1076417492459208774),(1735,140754200355032),(1736,9076798002144061571207),(1738,8560050449808729710601),(1739,136904768757975),(1740,1139538264443338916),(1741,574473397570472581674774593668),(1742,180229),(1743,2576175536713622981926657091674158),(1744,1783494179029745710),(1745,1139541011276013700),(1746,572025878461669447),(1747,9445854497302006997205),(1748,968391031967555785),(1749,118211795853513),(1750,8560262141533687939208),(1751,1153061707239252158),(1752,8597029514596345782420),(1753,3837386678229943779335),(1754,1031448024021803156),(1755,71335183677961894102401192),(1756,118761551274131),(1757,9445804952206936891567),(1758,1040457421158785193),(1759,1139534415481462938),(1760,57179504140296),(1761,1148541614736162970),(1762,9445872495206566863053),(1763,8781695141207319584934),(1764,1787969188669833225),(1765,1139536614907093149),(1766,9445881511201511907504),(1768,9445881511201579065520),(1769,4990042282019735149658621567631494),(1770,8707903660211597377704),(1771,463918595878494230),(1772,9076622340864584368191),(1773,9076798003793396162710),(1774,70126147096801536703266948),(1775,8560302678878136598664),(1776,139103590686908),(1777,7932955736241568268438),(1778,17114833125),(1779,1648386740299874343),(1780,1139537160501665897),(1781,139653010940109),(1782,88255422209552704338296836),(1783,3911164657772029132820),(1784,64383048432322900221247622),(1785,10847153946333888954374),(1786,1040457421293019305),(1787,15089819494550180372486),(1788,563003285440069692),(1789,1013429776953188487),(1791,51682885648415),(1792,51682885672991),(1793,633900564528076347923328843936),(1794,1148538315932745878),(1795,8523538463),(1796,572025877991931983),(1797,8389115933),(1798,9335097462319832539309),(1799,1031442526463664276),(1800,563003284634443793),(1801,4021858626415561875526),(1802,53331481927709),(1803,70126147164364328548991125),(1804,572025879535558743),(1805,9076843046386605293731),(1806,1031441426750709908),(1807,9408879935014238273736),(1808,81917173448740),(1809,140204444393673),(1810,140203236565127),(1811,139652338819167),(1812,1153045214162182304),(1813,8449590689239293116622),(1814,9408852905719624155286),(1815,76473819464162810965336226),(1816,69825498677335),(1817,1153045213960806560),(1818,1010196854899879905402200621122),(1819,123709488275589),(1821,14966988897),(1822,954875284611965093),(1823,999917878961578119),(1824,1040455223679312073),(1825,69826371084375),(1826,69826371051551),(1827,6107619359),(1828,30830486416546749686530052),(1829,3911124121526622322708),(1830,4464566973385440542788),(1831,124808865546388),(1832,5838725128),(1833,6510329933),(1834,7859069666459330330756),(1835,1026935627428962436),(1836,1035953270835585129),(1837,70125372288514438923477063),(1838,20605184100368234344513846969725632540),(1840,119860593524904),(1841,1026887242675462247),(1842,98964569841716),(1843,1071983720276615337),(1844,21763099804354644795244548),(1845,3910970977696532979718),(1846,1008926177124515936),(1847,9445872507302469804233),(1848,262470492037476332790507159556),(1849,999917878961954963),(1850,454910296508039221),(1851,116556756082772),(1852,2211045119104011747347490360803356),(1853,572004986935435337),(1854,5838725140),(1855,124809201172684),(1856,119860593524918),(1858,119687567288493311217205314),(1859,1648378493358686257),(1860,77078245444448234050519202),(1861,262470492295739760873408970758),(1862,959382182505652357),(1863,69824827506719),(1864,15089756444153316786180),(1865,9371909829592087273534),(1866,70126220757662195010773079),(1867,9076870067985376362662),(1868,572017632124198943),(1869,21104030036374498170841165133007650847),(1870,46732801130504),(1871,75264118773201901591314632),(1872,4464580496830585651207),(1873,12839492374438441771036),(1874,905316444639821961),(1875,2150158271677774314972788484874287),(1876,9445881521099197178046),(1877,9445872504002122743953),(1878,46733271146532),(1880,1450046),(1881,46733808074805),(1882,3394583752918373408805),(1883,11275001876),(1884,38387305919408949462474773),(1885,1315079681447600149),(1887,11275329623),(1888,1842030525804879918),(1890,9076622340864583655447),(1891,68726725238869),(1892,98410317652004),(1893,1652879341253935148),(1894,8301994210404135673992),(1895,1035941177416278183),(1896,17047027799),(1897,69827377856572),(1898,20771337597365468786936038550950920238),(1899,21104030009139818081447655068085469228),(1900,9445872502352250314772),(1901,4058752127208505663561),(1902,572010485164728400),(1903,1035941177416278159),(1904,454910297112125460),(1905,454910297112125493),(1906,2150158270771006118239077111218180),(1907,68723436593188),(1908,572024229798355023),(1909,1819482839713095684),(1910,68725584339012),(1911,563005484866117705),(1912,572013783632502857),(1913,32947139744644019507281964),(1914,1013428127954018461),(1915,968374535534575763),(1916,609133602681357510002217107588),(1917,53332488593477),(1918,68727664844845),(1919,11275001864),(1920,92365285679189),(1921,123156577378391),(1922,8389492795),(1923,92365487046743),(1924,17614096561584327188257083266009473030),(1925,1035953269896061033),(1926,8449424029661579591814),(1927,4612176961917619044372),(1928,98961885397015),(1929,19949416080169151068422148),(1930,55528894341140),(1931,436900845800972297),(1932,8560302678878136615108),(1934,1139536614907257008),(1935,1564849),(1936,74357498236005667501957255),(1938,7181320242),(1939,1148544912062988454),(1940,140203236565190),(1941,262474119626695511910847709250),(1942,9408695262138332397718),(1943,119688268305299409180672066),(1944,1139536613296603300),(1945,1783483730783207455),(1946,2028451434957481429006789376000004),(1947,9335083949319912857620),(1948,140203236565158),(1950,1157564204535513140),(1951,10810242428942808555524),(1952,29139474219027),(1953,141304224202848),(1954,129757876101316),(1955,8449419524959822987316),(1956,981897982156111924),(1958,139102583947446),(1959,1135026966690889852),(1960,1035947774888738918),(1961,1148544911861424294),(1962,98961750999061),(1963,10773348928149528936452),(1964,5838635027),(1965,59848580236854343578206280),(1966,1044961022799356068),(1968,125909249401001),(1969,1044961020786090148),(1970,125907236135081),(1971,92367500582999),(1972,9445881522747390468275),(1973,100067638419477),(1974,11275329599),(1975,10847153946333888954391),(1976,1819512527668027438),(1977,1842018981268070406),(1978,1476534279),(1979,65289853518020263967645828),(1980,67623992074276),(1981,954832948380205109),(1983,92369446740029),(1984,633902378433319108630298624204),(1985,810700165568127028),(1986,1135006070466060309),(1987,468430992873914404),(1988,1008905279020638229),(1989,60755385385630143480086664),(1991,9445795938959898312873),(1992,1153060608063037614),(1993,47832312832029),(1994,468425493705203782),(1995,3557138452),(1996,117657878831238),(1997,1139533859148005463),(1998,110621398517228526578942012),(1999,1153045214564835488),(2000,1139534415682724000),(2001,69827176136751),(2002,1116958684795887703),(2003,1117015860944035927),(2004,810717760304373812),(2005,136347965653055),(2006,1116962534965837911),(2007,1116962534630088791),(2008,1139548161390158012),(2009,428359293447726618612752400430),(2010,9076843046387410395302),(2011,1139534415279685777),(2012,139105000005857),(2013,1139536614974103716),(2014,9445872502350774812829),(2015,574473397570472579475550011524),(2016,9261310487120478986302),(2017,47833655009297),(2018,50583374045252),(2019,1108013067185733795),(2020,1044962120633180246),(2021,572004986935435334),(2022,572013783364026447),(2023,125907840344228),(2024,9408956494009484279928),(2025,609136625549358421578226147490),(2027,31435797993673398306627605),(2029,574469467639149535459931775058),(2030,136904701649112),(2031,136347495620628),(2032,3136216737647807332357),(2033,100064081977431),(2034,1112516666678870180),(2035,1008876143908749399),(2036,1134975281657454645),(2037,3837386691973973352455),(2038,2535563671855448907461402672087084),(2039,16617074155171688346047988177509171206),(2040,8301989711202689261700),(2041,262463237929012188374643032068),(2042,1153045214162165920),(2043,9445795942808457650352),(2044,12214525972),(2045,100061397295157),(2046,1008906380478423093),(2047,262474421489161483201370275844),(2048,139103724937380),(2049,1842008535035191302),(2050,51133398310982),(2051,1148557007630540963),(2052,3837359656632313847816),(2053,495453140528324615),(2054,9445872513895646904477),(2055,657599221734563903),(2056,77379554454049721255460998),(2057,1148553159608279203),(2058,1153058409308496073),(2059,5704491030),(2060,127007486189734),(2061,3874271165776117669908),(2062,1121515616441466952),(2063,8560320698774204096645),(2064,563003285574426655),(2065,631419546256495266526410383522),(2066,981897982156275784),(2067,262473816140686350512724017158),(2068,140204444410057),(2069,1153060604506030237),(2070,10939785279),(2071,9224371956382669693085),(2072,17114783907),(2073,9408978992213727133853),(2074,633896635297792662644333117608),(2075,71335183677961894102442152),(2076,139104060399804),(2077,314473646016437503046470615084),(2078,609136625549358421578964369570),(2079,626473529050426283464194359458),(2080,9335174023512558469308),(2081,468429893160837125),(2082,8781695141206178652343),(2083,9335092958717722132648),(2084,53332622827537),(2085,2150158270771006118239079124811820),(2086,1049449223894909060),(2087,139099495915605),(2088,9445777915215942647983),(2089,4899110929),(2090,9187523507530461675646),(2091,1130507972356915350),(2092,139104060465340),(2093,1139536614974365892),(2094,92369446412309),(2095,8560226109437932765193),(2096,129757943210147),(2097,139104932913368),(2098,314468810239245950951148912646),(2099,1182081070102560481626322915097160767322308652),(2100,1026930677478531177),(2101,8486529193585601749044),(2102,8214690355266556165292224770646037),(2103,1819524075560075308),(2104,959356338948612199),(2105,109407715909654),(2106,118761551339653),(2107,1148540514956050595),(2108,8560320698775210991749),(2109,574474000446768720772995268740),(2110,139103590449315),(2111,923327541929648231),(2112,125908377215139),(2113,9076653868810755031091),(2115,563000536660934676),(2117,32989308690452),(2119,74961259836229473207877752),(2120,123151745474580),(2121,9445872476512251559964),(2122,3837287601237500936200),(2123,1117002668415320073),(2124,468422194901835797),(2125,6308945987),(2126,12214853719),(2127,436899746759172127),(2128,117108928127037),(2129,1153058410315030729),(2130,3557007368),(2132,657599221734236180),(2133,1121489225746792580),(2134,16711491747),(2135,671116617820700759),(2136,9408978992212720500893),(2137,609133602644441523650286469254),(2138,9445881521098727366875),(2139,1112507315259490436),(2140,9408947486809692741782),(2141,10939785276),(2142,824258247410106500),(2143,8523413693780588830886),(2144,10939785303),(2145,21441953300487),(2146,77380587354571475543408708),(2147,9445777926760680726704),(2148,5050857322271465647712939344142389),(2149,118761551593494),(2150,7822077086474583842838),(2151,1824004582758588422),(2152,8560226109437932765204),(2153,5387052824447534465111),(2154,74961665921339463051051204),(2155,74357239914028594649227399),(2156,74357239927539943622721671),(2157,9408979012007554146520),(2158,8523427195233286537380),(2160,68725986926665),(2161,1044961022799618244),(2162,436896997912920086),(2163,139654688219262),(2164,127008962617540),(2165,8523427206229543993549),(2170,314468810239385581783668662292),(2171,139105000087740),(2172,1076479072627450006),(2174,262473514794756239832910438421),(2175,1237129),(2176,609133602681357481412095959123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95413189f50b65 0x206212ac5670d2a 0x16cc13683fb0212 0xa4c35b801511ea) (w 0x159c11982550d06 0xf6c515444d8d2a 0x96470b85910b1e 0x1adc226872f01d6)) (q (w 0x1a5412a8683052a 0x72a12ac2330ace 0x6c2b3818f1a3a 0x9647ae429584aa) (w 0x8cc05e820d0396 0x11362b382550036 0x5d42c781eb04b9 0x229471389da83d7))) (q (q (w 0x1c7c4a344cf9166 0x72a267c4cf126e 0xa5422681eb1f6a 0x159c34a801b04aa) (w 0x9bc26742558466 0x1f5452787ea852b 0x2db2226c7c90fc2 0xefc12e81cb089e)) (q (w 0x163c1b08e170c22 0x133e0068177203e 0x1cbe00880170899 0x834520903f21ed) (w 0x64c47a85b300c6 0x159c70682330d2a 0x1f2482787e09033 0x206613782551032)))) (q (q (q (w 0x385c1068a4104b9 0x20640bb901f1676 0x400240cc2330ace 0x206640c89f582ae) (w 0x228c5a289e51165 0x1a540c9826d0596 0x28ae07c826f0466 0x24e2560cb6f102d)) (q (w 0x2d14560cac11cee 0x385c12e8ac91146 0x28ac2268177203e 0xa5413780f9041a) (w 0x95411985670e5e 0xb544f242959032 0x11364a38949108e 0x25fc397ce0710a9))) (q (q (w 0x11345648ac11457 0x5dc80f8e1704ba 0x3f1c0c781930f86 0xa5419a85b71bea) (w 0x95411985670d2a 0x27d444842959032 0x64c26782fe889b 0x16cc2d88b4f02b2)) (q (w 0x95411985670d2a 0xbf240cc62d099f 0x164401e8e170da6 0x8cc2b3817503d6) (w 0x19142aa403d84aa 0xee4196858d0c86 0xa4c341844f0996 0x9c413684b9052a))))) (q (q (q (q (w 0x1b4c0c988f500c6 0x95411985670d2a 0x1f0a0f5c4cf0c42 0x9540f589f5a0f6) (w 0x7ae01e88190396 0x1a0c00984cb0aa9 0xa3431786430c8a 0xca412e82950972)) (q (w 0x16442c78e1704e2 0x20640f58177203e 0x8cc2b386950396 0x7ae01e84cf0c42) (w 0x18c17f901f06c1 0x63c31e820d11ea 0x954119856703d6 0x3b1438f41eb899e))) (q (q (w 0x3f1c226833513ca 0x564558887710e6 0x15ac267862103d6 0x7ae11986950b2e) (w 0x62106d0811c35 0x1a0c2228d5b21c6 0xd84031826d0526 0x34740e582330b5e)) (q (w 0x7ac1068567192a 0xbf214ac62f0d2a 0x1f0a226c59115fe 0x64c22681771bea) (w 0x159c12a82950b6e 0xa5634a81eb041a 0x64c17f81770899 0x9542b385b30b62)))) (q (q (q (w 0x12e634a81eb041a 0xa54369901f13e9 0x1a540f5820d0972 0x3c320f5c2550ace) (w 0x159c12a844d02e2 0xa5400890bc852b 0xd7c790429584aa 0x18bc009444d8d2a)) (q (w 0x164225cc2fd0652 0x72c39284b91e1a 0x16c47e3818f007a 0x8cc34a85b71bea) (w 0x7ac226829504aa 0x1c9481e418f8ace 0x5dc2c883290026 0x8cc34a803d05fe))) (q (q (w 0x159c226829504aa 0xf60f5818f06b6 0x440ab8a231b35 0xa540c78355007a) (w 0xf62b381eb089a 0x22ca0c7c44914c1 0x22c20f5c83916ea 0x244451425593ca)) (q (w 0x12e682e8b32852b 0x132e27782b1210d 0x163201ec5c90079 0x7644a244cf9ab6) (w 0x1a0423445af926a 0x1a061858a568c7b 0x7dc1f784c11465 0x2f9417486eb0dd2)))))) (q (q (q (q (q (w 0x1a8457e83d30d76 0xe7a40cc2ab1366 0x27d618d88f58846 0x1b340f983cd0e89) (w 0x306460e82f105d6 0x2b060488e7694c3 0x2b9e1da83b90a69 0x1b1c7ce83d31461)) (q (w 0x1b2426086a11366 0x27944c383ef0d42 0x19dc35a90229463 0x2d942ea885a9667) (w 0x174c5b24b4f9106 0x2db6388855496d7 0x22445b7d0a105d5 0x428458d4b73a00e))) (q (q (w 0x21dc4cf889116f3 0x4400d82cb16e6 0x14b46a84b73802e 0x30463888be98856) (w 0x2cc412e8bc10b21 0x56c00584370b7a 0x9725e0c15d02ae 0x2ba41f28e4b0196)) (q (w 0x21ec2708a6917c6 0x217c5e087e11822 0x56c00d829b0556 0x221c0ab80170022) (w 0x21cc58d86df16d6 0x177c2c74bc196e6 0x30860ae81570c1a 0x56c0c78d7d0789)))) (q (q (q (w 0x5c0ec87e102ba 0x484613c01b0022 0x1ab438487e10d1e 0x21cc5e0889103b2) (w 0x5c008801b16e6 0x484613887296e7 0x1c243f0868f200e 0x4400d86ad133e)) (q (w 0x170c558499f802e 0x1b7c5a74bc18b8a 0x1e8c6f389be969f 0x372420a8384984f) (w 0x3b8422f843b09c2 0x309c1a08f7320a6 0xecc3bc87a70fba 0x3bbc2b186cb0f3a))) (q (q (w 0x1e3a616c30b0b6a 0x1fcc00f878f8862 0x21ec29690530996 0x4400d845f09c2) (w 0x312c12e4c6b802e 0x31ac06580df10be 0x972635c15702b6 0x37c22b885f113a)) (q (w 0x5740ab815b0196 0x2224561489d860a 0x31da0aec15d02ae 0x31de2968889828e) (w 0x7c0ae84e110f6 0x227482984cb0fe6 0x5c008801b060a 0x2f045a78c2d10fe))))) (q (q (q (q (w 0x57636f8869110e 0x116476a81f72201 0x13845e88bc315d2 0x1bd443d84bd05de) (w 0x2d3c0ae8c6b0e22 0x21a4165869908a2 0x224436f8bc1110e 0x576347886f133e)) (q (w 0xb2c0ae8b6f10e5 0x21ca0aec99f1122 0x57443b800b16f2 0x21bc4cf88911782) (w 0x42e20aec6df16e6 0x135c6bd44cb8d1e 0x21a672985470a96 0x1c74867843b1dc1))) (q (q (w 0x1b4038874d0ea6 0x21fe3858c0a90ef 0x1c12443c1810b49 0x227634f86611b1a) (w 0xabc17481d50d8d 0x297c1e68e12969f 0x81c0ca4b739f2a 0x100c34a805d040f)) (q (w 0x363a02ec5b10a7a 0x14a486d4b798e1a 0x1ece0ab87b2985b 0x2bba563c0f1158d) (w 0x1c542c34aef8e2a 0x31ae22490d88b0f 0x1b3a66cc5df218d 0x171468546cf894e)))) (q (q (q (w 0x342e3378e2e99d7 0x40fa645c5f51915 0xf146554d2f8cde 0x175e1da85d69957) (w 0x259a6a8c33721c9 0x426c5c349678616 0x35ee0678f40970f 0x35c26bec3cb1cb9)) (q (w 0x6cc7534d719c4a 0xc4607883108367 0x85a040c15b0101 0x2fac6d041b38366) (w 0x36362df8ea0842f 0x298261ec0df1879 0x16fc0664a6197d6 0x24942e1896a819b))) (q (q (w 0xab6156884c9b27 0x366e4b585bf12c1 0x237a6d0c42b13f1 0x1c7a6e7c8d50b86) (w 0x116c1e781171a32 0x346653289e3086e 0x37c2ffc5ff09ed 0x17fa6f3c00b0b7a)) (q (w 0x2a4a2ffc00b0b7a 0x115c04385130c06 0x97222bc2ab060a 0x7644f180cb0eb6) (w 0x116479788e68eb7 0x10dc0ec871f068a 0x3747b983c111a2 0x15ac2e387b10fa2))))))) (q (q (q (q (q (q (w 0xf4468859706d2 0x407c68e80810eb6 0xc1400585bd0ace 0xc144f181711b7a) (w 0x14a40df40819b7a 0x27e40cc8f38868b 0x37c2b58d188333 0x1d6c05887e68eb7)) (q (w 0x2040c6818b116a 0x145c6ba475b82e6 0x239c4708a951e5e 0x76446888b501be) (w 0x1f4600585bd086e 0x3fbc13686651565 0x1c7c6a280f90206 0x1c7c78880df086e))) (q (q (w 0xbfc31082390162 0x399c36981cb066a 0x1f4464a8df50d2a 0x171c3d885670b7a) (w 0x165c1b4800b0ad6 0x2a4e2ba897e8da7 0x1d6c3698ab3919e 0x57c0b681730332)) (q (w 0x16f40ec869902ae 0x666040842b0016 0x1b4e0ec8ba51565 0x23a46b183451d01) (w 0x16f434c8b6b0da6 0x3f3c04085670016 0x3f2c3bc43458332 0x3a0435084bf115a)))) (q (q (q (w 0xcd41a888e711c2 0x1b4e468843703b2 0x278c18281a1131d 0x22d436980df0856) (w 0x6647e783450102 0x2c2b585c70f9a 0xc5a0ccc59706d2 0x1a844f188ad005e)) (q (w 0x37c0cc87d111ce 0x1e243d881d9116a 0x2c2b585c70f9a 0xd14040859706d2) (w 0x3e4841866c8103 0x1a844f2871f0596 0x2d1438f4199886e 0x1b4e0ec8df5066a))) (q (q (w 0x399c19a86210332 0x2046fa818b0d2a 0x171c3e68155068a 0x165c2b583690016) (w 0x17dc17d8f2a8103 0x390c3508199115a 0x55621b847d0a2e 0xd160ec80811161)) (q (w 0x116422d8beb21f9 0x3d542ff88968bef 0x1ddc3e585c68eb7 0x1e262f989328b8f) (w 0xd145ab851b0eb5 0x16f421b803d0d2a 0x1d6e04085670016 0x3d123d8c9e31ed6))))) (q (q (q (q (w 0x165c6198ec70c06 0x171a3e5c4371c12 0x1ec418287cb0a22 0x165c2b583690016) (w 0x238435088ad11a2 0x22c421b8e090eb6 0x1722e3c08103b2 0xc74874405d86a2)) (q (w 0x2dc52289e28f63 0xa047ce47cb8006 0x1f2c3b2828199aa 0x1e640a887dd0cda) (w 0x23843ce877b0ef2 0x382425f88d10b2e 0x10dc1b486a1115a 0x1dee54b8c328ecb))) (q (q (w 0x13f4740862f00b9 0xda400585bd0ef6 0x22b436f85970856 0x17621b8e090d42) (w 0x28f476381dd04fd 0x38243b2805d0762 0x171c11f87b1068a 0x165c2b584370eb6)) (q (w 0x329a02ec0810ace 0x136c51e8ec70f4a 0x3ca213fc437074a 0x7400c801305fe) (w 0x358c459434597b6 0x159c00585bd068a 0x1ec402e8b6b0102 0x1c4435990b48763)))) (q (q (q (w 0x1741d888b30b8f 0x2d7c41e405d8102 0x1c8c051408191d2 0x1bc1cc8bcd060a) (w 0x20f43fc811900d2 0x10dc586881b1112 0x2344215800b0b7a 0xcd447081d911ce)) (q (w 0xd0c1a385290e3e 0x17446f80810e3e 0x3ac469d408194ca 0x8c21d8ca070c22) (w 0x19b46f387cb0502 0x1de43cc81510fba 0x22b470483b30f3a 0x259447f896d0d42))) (q (q (w 0x1742b58369086e 0x9bc41d4231897e 0x20428d8de71072 0x1d6e5a589da8503) (w 0x8c421b800b0502 0xa062ba86288463 0x22cc04085758d32 0xa461142318462)) (q (w 0x46c07e8103079e 0x36408a845b08ba 0x8c45154629886e 0x5741d8423183b2) (w 0x1acc29486ff0596 0x20411887110d22 0x2e02040c00b0b7a 0xc747b28231940e)))))) (q (q (q (q (q (w 0x224417686331e9e 0x69466c42ed8d22 0x14bc7a783b19f9e 0xbb6215871105da) (w 0x3e12207c511081d 0x3f343da476584de 0x25fc314840f0eca 0x16f421b854105da)) (q (w 0x25cc040856b06d2 0x1744b588b1121a 0x76447381d90016 0x3dac2ff88b485db) (w 0x23a2207cfcf02e2 0x373474046298e22 0x16f466c808111d2 0x1c023b2c6290016))) (q (q (w 0x3a04319852f13de 0x84c207808111d2 0x226431482ed0eca 0x18a61578c1e881f) (w 0x2132207d09d081d 0x1d9602e84fd1c02 0x3d42118c6910461 0x29e40ba86331f9e)) (q (w 0x1d946f388c50462 0x16f4441896d0e22 0x20402e842b0016 0x39823b2c40f05da) (w 0x18cc11181df1f9e 0x10ac3088a791a76 0xf140ae8dae83bf 0x16f40ef823120fe)))) (q (q (q (w 0x22cc2ba82ec8f4b 0x68479647b1881e 0x72c08783990472 0x740098ce505fa) (w 0xec42978907078a 0x1e942de81df0856 0x574503410f96c6 0xec40878f008763)) (q (w 0x1ec40ef87a509fa 0x20402e85bd08e6 0x1760058765081e 0x17438885751165) (w 0x20ea02ec40f05da 0x103c1378e071bce 0x1747b382ed00ba 0xc1482f405d85da))) (q (q (w 0x2c2de89e3022e 0x396a040c71f066a 0x398c1d9410f8b7a 0x4640258f731c92) (w 0xc1422c84db09d6 0x20406e80d1021e 0x1c7c4c482f707d2 0x366c2158369086e)) (q (w 0x43e00581d900ba 0xf047898f250765 0x6d457e810301fa 0xf041d985f30bf2) (w 0x9fc2b98ca6836b 0x77e00584db1d8e 0x17408781010559 0x181c416410f8016))))) (q (q (q (q (w 0xbb6350881915fa 0x1dea207ccb90bed 0x1a8470488ad0106 0x285453b457383be) (w 0x2bf415087748aeb 0x31fa2fbc6a11da6 0x18240ea81db1d5a 0x19b43e585f70d86)) (q (w 0x1ddc3cc81510fa6 0x22b4207895b1e5e 0x10dc0ef8e090d42 0x2e404041518016) (w 0x22c2040cc7f016e 0xda421b81d90ae6 0x2de36f810f0b2e 0x1c7c19a88f91079))) (q (q (w 0x15b44f180dd036a 0x21e4704866d0ac2 0x2c2de851b086e 0x3a1c4f241b58d42) (w 0x1f74176882d0102 0xda40ef87790f32 0x3bf443c84371c12 0x9bc3c440818d42)) (q (w 0x1a840da808111c2 0x21e42cb8e090ef6 0x10dc1b486df03be 0x21e43bd851b107e) (w 0xda421b81df1c12 0x1b7c08785970856 0x2060ec872f016e 0x2044b088fb02a1)))) (q (q (q (w 0x165c02e836903b2 0x7fc2d9405d821e 0x206346867714d6 0x3aa427e8a07146d) (w 0x1c444fc80811aca 0x10ac00585bd0c5a 0x2de087805d16d6 0x25fc140805d11d1)) (q (w 0x1a6405b81519166 0x54205bc05d03b2 0x17602e81d90d32 0x174316871114f1) (w 0x16f4215810f016e 0x1714628405d8016 0x106c2129025068a 0x16f431685c714f2))) (q (q (w 0x2de0dd87110dbe 0x65c4dd82690dfd 0xd43598529035a 0x1094196800d0026) (w 0x3d940b6865f0836 0x345c67982230c22 0x1c442de81b9016e 0x43e5e0886e816f)) (q (w 0xbc4155826f0b31 0x3d442128bdf0426 0x54668b8cf312d6 0x18b41ef8d7120d1) (w 0xaac13788ba832f 0x10945ef821305e2 0x5442e18925204a 0x14a40cb8d1719e6)))))))) (q (q (q (q (q (q (q (w 0x11cc11883b10a5e 0x1c4436f810f03b2 0x1144005805d016e 0x1746e7800a82a3) (w 0x65c70f8b90832f 0x2c02e84730a5e 0x814535419782a2 0x6fc6b2870120d2)) (q (w 0x1c4436f810f0c5a 0x2dc0a881971b9e 0x54602e800b08a2 0x65e7928f2b0cd9) (w 0x159c6de81711f7d 0xcd43108198836b 0x6666fa8e670d2a 0xecc7458df713c5))) (q (q (w 0x14440cc88e111aa 0x10dc6ba88ad1c12 0x19a4332800b0b7a 0x239a0cccd45045e) (w 0x10c0ec81990da6 0x7645494199831a 0x18840aa86d283ff 0x37d47338695066a)) (q (w 0x1e620aac56b0b2e 0x53c73d8d750a22 0x238435088ad0cda 0x55446888d511ce) (w 0x1a640ec81ff0332 0x165c00585bd086e 0x1740a8818d0ad6 0x23345bd8d74829f)))) (q (q (q (w 0x6340da814f119e 0x16f421b81d908a2 0x3402e81510016 0x227c4558e8a829f) (w 0x235401e88ba82ab 0x226401e88968333 0x65c1178154836b 0x278c22d82f509b6)) (q (w 0x22b42b580430b2e 0x7644588e090d42 0xeca0aac1b5086e 0x19b4288824317ca) (w 0x37dc3f2815303ea 0x38240da81551a8a 0x165c21b86a1115a 0x53c458856b0086))) (q (q (w 0x53c45981d900ba 0x146c5c7414f82a2 0x2e340c68d7502a7 0x7640a79069173a) (w 0x17400585bd086e 0x54c3bd414f82a2 0x1a84456859703be 0x2e740a88b8d1c12)) (q (w 0x10dc02e81d90016 0x65c05c8e8a82a7 0x116c1b684db0e3e 0x1714456843713c6) (w 0x14440fa40b98016 0x2e20aac7e50766 0x256c47d81551ee6 0x10dc70481530b8a))))) (q (q (q (q (w 0x7645ce86a1115a 0x5442cb800b171a 0x40c38f419780ba 0x54e0a98197067e) (w 0x16f423987811079 0x159c0a7805d0016 0x10dc082883902a6 0x65e28d8842820b)) (q (w 0x1a8470488ad0ef6 0x10dc082892704fe 0x15ac2cb805d02a2 0x17fc0cc410582a6) (w 0x382445683b31ee6 0x23ac493827f0d42 0x15ac0a88437123e 0x66602e810502a6))) (q (q (w 0x7fe455878111c1 0x1a844f182f50171 0x55205cc4371c12 0x6d43c088d11ee6) (w 0x11cc0ff80b901be 0x2c2b385970b7a 0x1a8445684371c12 0x1740828153029e)) (q (w 0x1e0447441058332 0x16f423981051166 0x53c0a8805d0016 0x239a082c1530ace) (w 0x17423988b10f02 0x2c2de81530ace 0x4160ec8105029e 0x37c42781030171)))) (q (q (q (w 0x23fc6e7826f0b32 0x364c68b85c312ca 0x2c082847b03b2 0x1d6a05cc15100ba) (w 0x364c05c891d032e 0x1740a8810508f6 0x17600581d9086e 0x78c720831d1955)) (q (w 0x1b2205cc5970d9e 0x21fa082c6a30982 0x764496414f8a5a 0x54e206860082a3) (w 0x275a0aac1cf0af5 0x65e34985670b9a 0x666347852d1b21 0x365a0ffc7170db9))) (q (q (w 0x24449742058bba 0x51c7db426983b2 0xa0634b88de84ff 0xa6c426890f12d9) (w 0xcfe500852d05db 0x76449f871711fa 0x3d4429588fc868b 0xd160ec893f068a)) (q (w 0x24fc1a2852711f9 0x128413f434583b2 0x3eda13fc345125e 0x24fc0488969095e) (w 0x51c1a2892f04fe 0x30b417686d884ff 0x12bc7148f510d5e 0x24bc13489690e2a)))))) (q (q (q (q (q (w 0x3d42176c93f03b2 0xbb42a780d50836 0x25a425787151b8a 0x24fc0ec892f04d2) (w 0xcbc67488a881ab 0x270c2c38ca10cde 0x157c07781371f62 0x25a4257871501aa)) (q (w 0x24fc0ec892f04d2 0x8dc2f48da681ab 0x11ac577867319de 0x25a438a84af01aa) (w 0x24fc0ec8269125e 0x25b41a7884c81ab 0xcfe19f80d485db 0xcfe19f84250aa9))) (q (q (w 0x3d441a2c52b172d 0x1c5c06a8cf7067e 0x10947d08f50867f 0x323c48188c486db) (w 0x1c5c2ad891d06da 0x35425384a1125e 0xdb613f8807067e 0x372c46280df0591)) (q (w 0x35419f84a1125e 0x8746d890508593 0x19ec01b817b1ea2 0x27341608c391402) (w 0x285c16189fb191e 0x414c06580df118a 0x24bc38b85530592 0x247413f88070942)))) (q (q (q (w 0x220c06a833f094e 0x14b41768f50806f 0xdc1b6852b0a4e 0x369201bc0d50e2e) (w 0xf944ed40d587d2 0x42c6f1417b87ce 0xb063ff88b084ff 0x7e60fc81fd0b49)) (q (w 0x4f61c1813d0701 0x1e745d78dc91b65 0x7f621c843b0d96 0x34da164c5e91b2d) (w 0x1cbc4a342ed888a 0x2c9c02e897a867f 0x24947428fda86db 0xde401484df0e46))) (q (q (w 0x116c07e810300d2 0x278c18281150236 0x16f421b890d12e6 0x2c2398451096e) (w 0xde61b6895512f6 0x13c1f184d5186d 0x394c2a589890a8e 0x10dc486897308fa)) (q (w 0x103e06e836d12aa 0x46438f83750e75 0x2c21b83c11626 0x103c28284ff18ce) (w 0x25cc1bc80dd01a2 0xdb44aa8437121a 0x18b45b0436d92f6 0x9d41fa43758e1a))))) (q (q (q (q (w 0x22c47f4836d06f3 0x10e421d8e8a86db 0x30ba207c45f08b6 0xf4c5d7447b8b7e) (w 0x12de185845f1dc2 0x153e26d84eb1809 0x22ec46589c11b05 0x309c0428eca8adb)) (q (w 0x32c70788c30ae7 0x231407c8335022a 0xf9460489af092a 0x306460e854709fa) (w 0x15b4347823d0a9a 0x110c20e84a3119e 0x22ec45e88c70112 0x161e19e8aa08adb))) (q (q (w 0x1de46e490950705 0x166631587dd0fbe 0x17de7a48363167d 0x11c22fcc7111aad) (w 0x14343a245ff864e 0x1b3e2208dec8c03 0x152a369cd090e59 0x1cee282871f880e)) (q (w 0xbaa3adc21f1da5 0x2a642bc4765972a 0x28e47268213080a 0x22ec5cd8a831076) (w 0x28142b0833506aa 0x107445e86950b66 0x17540c583f51196 0x198486247758ad6)))) (q (q (q (w 0x2e6c541829b1e7a 0x24c4878cfd0dd2 0x15ac16a89e5119a 0x188441d83f51196) (w 0x1dd620e88bd0eea 0x8ec13682930d05 0x1fb40e5844b0212 0xa4e42f817302da)) (q (w 0x40044668e6513c9 0x123c7da86210526 0x1dd446185671cce 0x22fc34a818b0baa) (w 0xa4e44b88cf0b36 0x79409d8b9507e5 0x22dc46381ad03ce 0x46403481cd0bb6))) (q (q (w 0x24c4668d9d18c6 0x1ac391448f917e 0x88417787f71e66 0x4646ce848f0426) (w 0x42405e80c51076 0x62c45b88c701f2 0x39a2110c0b1039a 0x4740a080a1008a)) (q (w 0x79c0f280cb0276 0x6b43b28d9d022a 0x46417780690426 0xda445b88bf1e22) (w 0xb2c04988cd0bb6 0x1141aa8a9c808b 0x8ec1108f2d1076 0x176c0c582930162))))))) (q (q (q (q (q (q (w 0xa4c1ac8f26808b 0x1f47c540a18316 0x11405087ed02d6 0x1160c5885f037a) (w 0x124419a8483117d 0x2ccc7448a0509fa 0x176c3558f2d01f2 0x217c0228a070316)) (q (w 0x116149862d0526 0x1c443b86671bd9 0xdf2050c11b1dc2 0x393a08ec5791536) (w 0xc1454188bd158e 0xec43b28223023a 0x158446188bb0596 0x1c1208ec3f51196))) (q (q (w 0x233408e813b87be 0xa0c33b833506be 0x21643168f530baa 0x1140c582930d2a) (w 0x62c14986df1e8e 0x3ce45cd411d8b2e 0xa4a0a0c3f51196 0x1b4072416b974a)) (q (w 0x382c41d8e511cfa 0x232c00588b70596 0x32f4220813b07ea 0x18b47a98677066a) (w 0x23340b588c310b2 0x50408e88bf0daa 0x232c0c580451176 0x116149869507ea)))) (q (q (q (w 0x3960e58a6b14b5 0x29a2022c045112d 0x2f2c6318ae90c02 0xb2c62586dc823b) (w 0x1c444668a630c2a 0x2d246c68e6a8277 0x230c83581418ac6 0x225c31086771ec2)) (q (w 0xb2c16887010dfe 0x217c11881cd118e 0xfd44658045118a 0xc4c361847a82d7) (w 0x7b20f2c0cd18fa 0x3d940b68f8f0072 0x79446188970c22 0xbbc17582130536))) (q (q (w 0x231c6318bcd02d6 0x114402288c5116e 0x8c40e683f51196 0x8c409d885f0e22) (w 0xe634b885f0e22 0x230c3018a8308f5 0x24c79e8de10dba 0x4ee1fa88cb0a82)) (q (w 0x106c2a880430bed 0x195c32c90cf0856 0x180c2d385e108be 0x1f6c52f83c7112e) (w 0x1d9c7f688c314ea 0x188c0f285150ed2 0x318c4c38bf50c42 0x4ec46686a113ca))))) (q (q (q (q (w 0x243c5e6829b03a2 0x233c16a8a390426 0x231445b88c70072 0x1a5c1fa88cb008a) (w 0x7443538a748073 0x243c37582d70dda 0xf1c16a88b71472 0x13f4296877d119e)) (q (w 0xe602288c50072 0x2f8c2868649180d 0x2ba45e58a69023a 0x24c46684e11832) (w 0x230445b88c706d2 0x3fc7b9411d8072 0x1e746e4811b0232 0x231c09dcbcd0766))) (q (q (w 0x21c40a98bcb116e 0xe4460811d1176 0x7dc4a186c48073 0x214177860903e2) (w 0x318c60c874505a2 0x230208ec7990fb2 0x1b5402e836d2042 0xfd44658039117e)) (q (w 0x54c438813a8073 0xe441d413b9796 0x1b547d488cc8073 0x107445f83f51196) (w 0x23347d488be82d7 0x232c45e841d0daa 0x17ea0f2c03907ea 0x39f41a3843f19a6)))) (q (q (q (w 0x8864c885090202 0x22dc110856d117d 0x231445d8093119a 0x886530854c8127) (w 0x20ea149c4e90562 0x230401c80450126 0x2242c388be8127 0x474055441d8a8e)) (q (w 0x1034203883b0a06 0x217c45f80890a9a 0x233c34888b7118e 0x107427e85c303ca) (w 0x23041fa88cb0126 0x1144628039117a 0x231446080930b0e 0x1b846c04093808a))) (q (q (w 0x22dc4638f830982 0x3e54049854103ca 0x22f404488bf067a 0xfd446585c30072) (w 0x22fa055c045118a 0x107619a8a3f15f6 0x123e0f881f70b49 0x170c2b18095184d)) (q (w 0xf9408e8d808923 0x1f6c3048bad0392 0x30643b487e50922 0x170c10b878b183a) (w 0x147c0808b2e8393 0x148c1d083a50c56 0x1da43e087e50392 0x30742a088b7118e)))))) (q (q (q (q (q (w 0xfd446585c31832 0x7e424782ee8393 0x232c2e181c9074b 0x217c43f88cd07ea) (w 0xda420e80ab118a 0x233c348809309fa 0x11401c88bd03ca 0x726165889c8157)) (q (w 0x22ea20ec30508d1 0x13f405584918bf2 0x22f40f288cf0126 0x22c46540ab8072) (w 0x128424a833507ea 0x25c05a81428117 0x1b46e483e1012f 0x22c45d83631346))) (q (q (w 0x306410b87670e7a 0x45408c8c63074a 0x20ec43f8335119a 0x14b40cc849501f2) (w 0x8f404484cb0942 0x231445b88c710be 0x1a4401c88bd008a 0x2ac04981e5119e)) (q (w 0x2d52044c3f51196 0x124402288c51e22 0x7944678039117a 0x22445f80ab0126) (w 0x2d66ce8ffe8117 0x40472383c70906 0x14a4297883b1e92 0x22445f843f0116)))) (q (q (q (w 0x233c02288c5118e 0x226055809303ca 0x3c4423f84fd0bf1 0x22fc21a816b119e) (w 0xe445e80890886 0x22ec7888dd68117 0x11446284350116 0x22f40448443117e)) (q (w 0x10d46ff40458072 0x22422188bf0a12 0x1144608039117a 0x10fc05a40399076) (w 0x11628489910202 0x1c9a044c1010905 0xe445a408b874a 0x24e82389f28073))) (q (q (w 0x159c35b8f611fa5 0x2d643b81648157 0x3b7a0a1cbaf08b9 0xf14642416b87fa) (w 0x8f638b8a0c83cb 0x394c2a581d112a1 0x33f45fc8a0b05ae 0xfd616a82ef121e)) (q (w 0x3e7a1fec6ad1f71 0xf3c55444918a5e 0x14a42978c968a3f 0x15460758c708a47) (w 0x15b663590d70031 0x34722c3c6a703e9 0x2d4a2cdc5670b92 0x138c49b45f78942))))) (q (q (q (q (w 0x180638b85548bf7 0xcba0a8c09102a1 0x1aae235846f0962 0x2f3a362c3a31211) (w 0x2fc1cd46d58a66 0x251c1b689368dc3 0x138463e8c248e7b 0x1dd607789b48ecb)) (q (w 0xfc2323c647206d 0x49e3598531024e 0x1dca3bdc2a517e5 0x14c46ed477387a2) (w 0xd4c1ca477d8d1e 0x1e261f2854c8f03 0x39223d2ca731bdd 0x394c1f1804b008a))) (q (q (w 0x14246a089910a96 0x392a3d8cd9d0232 0x13845348ae90a1a 0x3a1482447c181be) (w 0x14b411847cb8766 0x1f4602e88a08f9b 0x208a3ecc0df1529 0x29723f6c82500ba)) (q (w 0x187a3fbcc9700ba 0xbfc1ca47ff8372 0x201e08581091a8e 0x6400e82fd0729) (w 0x30ec40382db190a 0x3212403c697094e 0x129c0848b4105b6 0x127400c483b8d2e)))) (q (q (q (w 0x1a5c253810b18d6 0x201c41d904c909f 0x354a403c84f0856 0x110c4e883c50a4e) (w 0x217e2e98fc8909f 0x24ba441c4ad13d9 0x93a44bc93f00ba 0xacc76988ad83b6)) (q (w 0x22de28183b2916b 0x208a137c26f0071 0x24fa45dc4e109d2 0x3e6c49d426984d2) (w 0x22fe0a8893c917b 0x2262460c4e51dad 0x2af401c48c384ea 0x231e1d6883c918b))) (q (q (w 0x414c3fc48cb91d2 0x233e487883c919b 0x2ac2228ec90d05 0x235c2c784cf02be) (w 0xa3c55e86430c5e 0x1c6447388db0556 0x1a1c13a80390e26 0x361443185cb0ace)) (q (w 0x230c0c340ab9132 0x83c6858d06920f 0x2ac34d886304ee 0x12ac7a6420f9186) (w 0xfc7f849338962 0x16ac7f188e892a3 0x159c46d84a911b2 0x256e10788e70156))))))))) (q (q (q (q (q (q (q (q (w 0x83c47382751189 0x3b92462c8d712b6 0x3864474496581b6 0x120a4c4c8e70b56) (w 0x23624c7c4fd14ca 0x2ac46284a51312 0x256c1478621041e 0x2ae44c85cb0ace)) (q (w 0x2c5a107c29d1325 0x2f40628e2719a6 0x134459141098212 0xcb45ee846708c2) (w 0x31741eb83ad0212 0x37545e4819d007e 0x1a1c2c783930cbe 0x191c01c862f0b56))) (q (q (w 0x159c147803d04e6 0x1eac00e41098b96 0x4c39284b48727 0xe4c17e832b0646) (w 0x424308860f0396 0x18bc64a85410d0e 0x2af42e58567051e 0x9b2084c03d0072)) (q (w 0x64c69580631636 0xe415586870212 0x2bf2084c69b007a 0x1624301819d0d42) (w 0x159c2d581091a46 0x42601e8039157a 0x113470c83ad108d 0x16342c78c5d033a)))) (q (q (q (w 0x8ec11c81cb0c22 0x32542d586210212 0x2af42e58567051e 0x832084c03d0072) (w 0x2af40848873094a 0xf401c85cb0d0e 0x133435c4109964a 0x8ec225885d0932)) (q (w 0x228c2268d4718ba 0x6f455e819d1c32 0x163c6db8157007e 0x9cc6c286430b1a) (w 0x1a1c2d58b250212 0xa3c310803d0072 0x2282084c5cb0ace 0x18ec0724193957a))) (q (q (w 0x1c4c139836481cb 0x4a084c0ab0212 0x199457e41bd8652 0xca65ba8844841b) (w 0x22921c9c71306c9 0x834124444d895e 0x57c01c820d8556 0xf469185890c06)) (q (w 0x40d2230c393164e 0x380a233c58f12a2 0x1c6425485530c8a 0x24a41948938896b) (w 0xca601c829b1d66 0x1adc0de862f1519 0x6f601e80390b96 0x98c1df89e71671))))) (q (q (q (q (w 0x6f442e8299089e 0x8e418285ab0652 0x183c196800d001e 0x18440e580c7096a) (w 0x325401e871908ce 0x12a42e584b31c36 0x118445286870ace 0x3e1c98b27089a)) (q (w 0x2ac0078fdd1149 0x3e05582730212 0x45406d80cf0da5 0x2362055cd510766) (w 0x2a9422e40c794ca 0x2a9452a81099ed6 0x109c2af41bd91ba 0x109e15787688653))) (q (q (w 0x22cc226c3ad1071 0x11861858c3c889f 0x2d82233ce75113d 0x243c42444b5a08a) (w 0x236c13988a4899b 0x42621b810889a3 0x2c9c1558467114d 0x369c0078a3517b2)) (q (w 0x1c6413880390d0e 0x405413985d109a2 0x2c9a233c4d10e32 0x12a455f89b1089e) (w 0x1344138803908ce 0x4052227c2730ba2 0x2362233c4d10e32 0x2c9a084c8d70212)))) (q (q (q (w 0x42425489b1118e 0x42638c8da70072 0x12a42a9cff911b1 0x3dac08488e916f2) (w 0x174438c8da711ae 0x3c233868709a2 0x42622788c3089e 0x29fa227c2ab20c9)) (q (w 0x36c0678729105a 0x113e77e8d09089e 0xdd6474885106e9 0x238446885d1089e) (w 0xe4084800f11ba 0xdd2233c89904ea 0x4242e884670d42 0xdd644c82750072))) (q (q (w 0x3a4233ccd31035 0x12945bc88ca8b13 0x2af446b837511b2 0x42444c82750072) (w 0x10642118e8086eb 0x331c63080388b57 0x424228883d075a 0x12ac5bc88e90d42)) (q (w 0x172e1ba88d511b2 0x33b441e84050a91 0x235c27083550772 0x16ac2eb853a8a93) (w 0x15042e8800f0a92 0x12ac5bc88e90212 0x172c1ba88d511b2 0x16ac0d08cb68a93)))))) (q (q (q (q (q (w 0x19f42248489217e 0xd542a48497092a 0x174434388d90956 0x235a244c37511aa) (w 0xd445278e810636 0xd461cf839d066a 0x81a255c4e11f89 0x406420181a100ae)) (q (w 0x235c18d8e810c5e 0xd441ca83050956 0x122441a88e90b56 0x1744084837511aa) (w 0xc42c482fe840f 0xe3452788d708e2 0xd44103833500b2 0x23a428388630ba2))) (q (q (w 0x16ac0848489106a 0x235a103c37511aa 0x141c46a84b114d2 0x33b42028edc8a93) (w 0x235c2708a4f066a 0x192c29e458991aa 0x9dc03d818d073a 0x1aac1e180f106b2)) (q (w 0x218c00787751b72 0x1a1c85185d10772 0x119e233844511aa 0x152410383b90b12) (w 0x174441a88e90a0e 0x12240848375001e 0x13f42338108840f 0xdd446a84b1040e)))) (q (q (q (w 0x6543ff865888cf 0xd4402b81a1150e 0x14d42d5862f2032 0x1c344748ae708ce) (w 0x3c34390a30962 0x1aec08485410ba2 0x1224239837511aa 0x230c01c4195840e)) (q (w 0x65446b8109157a 0x65448388e6832b 0x20f44ef890e840f 0xdd635788e906a3) (w 0x1c4c1ba85311069 0x239c10388d90212 0x67c58a4375832a 0x14cc243853d1d02))) (q (q (w 0x236444c88350c5a 0x239c83182070e26 0xdd42e88109032a 0x122611388cc88cf) (w 0x14d62448eab1199 0x3a043178af506a1 0x14d647484870a6a 0xa3c33e8aa3093d)) (q (w 0x119c29a862f06b6 0x226413a8f6b06ea 0x81c46c84a511ae 0x1a1c831893311aa) (w 0x4240ca88e70e26 0x2ecc849428f8ba2 0x3a042448b150c62 0x9d47b58375051e))))) (q (q (q (q (w 0x129446b830b1132 0x24cc46a820711b2 0x654473871320c6 0x1744007886311ba) (w 0x81e13981958212 0x216c4ce902b102d 0xa6c276428f9072 0xa3c64a8839121e)) (q (w 0x81c42d81e11166 0x17440ca82710072 0x245a147c2071162 0x228a0c3c925030e) (w 0x12940c94375840e 0x363c103810906ea 0x6541388039051e 0x428c227889e8327))) (q (q (w 0x22ac44d88a71142 0x1a84103800f0d0e 0xe41478193157a 0x3e084819504e2) (w 0x12d2147c2071071 0x6542e8862d20e6 0xa3c0c981010a12 0x3c10388b30212)) (q (w 0x18bc1ad853c801f 0x64e1388ab88213 0x654138844d0071 0x1c4c0ca8b25040e) (w 0x21ac0ca4207801e 0x3e007870d040e 0x6560ec8aeb06d9 0x11a2103c4ff1899)))) (q (q (q (w 0x4a147c443094a 0x76442343758bfe 0x113e222846a889b 0x119e44f830b1141) (w 0x12262a584c10f51 0x228225ac7071815 0x37ec24244ff94d2 0x2e7a20bc421082e)) (q (w 0x3dfc45844218026 0xca60a38328890b 0x108229accbf1071 0x372458044218032) (w 0x16260388b008a93 0x24a22d5c6270dd9 0x13f451b45cb957a 0x235c5f488d91642))) (q (q (w 0x369c2a088d5203a 0x1746139870f0d0a 0x17b42ebc27311a9 0x16a438045d18ba2) (w 0x12a438786850dfe 0x3a9476645a98a5a 0x38cc09b8af119ca 0xcca2ffc46b0db2)) (q (w 0x34146838ddf0c26 0xfe41b3800d00f6 0x19c433985ff0356 0x3c4d8869d0cde) (w 0x1c6425982750bd2 0x17fe2e890e68357 0x80c0dc861f1a75 0x10ac6768a771426))))))) (q (q (q (q (q (q (w 0x189e5c582ea8c3f 0x6ac59382731195 0x175c13a80390ba2 0x9d618284f68357) (w 0x17fa2e8ca25164d 0x17fe5938273118e 0x9cc34e86891e99 0x12cc2f685ff0e2a)) (q (w 0x90422945ed8bae 0x114e2f683788483 0x34dc1cf8447082d 0x355a176c31f05da) (w 0x6ac2eb84530e32 0x105e82a88a48357 0xcf421b8b0f0901 0x22a2229c00f1152))) (q (q (w 0x120644f800f165a 0x175e3fa8ae52011 0x22c22f6c5311cc1 0xa6c30186c30dba) (w 0x170473a845f1486 0x4ec41c45ff81be 0x191e455889b0c77 0x2c1a325ccdf0071)) (q (w 0xecc3ce872d0b0a 0x4043d846878a1a 0x1aae21f88390d37 0x45a34dc43f0d35) (w 0x1d9a35cc07101b6 0x13f404446d397ae 0x14a42ac47159072 0x3fd42af841b1cc2)))) (q (q (q (w 0x138c77d8e4a8f57 0x22ac40b905d1766 0x1ffe2e98dc68f63 0x19a4333857115bd) (w 0xb6441c457181be 0x345c0f19068906b 0xbbc247829e90bb 0x191c44f429f85d6)) (q (w 0x1de43ee81f4891f 0xfd2323c4070a86 0x51404b43f58a1e 0x1b46e48585022a) (w 0x300c458409780e2 0x51625f84d71cc2 0x1b463a86870071 0xdf41c18441060a))) (q (q (w 0x11447ca8543175a 0x4640168584897f 0x12fc04b83810236 0x1e7462d873f0f0e) (w 0x3e543d483b30eee 0x514016c12f08a2 0x226c43883f51166 0xcd42eb809f1156)) (q (w 0x5163ad882c812f 0x25e1ad80971071 0xe425fc2a90269 0x37b2343c0cb19c2) (w 0x19845b488a7097e 0x22cc05881f50f86 0x86c3aa872d0fba 0x150c1d98779186e))))) (q (q (q (q (w 0xdf45e8807100da 0x11ac18284870702 0x22ac44d8687188e 0xcd47ca859710b6) (w 0x110c1af869308e6 0x205c27488b109b2 0xb343b441f5812e 0x32bc06b8f9705a2)) (q (w 0x158418286ce897f 0xf469e8c47114e 0x226425f80391a52 0xecc45987550d5a) (w 0x22c40fa887107ea 0x25c40b84d909d2 0x3e54455889b0886 0x228204bc35f066a))) (q (q (w 0x22ac44d80970c76 0x395204bc3351632 0x1c0c05641f581de 0x22645fe803d15ba) (w 0x7bc01c8ac7013a 0x84c14d84850556 0x306462d8a610e8a 0x18b460788b1183a)) (q (w 0x22cc450835b06be 0x32fc09d85031146 0x103427e88391a26 0x15342a38405080e) (w 0x226c00785d7012e 0x25e1b483351156 0xb42a6840d0239 0x25c4548293102e)))) (q (q (q (w 0x228c43885d7013e 0x4ec45083351322 0x86a04bc89b1156 0xfd4459868f10b6) (w 0x2644451889b1156 0x140c04b88b1066a 0x300c2f6409d89fa 0x1a3c42d81210436)) (q (w 0x22c426b8096897f 0x26444518547097e 0x22ac1fa88b3066a 0xa7a04bc09d1136) (w 0x38543cc85250dca 0x25e04b8838813b 0x33c06d81cf1fe5 0xe4115824b0492))) (q (q (w 0x10c138806504fe 0x1a6a14fc2e50596 0x6cc5f142e58a12 0x3c2c70788a115d2) (w 0x136644f88ab1136 0x1d143b5895d0431 0x140c26c83a50e4e 0xb94451889b0a1a)) (q (w 0x13664548c631156 0x175e454800f115d 0x12cc25687d1115d 0xe1c5dc89be8bdb) (w 0x36821c5c3350716 0xf841a446878ba6 0x1b3e77a80388d37 0xaac078c0f10071)))))) (q (q (q (q (q (w 0x3982381c6bb090a 0x228a39fc77d1afe 0x3fd4730475b9d6e 0x109430047878aba) (w 0x14b40908e610fa3 0x18d46dd86fc90d7 0x2284814848e9187 0x29fc14f82f0891f)) (q (w 0x351c6dc8d250f86 0x13a46a5828f102e 0x226413880390a8e 0x11ac27e87031072) (w 0x129422190a31d3e 0x22ac44d870d091e 0x1a241da800f10b6 0x20e416a8c6e84e3))) (q (q (w 0x9c645882711166 0x29a0c9c4e10325 0x2a9c55c40a79596 0xa7e45088b109c2) (w 0x2e02247c4b113d9 0x170445348c5839a 0x11bc2a183250706 0x1e7421a86c91b92)) (q (w 0x35446eb848319f2 0xcf41e388ab1136 0x15241e048c79982 0x22ac44d83b30f3a) (w 0x101c23b4549878e 0xaac46385491306 0x22a4247889f1982 0x228c4d48d41001e)))) (q (q (q (w 0x11de13888b11622 0x22c4247c4e11e0d 0x9c445184771142 0x11de1558b0884e3) (w 0x43e46bf870d1335 0x1a243be8e610a66 0x14d445945499546 0x9c445884e10a92)) (q (w 0x1c0c4dc45358196 0x42c6a587c28a93 0x228444c8443017a 0x1524459873f0a6a) (w 0x1a2429a88a10886 0x228a138c2711162 0x14d641c80cb1cfa 0x129444c81931141))) (q (q (w 0x64e458853504e2 0x9c61df853113b1 0x64e0c98ad3053d 0x7cc7cb904b0495) (w 0x151a14fc2eb05e2 0x3ffc241453589ae 0x3c45488ab09ca 0x45406d80cf0a6a)) (q (w 0x2c4428481011a26 0x22c40c988a31072 0x1554296875a8a93 0x244498473f8e22) (w 0x35c7cb475b92e6 0x2bf40e78f788efb 0x231e153821f05e2 0xe215fc2bf0071))))) (q (q (q (q (w 0x97401c416982d2 0x3d611f80f484bb 0xe207bc23f01ed 0x3ac01c40ed81da) (w 0x95e12b803881d7 0xe2079c0f30071 0x5bc01c425984b2 0x8ce119803882df)) (q (w 0xe211ac2350071 0x5c401c42b98572 0x5d60ba803882e3 0x9f20bbc1770071) (w 0x8fc13b427d847e 0x9e611f827884ef 0x5f20bcc23f02f1 0x96c01c417d847e))) (q (q (w 0xb0e161803884b7 0xe2466cac90071 0x31d401c49079482 0x25465fe80389267) (w 0xe24adc9b70071 0x27ec01c49899a52 0x26d668180389353 0xe24dbcbef0071)) (q (w 0x8fc6ee49bb9a4e 0x275e6f880389383 0xe24eccc8f0071 0x334401c49db9d1a) (w 0x278e666803893bf 0xe24f3c23f1f11 0x8fc54849fb9ed2 0x39e0738038941b)))) (q (q (q (w 0xe2509cc870071 0x8fc0c84a15a03e 0x28d611f8af88323 0xe2143c23f050d) (w 0x273401c43118622 0x285e50b8038939b 0x82a51bc23f1ae5 0x8fc4fe420b847e)) (q (w 0x1dfe3bf803893fb 0xe209cc23f0271 0xc3c01c4a3f9a7a 0x290611f8f76861f) (w 0x2bc2527c23f1f09 0xf401c4a55847e 0x24e11f8092807b 0x61a2a8c5510071))) (q (q (w 0x166c01c4187847e 0x6f611f81bc8b37 0x306a01cc1a90071 0x2b620d4c3131422) (w 0x24ba11fc029004e 0x93a189c935001e 0x1652508c0e31fc2 0x2976307865f07ae)) (q (w 0x19dc33e888b0a79 0x14cc67f8639140a 0x2c5473f435b86b6 0x113442246398b66) (w 0xc4c0ec893e889b 0x53e347814e8627 0x1a0e35a82350d05 0x97235ac4a71969)))))))) (q (q (q (q (q (q (w 0x38aa15cc2350572 0x328a445c4a10886 0xa842134a618d1e 0x29962518d54884f) (w 0x2222539cd55211d 0x128c4ca4a778a52 0x14b42fc4a838886 0x2a364878852950f)) (q (w 0x36ac41d4a9192fa 0x129c4f0483b8036 0x129c6a54a938886 0x428477c4a958886) (w 0xb544c3890f09fa 0x2e8442782fc9533 0x1f5454c87cf0e2e 0x1a5c54a8841150e))) (q (q (w 0x20ec2538443193e 0x2cf400e483b9526 0x3d424e84970036 0x129c3378d4b0416) (w 0x9ea427ca930886 0x129c1ab8e3f1226 0xb6c0f2849a9227 0x129c4e8856d021a)) (q (w 0xf1429384d283cb 0x43417e849d038e 0x620e3c1e50cde 0xd5c253849d16ce) (w 0x124c41d89128adb 0x352c23481c70ada 0x110c25381e50d12 0x376a0e3ca931076)))) (q (q (q (w 0x127400e8527109e 0x129c00a877f017a 0x9e20e3c1c71526 0x71c367883b0d12) (w 0x110c0e380e903ca 0x129c2358a931076 0x1a8474d41c78886 0x3b4c0828e7883cb)) (q (w 0x7540aa44939366 0x1acc29886fa82ab 0x368c5d0456d8d1e 0x7fe0e381ff1c6e) (w 0x1dfe3918e530f39 0x28121b6c1d906d9 0x259a41dc3550bb6 0x1632427c30b18be))) (q (q (w 0x244e18e860f0bbe 0x18224e8c1e902f1 0xaac3648afd07a6 0x2a4e6278744950f) (w 0x16524e2c9c52075 0x251a54ac5e502e2 0x2a6614d82ab0dba 0x11dc15584571bf1)) (q (w 0x2ebc771445789c2 0x209453889469537 0x2a868528826953b 0x19f4223907901e9) (w 0x177c18f846908e2 0x1ec6d680189547 0x11144e083011226 0x11a44908db90cfa))))) (q (q (q (q (w 0x2a8c2ef831f2102 0xc0420c86f29243 0x420422384211382 0x1e02379c5df063e) (w 0x11a23c0c0190832 0x248418790810602 0x108c2f7430f863e 0x19f44ad47818f02)) (q (w 0x1e04187495b942a 0x177c490895b063e 0xc3c2228d34861f 0x1e060788e1c861f) (w 0x387406584f71161 0x24862ef831f088a 0x39fc51489d10b19 0x177c18f89211986))) (q (q (w 0x192a490c4190846 0x6400e8f4f0602 0x192e20c84231986 0x192c68d80f11a1d) (w 0xc7c840854d1242 0xc3c2518295080a 0x192e4d584f6852b 0x256e18f89218bbe)) (q (w 0x192a4d5c29502e2 0x2c0c37d464b863e 0x2704713854a9383 0x165433b86450c9e) (w 0x177c4d58fe51452 0xc3c251831f080a 0x2a541b8858c8c8b 0x177c18f860d1e62)))) (q (q (q (w 0xdc4537894686e3 0x191414a84050a96 0x108214ac30f0946 0x25521b8c447088a) (w 0xdc414a88bd12b6 0x12b425184230832 0xdc414a87af061e 0xc3c25684230832)) (q (w 0x19163c088268843 0x10641b882951149 0x108418784ad0846 0x22f44908954852b) (w 0xc3c256831f0946 0xe41098a8e8833 0x1fac03d839900ca 0xc7c70e89db01d6))) (q (q (w 0xa5418784ad0bbe 0x12b425188bd12aa 0x10643228419061e 0x5c201cc30f095a) (w 0x28a448982890de6 0x177c01c867d088a 0x15c02a826c8073 0xe445240578732)) (q (w 0xaea01cc30f095a 0x5d42ca406380c6 0x19c464d42bb8c22 0x108622286f28833) (w 0xda4222c2e51079 0x236404888e711c2 0x191601c830f0946 0x193e67286330831)))))) (q (q (q (q (w 0x12c418f8f6504f9 0x18c02b46f3861e 0x84402f839880af 0x18d410e818300f6) (w 0x8e451481cb02f2 0x177c18f80570cfe 0x1bcc5038691052a 0x9b2108c6452102)) (q (w 0x69c0cd83990f66 0xa542ef831f02f2 0x42043798a070d22 0x128c1088f990c8a) (w 0x193c1b341a7861e 0xe640d0827c8c9f 0x28a433f826d0c9e 0xc7c1088f99034e))) (q (q (w 0xc3c25884a30bbe 0x1bcc5038691052a 0xe620d0c6452102 0xec0188a290c9e) (w 0x177c18f81a1001a 0x281c14a830f0946 0x68632290810de6 0x1bcc0d0856701c9)) (q (w 0x118c32285df2102 0x2bcc12640e5861e 0x434454e83350343 0x128c065829501d2) (w 0x674306815f061e 0x163401c845101ca 0x69e2ef8a29063e 0x42040d382ff21a1)))) (q (q (q (w 0xec18f80cb052a 0x251a0d3c5df1452 0xe6419a81a10c96 0x18440bc81a700f6) (w 0x57c01d819d0c1a 0xc7c2288a290b1a 0x32c01c82950bbe 0xc3c25180e508c6)) (q (w 0x15c1658e928343 0x2a744a380e90fc2 0x19c432282950bbe 0x6744f8803b0cfe) (w 0x128c072803908a2 0x160c18f815f061e 0x224c0bc41a78342 0x188416580f9025a))) (q (w 0x141c37386eb134a 0x177c1268665034e 0x6840658645052a 0x3940ce803b02be) (w 0xbcc03908a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,66527433515093),(7,2040039),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,32987295203333),(22,160901558228685555971120176678317901381423385385623568),(27,1139537164662710374),(28,1031441426146074720),(30,127008962437172),(32,59243416400319521383055493),(34,32040334685965505014628383),(40,3911029531088892821543),(43,4990047229548098434626918186107015),(46,123703179010133),(49,9076694405056833142919),(60,8560262138234951311495),(64,631425288912419899384035377314),(65,92367500337239),(66,57181517684783),(67,68726725247029),(68,51682885550111),(69,117571947135697304458575916),(72,139102516093015),(73,9445872503453977477173),(74,3837386691975651647561),(75,896308691803578441),(76,8412688192243150454984),(78,83069744660916154656765246491406524624044228344004637),(80,257522056684579659256925945876),(81,980486293956976729561779175490),(82,609138438975003871660595593416),(83,563000536660934685),(85,2150175605558739445823429243478038),(87,7563957791726800871560),(89,8523726907),(90,2048733841840828639861489692385284),(91,77077322990138862961893481),(92,1040457423105220809),(95,69823399142073764716929186),(96,609134811717862121814629720211),(99,14362787863),(100,7748474768760792842387),(102,20106723626711015559700079660293570564),(105,14647097636781151133702),(106,69827377619015),(112,46733808017437),(114,77077470568595600410878005),(115,6715285952850892849180),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,702643465285042229),(123,954845044417790005),(130,68725852823612),(132,1044962121573064870),(135,900809544128471145),(142,20771337627079958997007374020858363935),(144,140204712845519),(147,631415616657173125778357067908),(149,609133602644441471966394261512),(150,1071984268623061157),(152,40878588658345833780018002468898635924),(153,77078245372370848803291298),(154,25994598643619853163020308),(156,76168673036345256067563573),(157,3911146639524423548959),(158,802216581217963555740656402436),(160,2454443940890866511439390778441772),(161,262468980880201815603684622340),(162,14905541237436584550460),(166,32040223829836485148057604),(167,1148557008301645986),(168,1139536058171293783),(169,53332018831433),(170,468429893160804397),(174,140200551669881),(178,1315079681447600132),(179,1315106069726666756),(180,95119098552372),(181,126457260597391),(183,92919806599220),(184,125905424130100),(186,125905692565556),(187,125905155432500),(188,69218862391227165331890229),(189,69827377635407),(190,1026915284114505781),(192,161631296610310),(195,8523359642333554999349),(199,9335160511064878801074),(200,139103723774005),(201,1135044009724805217),(202,53332153114677),(203,1040457422434017446),(204,9408852906269715611783),(206,139649050722388),(208,69219342060636068517978165),(212,454910295165534213),(213,136904298537032),(217,2150158271677774314972788484948017),(218,127008962314292),(219,38085074311363110877102110),(222,68916151235377859568246837),(223,9408879932815751585954),(226,8302034751047320445073),(227,123709488275657),(228,631423777164358608555522703423),(229,102266259734690),(236,16979255381),(239,4612231004015917965384),(240,9408979015856448528546),(241,127008962699471),(242,2576175535806227546357594954498079),(245,139649252040791),(250,959359090143961222),(252,468430990793498671),(254,144297005627753963531376739884114643533828),(255,1139534415213011132),(256,1463717712080592900),(258,136904567431383),(259,53332421566486),(261,702644564997996597),(262,68726724927524),(263,5704736821),(267,217711691661358),(269,1148557009710989474),(271,892973),(272,37782510945688110338949180),(274,1769950940997263366),(280,9445881505702342918306),(281,12282388532),(282,12550823988),(283,9335079439123485098071),(286,9335124485567065891024),(287,382835106726879237),(288,302086991699690587105714937893),(296,92365487071323),(297,4899266567),(298,1134999473597825086),(299,12684795956),(300,11074183220),(301,103914923008052),(302,846774597487591476),(303,54981420294173),(304,9224480046622017249431),(308,1139537163924217958),(309,105014636109975),(311,12282306612),(312,77078097834465200302645448),(314,8560320643240007475220),(315,12215189557),(316,16644489269),(318,16644374581),(319,7932955736241568268423),(320,135805122830438),(321,1148557008704037033),(322,32988905766917),(323,860291444220592181),(324,8449626716386238996613),(325,1126035161202991267),(327,136903627808964),(329,4612122917074501124125),(330,1031441426683601017),(331,9445881518899099820187),(335,262470492037476332793326116884),(342,1035953266741813278),(347,38387896246746154290192452),(348,842263300809064500),(349,1044961020786090036),(351,103915459944500),(352,756672915240050772),(353,139100905775156),(355,8781505959233355628593),(356,136904298913961),(363,69825297080351),(365,9076811514592278274198),(367,876630),(369,8560329707622524969126),(370,4612163453320042184735),(371,14462715784781162397702),(374,574473397533597112873734389896),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(388,68723033800733),(391,125908578640073),(392,564565040593572282941035487284),(393,9335088446873300566118),(394,11953981098307493601284),(395,11953940561512800755716),(396,11953940565911115702276),(404,9445746394416463192209),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(415,138552827437180),(418,1153045214162247887),(420,12027664488512367419398),(421,12027736546106405347334),(422,12027736550504854511622),(423,1153060606586118175),(424,1153060609606467711),(429,9408884439713444389047),(430,468430991934496847),(432,963883583378350214),(433,1035941177416278150),(434,1153060609539743912),(435,1035945575865442438),(437,544994385696727110),(438,8322211925),(440,117112150016204),(442,8043753310768690528389),(444,16711491636),(447,56631157776391),(452,7859258841836291661972),(453,584368454407826572095412559973),(457,139104932896936),(459,9261292464478787043528),(465,14563614787),(466,57181517430831),(467,414377898989232148),(470,69827377405983),(472,1148522920622260345),(473,15053020595190753755202),(475,923326993851793540),(477,468427692728459272),(478,932334193106534532),(480,1842020080779714564),(481,986377388634980484),(482,119860593524899),(492,1044961022799651021),(495,71939609667245170526445737),(501,436900847076106313),(502,38387453479846891496267846),(504,7933005284632488460420),(505,262469584900317702059257380868),(506,572015433302425631),(507,9371914363979785339006),(510,140204712960225),(511,572010485164662857),(519,32039928803546089866297350),(521,4612154448320548937801),(523,9187523502579437781088),(524,1148548762098712766),(526,118761551708229),(528,69218862436284605572087861),(531,1842040974185308206),(532,8302034751047790207121),(534,68726724976693),(537,222855202075917003446466691076),(543,6308945939),(544,468429891483254789),(546,6715177851064324644936),(550,139102583947294),(551,120411020501140),(553,1121488672031154249),(555,8560320643241886785589),(560,77380586976267456502898741),(563,954873083440439365),(571,68725651185684),(572,1026930677142986857),(573,544994935452770372),(576,9187379361000331075615),(578,138549740666941),(580,20605184110272661353157096541172285468),(583,756673463385251925),(584,1153061707440578720),(585,21104029996758301994582019126065594396),(587,999917878962077846),(590,1013428127551529110),(597,563003285574426692),(602,9408979025203304317090),(603,2211045120614873819911350741155844),(604,6198808639033460621341),(607,140204712845480),(611,9408852905719624179910),(613,1148541614467752086),(614,123153825923132),(615,71335183677961896652873934),(616,16711942240),(620,2564814392174846054756264560007532690278809631),(622,2555838656236901012812690897838146),(627,1107986124787589149),(630,140754468757692),(634,12839492374438441811996),(635,8560320682276428357652),(637,558512880086581315),(639,954855488368681054),(649,563000534983155748),(655,68727664648261),(657,9408852910117939150934),(658,2555846082063747991168796903096350),(666,68725987065947),(667,17114833069),(668,139653010940118),(670,1071984270166769830),(676,138555176583265),(679,2535563672762438451610998977085456),(680,9298118361792853803060),(681,14362787860),(683,32038969473756370651242500),(686,9445746394417134690464),(690,1121518367436087458),(692,15436906723),(694,1153061708313092311),(696,55531981676597),(697,20937795367649191050651043086161362988),(698,77380550686333686760734917),(703,140754468438189),(706,1787965338030366724),(707,13503588675189469831246),(708,4899381253),(716,171520758116787438012234728710075478032402),(717,127008962355252),(718,31435871780660139847598089),(723,1639370194458026028),(724,77078208528443739909718206),(725,572008835024666671),(726,3910970979345934680080),(727,1139547059529613432),(730,563007134804648013),(732,468429892288651341),(739,140203236532443),(741,7896161295394677637173),(744,1135044003818602549),(747,11275272294),(748,77380661434337277001351325),(758,1013429226660233303),(759,8560262142083443753095),(760,140754468831293),(763,9445746396066402181280),(764,1148541614937514185),(765,9298113844446847803421),(766,14647012043646870560774),(767,633876078799022704654364999733),(768,1139534415682797776),(772,1639370194458083372),(773,1639378441399271468),(780,1153060609606852813),(782,69825297104947),(783,348491351827648851485557013734021811241161),(787,17047142460),(788,8388976657),(789,1648386740299874350),(796,5192905996973802632397758341185702),(797,6198583443658929414210),(798,118761551593651),(800,1144045712428351662),(802,1031441426146574457),(803,172883715272960446481429991568464832700482),(804,3154370577),(806,109962438246420),(808,1067478469435760772),(809,139099160354837),(832,3984965149814021595209),(833,9408947487359112798260),(835,1148544913673625776),(845,12028209428465325760518),(852,572010484829167636),(853,50779496587267745849729096),(858,70126220946838673564442760),(860,40135731363845),(863,807168341448901064183173947460),(864,563017579627978772),(866,16644776003),(869,3837386691974577856580),(871,1013428127953821748),(872,1751958533391613983),(873,262463237744553761984366157830),(874,9408956492909435781240),(875,9224371949235441213587),(880,38552297649236088443385209427043041416),(881,10883907802547263520774),(887,9482775003198496850098),(896,1153061708313116862),(897,959359089606893629),(906,122606821498950),(910,1751936540138848260),(911,53332622827593),(912,1769950938648330244),(913,1787965337157812228),(914,9076816018191838306482),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,138546988941399),(920,37782953708079374922121269),(921,44534247596041),(922,3252489),(923,3318025),(924,468430992672825423),(925,53332153065545),(926,138552828133500),(927,9408852906269245505556),(928,468430992672219143),(929,25994340227052891329839108),(930,262470492037476332793191841836),(932,901257829137542571259274493972),(933,3350811),(935,3219749),(936,3252517),(938,3350821),(940,3252519),(941,558512881428783188),(942,3350823),(943,1769972931565568044),(944,1787960941393371154),(945,1783483730447679532),(946,309517050082244055185573969926),(947,1819512527466643500),(948,1842030525603495980),(951,143615855595693014157250052100),(952,807170154911494033511581073480),(953,4021840607618468773892),(954,7969952822025367298181),(955,14352044320389790793794),(956,14499618272979467206722),(957,68725651234869),(958,3557138461),(959,2150175606767775954905848417927172),(961,139104932782281),(962,140204712976574),(963,77379554472072916931772576),(964,53332690042959),(965,3252549),(966,3318085),(967,1153045214564425873),(969,3252551),(970,3318087),(972,14942340130748496445506),(973,2150158273189152981948456065581074),(974,14610298737421724516418),(975,125908511531209),(976,140202833805519),(977,544992186539229222),(978,3911164660521278021652),(980,2515281262251981731506388558430236),(981,9445881507353824919712),(982,9408974512256620175567),(984,756690505815466062),(986,20605184107795874617124120365495451668),(987,3318109),(989,954816453692547156),(991,80273342496875),(992,4612163453319907811359),(993,92368775725188),(994,1026900988382969956),(995,900800198816596040),(996,954843394345042004),(997,8276203598841108847657971733774353),(998,77380661308241984993198242),(999,1134987379439861884),(1000,1139534415682797773),(1002,1143994578694602878),(1004,50583239565348),(1008,963850593599782998),(1011,100065357119620),(1012,1035908187637710950),(1013,1008886589873487968),(1014,8301998720048258031644),(1016,544996034964398118),(1017,657604719426961424),(1019,68010121097625910757654649),(1022,9445872496856035664072),(1023,1071983719337238694),(1027,68010010372119423368839300),(1028,468426593351049284),(1033,544992186538844167),(1034,80273342496820),(1036,4686036000755170132021),(1039,54429382639636),(1046,1819524075560099884),(1050,92367500075055),(1053,8781690628810659520681),(1056,80273342496798),(1063,37782769240634789804351524),(1064,12818817077),(1068,1148544913740587177),(1070,7933032306780410945641),(1071,127007083225174),(1072,8523368657785120546951),(1074,2472124941596589654032),(1075,14942191498763364876294),(1076,2535563673064706745951360481869868),(1077,77078356066363684343701672),(1078,15053034108739421585474),(1080,53331616145439),(1082,544994935452770340),(1083,10810246937490305335305),(1084,68726255427661),(1086,77078171553884201188122744),(1087,9408979023552627589282),(1088,563007134804353069),(1089,1013427027905683604),(1090,1139538264174731440),(1091,88860106493802451235618822),(1092,1148541614937055377),(1093,8449622215536330580174),(1095,1148555359436914878),(1099,8486515701484524347494),(1102,631423777164660360175984369734),(1110,490925348289355796),(1114,572025875709927444),(1115,1010191112170186327141122588703),(1116,3837377668281373466660),(1117,954848891298914397),(1118,1139533865389334624),(1119,1139536064412590180),(1120,2576175538225075449395465035399212),(1121,77380661420849021664755887),(1122,77380661402821425928355885),(1123,8389042221),(1124,17614238573113873849913672600012554271),(1125,139650191564853),(1126,851275997957562420),(1127,12214853692),(1129,2150098844208105591415719610859524),(1137,180759194819677270513513791497),(1142,1117012568181407864),(1144,3557163037),(1146,8560262140434176311432),(1148,8560329705973257527465),(1150,1139534415682314385),(1152,9445804950009323200717),(1153,46734143561745),(1154,2576121063724932449364843182899244),(1155,1139514621251829812),(1157,1116972980930379896),(1159,8523317279),(1161,125909249663177),(1177,968391031027638324),(1185,554003234286264358),(1192,9150431829659867054132),(1198,68725986926609),(1202,262470492037476332792856092678),(1203,3837377681477190885412),(1208,17614238560735380151424580822768017425),(1210,17614238560733868883469583248890314756),(1212,53332018634781),(1216,463922444504809545),(1217,463924093772251215),(1218,5704687638),(1219,69827377741886),(1220,959359089606967348),(1221,563009333223923780),(1222,69825297276990),(1223,122607761023046),(1224,53332152991775),(1225,46733271195701),(1226,9408812373322977894601),(1227,68725987065933),(1228,1071984270166614182),(1229,1153061708313116883),(1230,69822545387549),(1231,140204712419449),(1232,76473782489606573597958276),(1233,4899127313),(1235,9076811516241478590614),(1236,1153060609606262836),(1238,139102583545977),(1239,9408839395470833500310),(1240,1139547610493419735),(1241,69827377725500),(1242,15301640244),(1243,968391031363182644),(1244,11275329596),(1245,756691059061342260),(1246,140204713124076),(1247,495453140528439366),(1249,9445872495206566756540),(1250,1416263395516112257508691222076352946025889822),(1251,10847153946334090280966),(1252,8412417925680926089244),(1253,468430992874152015),(1254,140754468429876),(1255,64987179143083960426365063),(1257,50583239294995),(1258,1139538264443338948),(1259,64383048432322898945949748),(1260,1153060607525888052),(1262,314467601055266502029913276420),(1263,1139548159778988084),(1264,972894631594926281),(1265,9335065901383682261044),(1266,69827377872958),(1267,1008859098793811989),(1268,140204712927420),(1269,8486529217774857560160),(1270,972894631259349140),(1271,1564720),(1273,140754468774076),(1274,8560262144832491298952),(1275,118761685950612),(1276,9408884439714115485872),(1277,9445881522747390451764),(1278,8302003224197641420853),(1279,626467785877943291241995747504),(1280,140754468577468),(1281,7969952819276588228755),(1282,8781695141206178586793),(1283,1148522920622260386),(1284,140754468438125),(1285,69825498669118),(1286,85767611654165),(1287,1139532766213980314),(1288,46733271146501),(1289,76472970819325192528101428),(1290,8560320698774203703348),(1291,1153060604506030132),(1292,77076917062680704036683939),(1293,69825498578975),(1294,74357498235995219993215048),(1295,29140413816852),(1296,819740900598718549),(1297,127558718431395),(1298,69827377725493),(1299,12214853695),(1300,8560320698775009566884),(1301,139654889177175),(1302,486445391383535689),(1303,68725651447861),(1304,38388006936220543708807228),(1305,274854729019115366590001463342),(1306,5192923330550654524247300904239157),(1307,75264081897717704300724277),(1308,8523218975),(1309,9445881522749001547998),(1310,68725584339004),(1311,9408965501757622247476),(1312,65289853518007069492412469),(1313,3984965150914137202761),(1314,262473514794756239832910438404),(1315,17114833127),(1316,103912238432364),(1317,572010484829143110),(1318,454914145604223049),(1319,1134975281522974741),(1320,9335097462319832735945),(1321,1139514621251829917),(1322,85771907293237),(1323,3984965149814021595204),(1324,130300517498972),(1325,9224412492627606724791),(1326,9445777926760680521892),(1327,69827377856604),(1328,9408839394920943370390),(1329,1148557008301646014),(1330,968391031363182725),(1331,90713266470932),(1332,68725987065941),(1333,1148555905367113890),(1334,454914145604149268),(1336,68725986730013),(1337,614083549339026091572433305720),(1338,314470321470415540720478142508),(1339,1148541614735728785),(1340,1153052362061512877),(1341,1153058409375523029),(1342,118761551200325),(1343,8389115957),(1344,972895731307806868),(1345,1148536116775346377),(1346,1237000),(1347,13429792702690895503404),(1348,8389042224),(1349,9445854497301805670601),(1350,136347965653052),(1351,8389001245),(1352,139654620708924),(1353,21103969149529793086522174809884180524),(1355,17046528094),(1356,9445795932904865898549),(1357,2150185507567564412954014323359748),(1358,9298122869238288531509),(1359,70126147164337935236169813),(1360,1008892084880842760),(1362,1026930678417760325),(1365,1062977067220328529),(1366,53332622876701),(1367,81919790981188),(1368,89618654216292),(1370,1548336),(1371,68726724927508),(1373,69827377741855),(1374,68725986992181),(1375,1148554809748234455),(1376,1139480532833984596),(1377,563009333223923732),(1378,572025877857533981),(1382,563000536661000252),(1383,50583239688245),(1384,454914145604149301),(1385,136903627808916),(1386,12819284141),(1387,1122324),(1388,382843355278901268),(1389,92367500353631),(1392,1842000837849948164),(1393,468430992672694351),(1394,92368641007625),(1396,68725986992205),(1398,70126220757660545743331415),(1403,15503581351),(1405,9076811516241478590662),(1406,68727664902197),(1407,8560320698775009263749),(1410,100062068465751),(1413,98410317651988),(1414,68725315903517),(1415,11275001879),(1416,16711483444),(1417,123616465476733269268643844),(1418,1153052362061488304),(1421,1564732),(1422,117112082825237),(1423,7859258839078183280690),(1425,9224480046622218576019),(1427,16913473660),(1428,16711606324),(1429,8389484597),(1430,572013783363952671),(1431,4058752127208035762198),(1432,1035953269560516713),(1434,4161249325),(1435,17047216301),(1437,14362534021),(1440,972895730301067411),(1441,9150553435095270719608),(1443,116554071703575),(1446,3837386689776091471910),(1447,68727664525357),(1448,9445746394416463552672),(1450,463922444504735766),(1452,140204712960188),(1453,572025877991768095),(1454,16912310325),(1458,127558852305022),(1460,1031442526463230085),(1462,1148541614937538768),(1463,117108928127038),(1464,68725181653069),(1465,4686036001855420047430),(1466,69827377684511),(1467,8523409190730717003911),(1470,3984965149812410785837),(1471,138550680191037),(1472,77380661402821425928437922),(1473,69825498636367),(1474,77380661434359819607163062),(1475,14647138180724011745284),(1476,9445777913566272553133),(1478,9371972920119112179817),(1479,1026930674324283422),(1480,1026930678418055273),(1481,8412670170691841892436),(1484,9150490364358582894712),(1486,9298185943824139755625),(1488,123709488275652),(1489,123314344747336099095494722),(1491,10133602312),(1492,131400163344446),(1493,968391031363502228),(1494,802216581217963559589350285382),(1496,454914145604149277),(1498,382843355748802580),(1499,4685972948162437439538),(1501,53332488708127),(1502,5192928283521803164900275335512086),(1503,572018182081609791),(1505,53332421550148),(1506,69825498669085),(1507,69825498669141),(1509,53332421550111),(1510,5704507411),(1512,468427692862677060),(1513,1035937873579024485),(1514,1787969188669866002),(1516,139102583947432),(1518,981897982156251301),(1520,1116962534630105183),(1521,68725986992208),(1523,118761551708181),(1526,118211795820692),(1528,9408902454662783434928),(1530,69827176046639),(1531,468430992873848879),(1532,69825296998447),(1533,1220616),(1535,37480722203628425615786028),(1536,1148539965468287123),(1537,17114833101),(1539,262470492148165809933201719312),(1540,1040453574143418569),(1541,9445881522749001416866),(1542,9076798001594171465878),(1544,140202833797321),(1545,468430990793400358),(1546,9298127387684947132540),(1547,2150158270771006118236879765995536),(1548,8389361709),(1550,8389361723),(1551,4026900497),(1552,139103590490275),(1555,906210194384796718875747663942),(1556,1148538315999994054),(1557,1639378441399312433),(1559,486445941273698372),(1560,980486898419940586668629180445),(1562,468429892825489444),(1566,77380586976267456502857781),(1567,8523595835),(1568,1071983720276877513),(1569,1148544913740849353),(1570,468430992873545735),(1571,118211795779732),(1572,8560194582591139094664),(1575,69827176439887),(1577,8523849787),(1578,32947065962173524326260744),(1579,37782953708079925550268453),(1580,4612172464368527114300),(1581,309517049676330112222436392991),(1582,108312969494662),(1585,8389091359),(1586,468427692459982865),(1588,1148557009174143191),(1589,9076811514592278274183),(1590,1040449725718405270),(1591,572025878662856735),(1593,3837377684776531107913),(1595,1148541614467293329),(1596,9408947493956987895931),(1597,69825095983126),(1598,55531511914501),(1600,1148557009711014095),(1601,17114833084),(1602,8043748802220925706402),(1604,269902968788186869195566759980),(1605,4095636594410358423596),(1606,76471494859125663271723153),(1608,122608969900183),(1609,8523218991),(1610,1044962122311065775),(1612,9408879931166014644392),(1614,614085362838499057492575682680),(1615,7969961829224622252167),(1616,1153060606586691772),(1618,2576128491365168170659189658861612),(1620,9335115446478148223133),(1622,110621398427152135985020977),(1623,4161183773),(1624,999917878961684551),(1625,68916741670855888527229060),(1629,92365487071319),(1630,5839044627),(1631,69825498677279),(1632,56630687899667),(1634,4058752127208774099017),(1636,122408425186410819356295234),(1637,119688342092277903713206338),(1639,1148554809748152533),(1641,68725987065885),(1643,441403896880578610),(1644,1153047412447191216),(1645,70126220933327874010955926),(1646,1135007168165814357),(1649,53332622778385),(1650,1035950524204638342),(1651,574473094970082794893887996036),(1653,4464566976134219612168),(1655,1139547611432919241),(1656,9335034403677772824780),(1657,1035953272043544681),(1658,8191327264457543311495),(1659,9445872500154771898583),(1661,140754603188429),(1662,69826371133471),(1663,9408884439714182652111),(1664,140204444549336),(1666,139105000063201),(1667,140754468946149),(1668,5839069191),(1670,9445777926760882086064),(1672,1067410293070250052),(1673,53332488675359),(1674,4990042280206309504225034221305990),(1675,1035937876733272169),(1679,53332153073695),(1680,129757876101284),(1682,9076770979996407218326),(1686,37480722203628425615786021),(1687,76473819401112416920371362),(1688,2150168177918503742550628840783876),(1689,3837377684775725768740),(1692,123709488275604),(1693,9445795942809799827632),(1695,53332488708183),(1696,68725987041367),(1697,1315106070867517444),(1698,5704802357),(1699,7932987261437885997188),(1700,69827377520690),(1701,118761551708293),(1702,68725986992195),(1703,3557007382),(1705,1153045214564901065),(1706,972894630990553221),(1707,1153045214564884681),(1708,161631296610313),(1709,1031444175731146949),(1710,8707908163812835532964),(1711,14227628085),(1712,1108012517094449353),(1714,1153061709118496990),(1715,69825498636355),(1716,76473118420325222116303036),(1717,5839020054),(1718,1153061707440578750),(1719,1148545463832068262),(1723,8449581680390569533588),(1724,1139538264443093156),(1725,3557064723),(1726,2515281262251981731508037960089628),(1727,9076770979996205965462),(1729,140204444418249),(1731,122601385541654),(1732,68723033915428),(1733,9445804950007712161961),(1734,544992186539458567),(1736,9076798002144061571207),(1737,9298194951023394496617),(1738,8560050449808729710601),(1739,136904768757975),(1740,1139538264443338916),(1741,9298194966416557285481),(1742,180229),(1743,2576175536713622981926657091674158),(1747,9445854497302006997205),(1748,968391031967555785),(1749,118211795853513),(1754,1031448024021803156),(1756,118761551274131),(1759,1139534415481462938),(1760,57179504140296),(1761,1148541614736162970),(1764,1787969188669833225),(1767,1035937877672796265),(1768,9445881511201579065520),(1769,4990042282019735149658621567631494),(1771,463918595878494230),(1772,9076622340864584368191),(1775,8560302678878136598664),(1776,139103590686908),(1777,7932955736241568268438),(1778,17114833125),(1780,1139537160501665897),(1781,139653010940109),(1782,88255422209552704338296836),(1785,10847153946333888954374),(1787,15089819494550180372486),(1788,563003285440069692),(1791,51682885648415),(1794,1148538315932745878),(1795,8523538463),(1797,8389115933),(1799,1031442526463664276),(1800,563003284634443793),(1802,53331481927709),(1803,70126147164364328548991125),(1804,572025879535558743),(1806,1031441426750709908),(1807,9408879935014238273736),(1808,81917173448740),(1809,140204444393673),(1811,139652338819167),(1813,8449590689239293116622),(1814,9408852905719624155286),(1816,69825498677335),(1818,1010196854899879905402200621122),(1819,123709488275589),(1821,14966988897),(1822,954875284611965093),(1826,69826371051551),(1827,6107619359),(1829,3911124121526622322708),(1830,4464566973385440542788),(1831,124808865546388),(1832,5838725128),(1833,6510329933),(1835,1026935627428962436),(1836,1035953270835585129),(1840,119860593524904),(1844,21763099804354644795244548),(1845,3910970977696532979718),(1846,1008926177124515936),(1847,9445872507302469804233),(1848,262470492037476332790507159556),(1849,999917878961954963),(1850,454910296508039221),(1852,2211045119104011747347490360803356),(1854,5838725140),(1858,119687567288493311217205314),(1860,77078245444448234050519202),(1863,69824827506719),(1864,15089756444153316786180),(1866,70126220757662195010773079),(1867,9076870067985376362662),(1868,572017632124198943),(1870,46732801130504),(1871,75264118773201901591314632),(1873,12839492374438441771036),(1877,9445872504002122743953),(1881,46733808074805),(1882,3394583752918373408805),(1884,38387305919408949462474773),(1885,1315079681447600149),(1887,11275329623),(1888,1842030525804879918),(1891,68726725238869),(1895,1035941177416278183),(1896,17047027799),(1897,69827377856572),(1900,9445872502352250314772),(1901,4058752127208505663561),(1904,454910297112125460),(1907,68723436593188),(1908,572024229798355023),(1909,1819482839713095684),(1910,68725584339012),(1911,563005484866117705),(1912,572013783632502857),(1913,32947139744644019507281964),(1915,968374535534575763),(1916,609133602681357510002217107588),(1918,68727664844845),(1919,11275001864),(1921,123156577378391),(1922,8389492795),(1924,17614096561584327188257083266009473030),(1925,1035953269896061033),(1927,4612176961917619044372),(1930,55528894341140),(1931,436900845800972297),(1932,8560302678878136615108),(1934,1139536614907257008),(1935,1564849),(1939,1148544912062988454),(1940,140203236565190),(1942,9408695262138332397718),(1943,119688268305299409180672066),(1944,1139536613296603300),(1945,1783483730783207455),(1946,2028451434957481429006789376000004),(1947,9335083949319912857620),(1948,140203236565158),(1951,10810242428942808555524),(1953,141304224202848),(1954,129757876101316),(1958,139102583947446),(1960,1035947774888738918),(1963,10773348928149528936452),(1964,5838635027),(1965,59848580236854343578206280),(1968,125909249401001),(1969,1044961020786090148),(1971,92367500582999),(1974,11275329599),(1975,10847153946333888954391),(1976,1819512527668027438),(1977,1842018981268070406),(1978,1476534279),(1981,954832948380205109),(1984,633902378433319108630298624204),(1987,468430992873914404),(1992,1153060608063037614),(1993,47832312832029),(1995,3557138452),(2001,69827176136751),(2002,1116958684795887703),(2003,1117015860944035927),(2005,136347965653055),(2006,1116962534965837911),(2007,1116962534630088791),(2009,428359293447726618612752400430),(2010,9076843046387410395302),(2012,139105000005857),(2013,1139536614974103716),(2014,9445872502350774812829),(2016,9261310487120478986302),(2017,47833655009297),(2020,1044962120633180246),(2023,125907840344228),(2024,9408956494009484279928),(2027,31435797993673398306627605),(2031,136347495620628),(2033,100064081977431),(2034,1112516666678870180),(2035,1008876143908749399),(2037,3837386691973973352455),(2038,2535563671855448907461402672087084),(2042,1153045214162165920),(2043,9445795942808457650352),(2045,100061397295157),(2046,1008906380478423093),(2047,262474421489161483201370275844),(2048,139103724937380),(2049,1842008535035191302),(2050,51133398310982),(2051,1148557007630540963),(2052,3837359656632313847816),(2053,495453140528324615),(2054,9445872513895646904477),(2055,657599221734563903),(2056,77379554454049721255460998),(2057,1148553159608279203),(2059,5704491030),(2061,3874271165776117669908),(2066,981897982156275784),(2067,262473816140686350512724017158),(2069,1153060604506030237),(2070,10939785279),(2071,9224371956382669693085),(2072,17114783907),(2073,9408978992213727133853),(2076,139104060399804),(2080,9335174023512558469308),(2081,468429893160837125),(2089,4899110929),(2091,1130507972356915350),(2092,139104060465340),(2093,1139536614974365892),(2094,92369446412309),(2096,129757943210147),(2098,314468810239245950951148912646),(2099,1182081070102560481626322915097160767322308652),(2100,1026930677478531177),(2102,8214690355266556165292224770646037),(2103,1819524075560075308),(2104,959356338948612199),(2106,118761551339653),(2107,1148540514956050595),(2110,139103590449315),(2112,125908377215139),(2117,32989308690452),(2120,123151745474580),(2123,1117002668415320073),(2124,468422194901835797),(2126,12214853719),(2127,436899746759172127),(2128,117108928127037),(2129,1153058410315030729),(2130,3557007368),(2132,657599221734236180),(2133,1121489225746792580),(2134,16711491747),(2135,671116617820700759),(2136,9408978992212720500893),(2137,609133602644441523650286469254),(2139,1112507315259490436),(2141,10939785276),(2144,10939785303),(2145,21441953300487),(2148,5050857322271465647712939344142389),(2149,118761551593494),(2150,7822077086474583842838),(2151,1824004582758588422),(2153,5387052824447534465111),(2154,74961665921339463051051204),(2158,8523427195233286537380),(2160,68725986926665),(2165,8523427206229543993549),(2170,314468810239385581783668662292),(2171,139105000087740),(2175,1237129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c45a88c11c31 0x29c421688331056 0x2f141bf877e834f 0x25fc4b588310a0e) (w 0x32f41f081a712e6 0xe6454e833506ce 0x34010803101de 0x3c242a540218196)) (q (w 0x2f1408d8b831ca6 0x2152018c507087e 0x15c165898d1d1e 0xc441880e90606) (w 0x25fc4b5850706fe 0x32c1b4894712e6 0x8427b867f0ce2 0x3cc42ca86030d8a))) (q (q (w 0x3940d0856702f2 0x128c2ef831f0196 0xe414a830f0962 0x292c45140218c8a) (w 0x33941fd8e89033a 0x340198399066a 0x10840b986111ac2 0x19cc33c843506e2)) (q (w 0x3874514858d1226 0x420422880211c9e 0xc3c25185df063e 0x863228039052a) (w 0x14c201862104a9 0x281c1cc819d0a72 0xc0402b83530596 0x19cc22383710c1a)))) (q (q (q (w 0x28a42c68913142a 0x11447278e1d04de 0xaec14a84ad2102 0x84119831f0bbe) (w 0xc618784a30c8a 0x25fc3488a0700ad 0x251c2a888551c0e 0xa5418784a32102)) (q (w 0x8cc18f85df0576 0x14e01886450042 0x3cc42c6825b20b1 0x842ef831f0c1a) (w 0x96401840e58062 0x334c41941798042 0xb2c5038e27130e 0x3f94514830300ae))) (q (q (w 0x3cc072805302f2 0x8cc01880f101d6 0xe432280210576 0x177c18f9081052a) (w 0x22ba010c30f0946 0xe6472803184de 0xc3c258802111c9 0x15e50386fc80a7)) (q (w 0x12c4010803100a5 0x3e944a24031861e 0x3960658fde80a7 0x244c210828904f9) (w 0xc7c0728e1d1c9e 0xc425884a3128a 0x112018c30f0042 0x1b8c44340459c8e))))) (q (q (q (q (w 0xdb416040e5a016 0x3c2c0108d1681d7 0x3ce0a282ea8043 0x1b1c3318dff1071) (w 0x318c41c414583aa 0x219c0a2876702f3 0xac41758d0903e6 0x10fc44d88ab151e)) (q (w 0x51640b889f01d6 0x41a442e90eb1cc1 0x2f477c41a19a2e 0x31ac2938d4b08d6) (w 0x345c0d0869305b6 0x128422181c710b6 0x12842218be6817b 0x22620d3c0f9022a))) (q (q (w 0x110c24c82118d2e 0x1dba119c1a70942 0x4545fc81d101f6 0x1cc0368a39121e) (w 0x20e416b84410702 0xcd4108849a83a3 0x11a4453830503a2 0x149c69c80cb1c56)) (q (w 0x22cc11984fd0a56 0x128422181a70996 0x2f60e3889f017a 0x22ca0d3c99d102d) (w 0x2f44518e070f42 0x1c446b641d19072 0x228c7b380ea8423 0x10741be4233817a)))) (q (q (q (w 0x171c4548021067a 0x10142128e6106e2 0x228c11988b303a2 0x3f0c3fa4255817a) (w 0x51412cc839028e 0x227c12a855509fa 0x1c443d580bd1146 0x1cfa12ac2331166)) (q (w 0x14a473088830196 0x22cc12a842b0bf2 0x3920e8c1d10466 0x22a4010833d1982) (w 0x1c4438086210c5a 0x51427e8ebf1166 0x2a3c17582cb03e6 0x24444d8817090a))) (q (q (w 0x3ac0e884ad113e 0x3982010c0bd1146 0x2b9453b8147015e 0x3b441088eff00d2) (w 0x744256889f0426 0xb2c01080bd1146 0x8c2072c2eb05e2 0x22a419e88990e2a)) (q (w 0x216c38884911c3e 0x227c12c831102ea 0x7444a884ad0042 0xaac38186990536) (w 0x2f445180eb01ca 0x8605e88a31da2 0xb6404483371465 0x391c5968e450a36)))))) (q (q (q (q (q (w 0x1cec35540bd96b6 0x229407588ab0a0a 0x12c39640e58042 0x120c6ce8e90828b) (w 0x394c26b83b3161e 0x226c455843f0a8e 0x39401088a501d6 0x39601088a51976)) (q (w 0x2292075c3f51071 0x6da0bac02114e2 0x2bf4364886d10e2 0x7cc3b488690556) (w 0x22a4066816683a3 0x92c44780db019e 0x744332869f1b12 0x21a43b184fd0ea2))) (q (q (w 0xb2c459889b1156 0x29fc15582f103e6 0x229a0e8c8a5118e 0x36746bb80b1019a) (w 0x22a407c81f50f86 0x30245328c0d1b22 0x128c221889b1156 0x862119c0e51146)) (q (w 0x152c72981b30816 0x227c11984fd0a6a 0x5e439381d10ed6 0x29fc17881f3118e) (w 0x1a3c1558175102e 0x229444d88ab1166 0x5d607288a30042 0x135c0ea8c531525)))) (q (q (q (w 0x2bf47d182f109ca 0x5e635082ab1366 0x5d20e8c5010a69 0x226c01088a502f2) (w 0x68463241759156 0x26dc499889f060a 0x3944518021114a 0xf468b80968467)) (q (w 0x34085832f093e 0x223a12ac89f0d2e 0x25442b482bf140e 0x9541e18c5d16d2) (w 0x1acc29886d7147e 0x1a6442d83bf0772 0x3c42218021114a 0x95607288a31266))) (q (q (w 0x26c31f8267058d 0x233424f82f1140e 0x254404b829b057e 0xc9c01f90691cc2) (w 0x110c34c885b16d2 0x1a5c0788021114a 0x3944518933113e 0x3940d088a284b3)) (q (w 0x9646a3849e8343 0x24cc34b844310b6 0x68404b80e51146 0x25e44f8021114a) (w 0x7dc07f87f10699 0x1e4c3b4811903e2 0xecc45383731102 0x135c0168c5b0f3a))))) (q (q (q (q (w 0x151c729854b1ab6 0x21c404b84fd0a66 0x24cc12a81a118c6 0x22640ba80e51146) (w 0x229441c83f51166 0x227c455889b0042 0x954119402d813e 0x22640ba802d0fea)) (q (w 0x229441c83f51166 0x26dc455889b0042 0xb60ba80e51146 0x153414983e519a5) (w 0x25e27486c90d46 0x226c0168817090a 0xb635d8021114a 0x228c01684bf1161))) (q (q (w 0x22ac075402d81ca 0x3ae45280e59136 0x8601688b30042 0xb60108ad3115d) (w 0xb40fa81a71311 0x12fc459402d9072 0x33ba016c02d02eb 0x68601088af0d12)) (q (w 0x342a08deb1965 0x110c344802d1b22 0x12944d885dd0dbe 0x69e0d08021115e) (w 0x7d612b813713f9 0x69c45281ff0f0e 0x110c38987fd08d6 0x5401088af094a)))) (q (q (q (w 0xb60ba81a1005a 0x132c2d482651131 0x71c25288b3082e 0x22bc0168193114a) (w 0x216c2b241758042 0x20e20d0c021115e 0x68427e81a79576 0xb60ba802d1162)) (q (w 0x12041c185bd082d 0x1014218833d15ca 0x1c646ab8555113e 0xb4451800f1152) (w 0x8445784af0a82 0x1a1425a41759072 0xd9467782368343 0x22942a4802d1146))) (q (q (w 0x1c4c01088af02ea 0x22942a488990d16 0x5d601088af02ea 0x22ba119c10116a9) (w 0x226212ac0210726 0x95411b8cef0d16 0x84457802d1146 0x205c1948ae484ab)) (q (w 0x179c44f8f930232 0x1a2c6d384af1652 0x14bc2948e611132 0x152445288390202) (w 0x5d401088af04aa 0x228c0f5802d1146 0x1c6412a88b1005a 0x22bc12a8549114a))))))) (q (q (q (q (q (q (w 0xa7484540218042 0x8140c988a4805b 0x64e0d388b082eb 0x37840d3c29b1371) (w 0x64c072c0e5114a 0x379453488b08327 0x8445081931166 0x216c0a78bd883d7)) (q (w 0x16143b1414f8042 0x18a432489a301ba 0x20e43fa864d18c6 0x227c44d88ab1112) (w 0x12e212ac0211142 0x95412bc817090a 0x22c401088a11aa6 0x22820a7c52d029e))) (q (q (w 0x956458802104ae 0x53a12bc3730749 0x7ac452814f8e22 0x22ca12cc1931166) (w 0x9d4759425b829e 0x227a132c2ab01be 0x1a143878a8b1302 0x228c21b805d115e)) (q (w 0x22cc0f588a504b2 0x64e01088a10326 0x285a0f5c63b1149 0x221411e80930406) (w 0x159c2e483d90e2e 0x3d1401f832d03d6 0x216c455860d2002 0x84450889f1136)))) (q (q (q (w 0x13fa01fc1931152 0x9940da40938042 0xfc45880211142 0xfe0c988a90b92) (w 0xdb402e80931149 0x228400788af1146 0x40e473041b58042 0x3ef452981e30c86)) (q (w 0x216c4528aad102e 0x310410480211142 0x173452881b5032e 0x64c4548567007e) (w 0x2e445280931162 0x64c454803f036a 0x1f62049cadb007f 0x2b620c9c0df1e1e))) (q (q (w 0x16342c7830502be 0x3c13d419781be 0xf4007827c836b 0x1e4435f41b5836a) (w 0x22c434f8fb883d7 0x189441a89e50dd2 0x2292101c1b51152 0x5d2049c2030126)) (q (w 0x10341be41758726 0x2cd41754203860e 0xe141a085fc8413 0x11645b88b730876) (w 0x297c2d3860908be 0x35641c1423d8b86 0x29d41f483e50b4a 0x8f427584c11fda))))) (q (q (q (q (w 0x1d7c3b187db0eae 0x170c15082af084e 0x1a847b68b4e847b 0x3bcc1f780b284b3) (w 0x26cc27582591912 0x22c411e8ed3020a 0x5d4457809301ca 0x84450889b1156)) (q (w 0x6d4454803f0ad6 0x19243148fec8127 0x22ac62988390a3a 0x13f40e287f51136) (w 0x13bc40b84e1114a 0x229425380211142 0x24c44f803f09c2 0xeca059c0211142))) (q (q (w 0x28e2072c5150a3a 0x188432c81758426 0xb5445289e50856 0x180c2ef88390a1e) (w 0x227c01f80b314be 0x7c44a140b38126 0x1c5c6a9423d97ea 0x20e428788a504b3)) (q (w 0xfc27e80b31162 0x105a049c093113e 0x216c0d085e30a92 0x2ce459803f09fa) (w 0xe6c1cf83d91909 0x112433e85910066 0xce42d85df0646 0xcc1808cf51131)))) (q (q (q (w 0xfc27e885b0896 0x1a64739827a8067 0x53c26c88a48343 0x1fd41788c1f1162) (w 0x2544020829b0586 0x32c06f806902ee 0x405c08a8119102e 0x24c459803f1072)) (q (w 0x6d401088a10d32 0x125419a80f906d2 0x26bc0d087c30646 0xfc27e80331b22) (w 0xce04988b30d1e 0x24c01980b3115d 0x1ec427187888067 0x10601088a1102e))) (q (q (w 0x22c2059c50d1071 0x22cc5f1814f9bca 0x229404980211142 0x53a0bbc033094e) (w 0x1ac603414f96e2 0x3747b985850232 0x6861d9879d1c96 0x140c0bb8543029e)) (q (w 0xfc44d88ab1072 0x129c45283691166 0xcc01088a10126 0x129c05988a4829f) (w 0xce0a7803f0066 0x9440a7c11d0a49 0x22c4270889b1156 0x2f8a0bbc0211142)))))) (q (q (q (q (q (w 0x22bc2e18177081a 0x11cc01f88b10a92 0x227c04981b51152 0x379401088a10066) (w 0xfc05980931166 0x2294049825a8067 0x17478140338066 0x228401988a3007e)) (q (w 0x114c44f40938042 0x1a143878a8b0167 0x152445288a11146 0xcc5ec8093115e) (w 0x20c45940938042 0xfc01988a30126 0x26ec021840e8067 0x8445088ab0196))) (q (q (w 0x20e31289e4807f 0x24e281850d0239 0x291208ecadb0a89 0x116422d83c901ba) (w 0x117c1e48e4a82ef 0x946557825c836b 0x29a12dcb11115d 0x844508817090a)) (q (w 0x1cc46fc40a78d76 0x9d627082ab010e 0x184c50088c314a5 0xa26730827d8846) (w 0x1522149c62b0ee1 0x2f2c60342958f06 0x3c2c2a685b915c6 0x84450889b1156)))) (q (q (q (w 0xcc45388a90ac6 0x1c2435682888577 0xa26347885b0242 0xaec785895d0125) (w 0x29a427e8c991152 0x22cc1b4803309c2 0x228414a88af07ea 0xa56455889b0042)) (q (w 0x4a431a85370395 0x1124298856d141e 0xa5445887090512 0x22ac41c83f51166) (w 0x3982144c89b10b6 0x14ac41c88b3069e 0x96438b85270a5a 0x39212cc289114a))) (q (q (w 0x21e417586eb084e 0x1a8451c89e503ee 0x226c45580e585aa 0x844508033114e) (w 0x20e445982591162 0xa562968b6c84b3 0x2294253842b04b2 0x32c12e42598512)) (q (w 0xbc40f990268513 0x37c50942bb85d6 0xcc01088a10196 0x7ae3bc81ea8583) (w 0x1b6a163c8771bd9 0x38c0d442d78586 0x398430989bc81c7 0xaf48198b850a62))))) (q (q (q (q (w 0x1c342a481211906 0x320a0d4c68f10b6 0xfaa16cc85b2162 0x5943a687771012) (w 0x117c4b382af0056 0x138413a8df910f2 0x41a45e182d91162 0x226c45581a9115e)) (q (w 0x227c01988a708ce 0x6a601088a104b2 0xecc015824715c1 0x181c4b38bc308be) (w 0x26cc1ff90690c0a 0x152427088af14be 0x119c44d88ab1162 0x228444f8033114e))) (q (q (w 0x12c38e42d98042 0x16e4101874d070a 0xac21d8bff02ca 0x259c52681dd0407) (w 0xb6e5e18a5707fe 0x2ffc3aa8ebb0b01 0x1b6a183c4df1746 0xc3e34f86611a22)) (q (w 0x1d220eec1dd16f9 0xadc3bb83070fa6 0x2f0c35d84df061e 0x117a183c1dd0536) (w 0xb6e35d830705b6 0xada183ceb512cd 0x16042be8bff0cc2 0xadc5ff85788623)))) (q (q (q (w 0x91c22e86630cce 0xb6c18384df0622 0xb6e5e186bb03ba 0x1e4433086470d7d) (w 0x2ffc3bc8a430af2 0x34c3eb431189be 0xdf42bc833b0c16 0xc4415b84070cc2)) (q (w 0x16e408e40d389be 0x34c52b83ff17fe 0x22ac5da88b902c2 0x229c5e184731136) (w 0x34e01088a10066 0xffc22f82031499 0xada08ecbc314ae 0x1aec08e8311061e))) (q (q (w 0x191c0f5411d9786 0x198426f81eb856e 0x2f0c52185790d02 0x4760ed811c8407) (w 0x259c61a866103d5 0x80c08e857d1f0e 0x2f0c16d80d30586 0x11cc44d88ab20d2)) (q (w 0x227c01988a708ce 0xb6435d80211142 0x34e12c81a91166 0x22841618a091485) (w 0x170416c87130042 0x96444f8033114e 0x34c457800f1152 0x228208ec1a91166)))))))) (q (q (q (q (q (q (q (w 0x229c01081eb8bfe 0x3c45487130066 0xb640108467023a 0x96444f8033114e) (w 0x6a445980d3115e 0xf4c1838eb281a7 0x964233889f1142 0x47601988a70042)) (q (w 0x199c3cb8df71dc1 0x290c2bc804b0d7e 0x4742dc837d070a 0x227c23988a11136) (w 0x229c010825908ce 0x9ea08ec3a10066 0x14ac2dd849f04ce 0x285c33c8e610c62))) (q (q (w 0xb0c19a84ed13b2 0x22c472687171352 0x1a4c45788790b72 0x227c450885b001e) (w 0x229c010825908ce 0xf1c06988a50066 0x259c0af89e28353 0x18141e988b1007e)) (q (w 0x119c44f88a108f6 0xcc453802104b2 0x96c1d080d3114a 0xfe08e81a91152) (w 0x229c83485c10bad 0xfc08ec89f0066 0x7ac44f403f84b2 0xcc453802108ce)))) (q (q (q (w 0x34c45287191622 0x433c77541a984b2 0x204c05081eb81ba 0x9c0fe42039f0e) (w 0x28a12dc45d022e 0x5940fe88b10ea2 0x80c12d80dd0582 0x34c452889b1156)) (q (w 0x227c2b186cb007e 0x228408e8f8703b6 0x8412c846708f6 0xcc45381a9115e) (w 0x38c0fe845c8147 0x226c45580a301be 0x84233889f1142 0xcc4538563007e))) (q (q (w 0x33aa051c259023a 0x37b40008027069a 0xecc3bc87550f22 0x6a63338d330872) (w 0x7f61c283e319d5 0x6a40fe80270169 0x199c699857903b6 0x11cc450889b1156)) (q (w 0x229c0108467113e 0x3c457803f0066 0x96408e80a31152 0x119c44d82c68353) (w 0xcc4538ee10056 0x227c01088a1023a 0x3bf405a420384b2 0xac44d82030cc2))))) (q (q (q (q (w 0x22940af89e31162 0x6a477080cb01a6 0x844508033114e 0x3bf205ac259113e) (w 0x1d546f681650cc2 0x3bb405a81fd0766 0x57c01589e31162 0x2294233889b1156)) (q (w 0x3b84065803f01a6 0x22bc01988a70352 0x47405188a9001e 0x96444f80211142) (w 0xd3402789a2816b 0x7f6797854f0f26 0x80e38b82c30db9 0x105439981fd19d5))) (q (q (w 0x1de43c987a70d7e 0x38b20feceed1e5e 0x266c38085bb04d6 0x22cc29687110c5a) (w 0x96e349833501aa 0x5ec3fa8c771165 0x7f412d8e4d0812 0x180c10188b1109e)) (q (w 0x2d42be85810ac2 0x226c45581a908b2 0x119c44f84731142 0x229401988a70042) (w 0x3c457803f01a6 0x96408e80a31152 0x91422a866c807f 0x2ed4566856f0d7a)))) (q (q (q (w 0x22841558c591172 0xcc453802108ce 0x28e01f8259023a 0x28c45887171879) (w 0x8423388a1007e 0x34c4528033114e 0x117a01fc259023a 0x1eb430f40a38d86)) (q (w 0x2d600787190bce 0xee430f85290aa9 0x2d473040d38856 0x14fa05ac0330042) (w 0x2d41da85551b06 0x17b421585e701a6 0x1c640078bd90066 0x84450805d115e))) (q (q (w 0x22ba05ac03f1146 0x84450805d0166 0x2ce05a803f1146 0xdb4059848f1149) (w 0x84450803f1146 0x2284586836c807f 0x2ce01f88170042 0x398430981a70db9)) (q (w 0x3e424e825519ee 0x84450905d022a 0x2cc45184a7007e 0x34e01f8254816b) (w 0x22cc0698cf710d5 0x2cc45184a7016a 0x38406c80a08167 0x227c233811d0143)))))) (q (q (q (q (q (w 0xcc453889b0166 0xfc40b80211142 0x22840208aac8067 0x229401f88170042) (w 0x2b1445940338066 0x1c5c38888b1090a 0xfc40b80211142 0x2ce07580418066)) (q (w 0x22cc38480a71161 0x10445284e30166 0x205c01088a10066 0x149c4764021807e) (w 0xfe16480208067 0x270c36c8ca1072d 0x29e13780208083 0x5ec311851707d9))) (q (q (w 0x2d677e882c8167 0x82069c16d0041 0x8206cc5671ec2 0x129c0e240e18bc2) (w 0x21a443888c881d7 0x5b60c58020823b 0x5ee29681bf0041 0xe141be80250289)) (q (w 0x5162708ac2804b 0x20c20c5ccdd11ad 0x21520d3c8bb0bf6 0x288446b41a98276) (w 0x24e40ec8948837f 0x235c02e88d883fb 0x9cc010425591b6 0x1d0a12dc8d904b3)))) (q (q (q (w 0x1a2c13b4267809e 0xde4010426b8d3a 0x41c001807484e7 0x2524487884684ef) (w 0x196a13dc29b07fa 0x9ec6f042c19752 0xb0e2ea802084f7 0x324a163c5eb0041)) (q (w 0xecc079842717ea 0x1a844ae81d10f32 0x5be0b7802081e7 0x820b4c1690041) (w 0x5c4010418d831a 0xb26255836c82e3 0x8216cc7bb1255 0x362c1d842db8356))) (q (q (w 0x14c41ef8e6d0dea 0x18b441d800f12a6 0xc1e46d85d506b6 0xb2c17582ab04dd) (w 0x18b4183826f8832 0x236c141895510b2 0x2554316826e860f 0x9be46d88590506)) (q (w 0x9bc27e80891091 0x281419a83071276 0x9be31685d511b6 0xa0e37e8f1f1629) (w 0x1ffa137c26f0041 0xfbc64543078c62 0x171413d893c861f 0x197c10e86408623))))) (q (q (q (q (w 0x7cc46943238caa 0xbc402382eb0efa 0x35c154811b022a 0xcee2568d548653) (w 0x124a0c4c1890041 0x261c31286231b3e 0x21121a6c6a10dd2 0x1c5c500434f838e)) (q (w 0x23640488f4c86b7 0xe1609d883c86cb 0xf121cbc5e113a9 0xc8a1e4c5270a56) (w 0xed438b86010a5a 0x210407287d48647 0xf7e17987bf0a5a 0x271453a80d5137d))) (q (q (w 0x1f5435080e518a6 0x3bb41ef8d530e22 0x15e40ed83230f9e 0xbcc3df85eb1f0e) (w 0x10ac2538541060a 0xf6c1e387c50ac6 0x71c3e487e90666 0xbf4239885f1662)) (q (w 0x14b432040d58042 0x1e0c2f385750aaa 0xed406a888d0e32 0x11cc42f81c10666) (w 0x10ac25381c705fa 0x396301858e81ab 0x18a40f2432394be 0x21043f982d503cb)))) (q (q (q (w 0x13ac00f81c518a6 0x30443ea832309de 0xc742ef87cf0792 0x1fa43e480d51842) (w 0xc0c42f81c7094e 0x11cc17e8c5d05e6 0x7168508ed281ab 0xbf419690610c06)) (q (w 0xbf43ea8a2301aa 0xf7e51182fc8793 0x404c6ad815d0421 0xbf434783df065a) (w 0xf7e102890b01aa 0xc0c6cc83c90f9d 0x9943e443c998ba 0x3841ef83c887c7))) (q (q (w 0xbf485090ba8793 0xcc425082950faa 0xf7e06a83c91cae 0x10469c81f51fe9) (w 0x12841ef88910e2e 0x3541e48331065e 0x42b4446404185fa 0x20da06ac091046e)) (q (w 0xf1c17987bf017a 0xc943e380d50f9e 0xbf402087e10636 0x242c0ae8a18817b) (w 0x22540ac815b04b2 0x1f9c02082fd017a 0x3560d68020817b 0xbf402090c10fc1))))))) (q (q (q (q (q (q (w 0x1e8429483c483eb 0x12b405e82fd0bf2 0xf240fa87d48793 0x369a1e4c0bd065e) (w 0xf7e38885dd0d0a 0x8441e290312025 0x22541ef890b02ba 0xbf405e83c903ea)) (q (w 0xcb41b482da817b 0x17444685dd1446 0x1043f080bd0f92 0x2a41ce415d85fa) (w 0x197c1b3855f0452 0x179c1da83db0356 0xccc1b4842b0966 0x3c38c815d0662))) (q (q (w 0x2f43e4805d111a 0x7040dd80410fc2 0x2af4139404185fa 0x19044de80a98f9e) (w 0x1043f581c10caa 0x2f617e800f0bce 0x1fac05e87130151 0xcc421187c90082)) (q (w 0x2a619983db076a 0x36345ff81eb0ec9 0x2f60ed85630e72 0x117c270873917fd) (w 0x30bc0ed80bd01be 0x2cc42b18bc31f0e 0xbcc3df885f0fd2 0x1f1419882fd060a)))) (q (q (q (w 0x2a44858333078e 0x2a63e480410fd6 0x1043f583050591 0x1c9a054c0a90f92) (w 0x2ffc3e98501187e 0xf4c2a640bd8c16 0x21439c80bd079a 0x76c2b182f30f7e)) (q (w 0xc143f4847b1f0e 0x1043f587d50f8a 0x22443f080a9200e 0x2fd4519415d85fa) (w 0x40b417786e91416 0xcbc34f82b7078e 0x1a4c42f828b0f8e 0xbcc3df815d0b2e))) (q (q (w 0x2a480387d5060a 0x224402087eb0fc2 0x3f2423c415d85fa 0x22440ae85bd1bd2) (w 0x3f24598415d85fa 0xe020d5c5bd08f2 0xcd43f980211b2a 0xc1418185b718ca)) (q (w 0x1fac17e815918ba 0x1f1c16181bb8082 0x6ac3f0869310be 0x41429a41c185fa) (w 0x8643b6877903d7 0x7d604290a105e2 0x2a417e82f30f7e 0x30bc3028f8703b6))))) (q (q (q (q (w 0x1f1c63285630d96 0x1fac3e287e9060a 0x41dc24a42298082 0x3cc1c588950d1e) (w 0x1ce417881f50426 0x8a418d84a32142 0x30bc0ed86030c0a 0x7043f485631f0e)) (q (w 0xbcc3df815d0356 0x1043f582fd060a 0x2a43f084430f8a 0x576855802081e7) (w 0xbf407981c1911a 0x7d62f4802081e7 0x74465242299362 0x7463508507189e))) (q (q (w 0x14247238d9d1a61 0x3cb4431428b8202 0xade0ac815b01f2 0x1f1c2b186cb09b9) (w 0x6b42ea85eb0fd2 0xadc103811900d2 0x7cc30281d1112a 0x3164165821303aa)) (q (w 0x1f3c8508b6f05e2 0xc1417987bf0122 0x1f1417e815918ba 0x3cc02087eb0152) (w 0x74617e81c10042 0x17044468e2310dd 0x22545b287e91662 0x218a103c5bd0f8a)))) (q (q (q (w 0x242c59880211d2a 0x7442de820702ba 0x1fac17e80a901e6 0x7143e740a98082) (w 0x180c1818c5d1b32 0x16f405482fd20c2 0x1f24270832281e7 0x1f3c02087eb01e6)) (q (w 0x317405485bd1b32 0x3944c540f38606 0xc1483887c909c2 0x36643e780410fd6) (w 0x15ac558830318ba 0xbf42de80f30152 0xa22072c2fd0382 0x13846fc845f0536))) (q (q (w 0x3ce0ad84e1159e 0x7064488fbb0041 0xbf40548c5d0606 0x317418287c901e6) (w 0x3ce17e80410fd6 0x17240dd86950fcd 0x3cc84087c701ca 0xbf20ddc0a905fa)) (q (w 0x4620e2c0f32142 0x1e743968dc90e82 0x1b2c27284d70766 0x71436386610d9a) (w 0x1fa430180cf01b6 0x3cc84087c70376 0x1043f580e50152 0xbf43df82f3060a)))))) (q (q (q (q (q (w 0x1a5c6ec41bb902a 0x6ec0709060838b 0x6b20ddc2fd0152 0x842f0822715ae) (w 0xc1463287f302b2 0x42043e380e518ba 0x1fac05482fd01e6 0xc0c0e081bb0082)) (q (w 0x10605482fd18ba 0xbbc1658de30fcd 0x3e403481ad0426 0x21ca054c1150236) (w 0x2a406586531756 0x5640ab815b0bd6 0x180c16040a98082 0x1fcc2bc8431044e))) (q (q (w 0x3b8482986630cce 0x40b43e486530616 0x11cc0d58ba10e2e 0x2a44cf87d50f8e) (w 0x396020907d0f8a 0x2f2079c4b71459 0x2743d440bd843e 0x15342a5859f0a02)) (q (w 0x2f42bc837706de 0x21439c8c7301e6 0x6b42ea87e90ac6 0x11c0348071044e) (w 0x414c08a811b0fe6 0x11cc0d5815902ae 0x1f1c07287eb07ea 0x2a44cf87d50f7e)))) (q (q (q (w 0x41f43e282f30042 0x21ca04ec7cf0082 0x2740658653188e 0x223204ec7cf0082) (w 0x8404e80a9a156 0x2744d680a8813b 0x8da04ec7cf0042 0x23b425883790726)) (q (w 0xedc1de83c30122 0x10423487cf013a 0x9aa054c09d0602 0x28dc11b85e70962) (w 0x23b405490ab0e26 0xef402083030122 0x1f3c04e83b70786 0x1c4c0fa8a7a8153))) (q (q (w 0xc0c1cb802081cb 0xddc2a5415b8082 0x2f47b8847b1992 0x158c042873918e6) (w 0x23e43f340bd8b8a 0x1f5405e8f510baa 0x11c15d829b1906 0x1f1408d81150042)) (q (w 0xbcc18187bf02b6 0x242c1db83c305fe 0x1f845d087eb01ca 0xef440a8b1d0152) (w 0x1043e7809d0602 0x40942518468817b 0x10405487e1017a 0xedc1e183bd0602))))) (q (q (q (q (w 0x1efc3d240a9813a 0xc0c020905b0f8a 0x1f3c05487c901be 0x1e647b8829e817b) (w 0x1ce404284df01cb 0x201c3f580bd178e 0x37c17987bf0b7e 0x10482d87c50ae2)) (q (w 0x1e0c48587c90606 0xedc1e180a919e2 0x3d6c3e7809d077a 0xedc1e1902505fe) (w 0x56e3f3809d077a 0xc0426380bd0fd5 0x40940ad87d505fe 0xef41db83c319e2))) (q (q (w 0x2f605487cf013a 0x135439c808501c9 0x158c2df80bd09be 0x310c26387e90fd6) (w 0x242c06f815b0faa 0x409482d87830f8a 0x10417983030f7e 0xf0c678830105fe)) (q (w 0x2741de83b70f9e 0x210205ec0a90f92 0x1f243df82f30276 0x1f12072c0bd0152) (w 0xc0c2e28021072e 0x267409a415b8082 0x11843e241ad8552 0x1c5c02080df1db2)))) (q (q (q (w 0x2a43e480e50fd6 0x2a63e780bd02b6 0xf0c054815d11d9 0x29c04e83bd076e) (w 0x2f61b684fa8153 0x272072c36d0eb5 0x14b4291409d8036 0x6ee134831282b7)) (q (w 0xdd20e0c00f1d3d 0x12b45a841d181de 0x8de3478270840f 0x1f32135c2c51919) (w 0x1a4402b42718e22 0xa262f98ef280af 0x30215bc1c713fd 0x77c1b640c18186))) (q (q (w 0x77e2f98c888187 0x8f215dd08105d9 0x141c75c423d83ee 0xb162df8c268583) (w 0x2ca16dc6a11f45 0x75464440b38686 0x8fe06e823e83ab 0x82176c5631b19)) (q (w 0x173c01042238446 0xc4e2f2802085fb 0x82191c5db0041 0x8740104227844e) (w 0x67e0cf8020843b 0x8203fc07f0041 0x1ec010407780ee 0x68e0d1802080f7))))))))) (q (q (q (q (q (q (q (q (w 0x820c1c1830041 0x5cc0104185830a 0x1f603e802082e7 0x820d2c1a50041) (w 0x17d42cc40218336 0x2a605487e68337 0x2eea196c0e10b19 0x129c78c433189ae)) (q (w 0xd0e0b885908667 0x436138810d1c59 0xbfc34b8afb07c5 0xc0c02080e10686) (w 0x1fac27e87e70152 0x21048078c6f130e 0x3ec6e443758152 0x11bc065811b022a))) (q (q (w 0x151c72984d70f3a 0xda434c84bd10e2 0x432448543798a82 0x10417987bf06f2) (w 0x11b43e443798152 0x3e408a89850196 0x1a3c18083790936 0x104070834305fe)) (q (w 0x2bf21bcc8410606 0xec4118864318f2 0x13f426786030c22 0x1a3c1bc87e70f92) (w 0x1efc1ba87d50f82 0x21041de83c30152 0xc0c02080e10686 0x70407c90cc8717)))) (q (q (q (w 0xef418082ff093e 0xde429d41c18d12 0xe2c48581c109fa 0x15041b483bd0786) (w 0xc0c02080e10686 0x4340698f628383 0xbfc02083750faa 0x7043f580e10602)) (q (w 0x39b43e08342821b 0x1f1c01883330f92 0xc0c3df8841021a 0xedc17f80a90082) (w 0x43607083bd0786 0x2a020e0c16d0b6d 0x1045f187c917f6 0x2a1424f43758152))) (q (q (w 0x13f485b82ff0602 0x1a425187c914d2 0x15342028399072a 0xf0c1998e6d0152) (w 0x1f1c16383b7077a 0x31221bcc04105fe 0xdd21c5c2c700fe 0xe6c1ca8069080a)) (q (w 0xde427087c90946 0x1f1c16383331cda 0xedc17f80a90082 0x592199c3bd0786) (w 0x31f4536875501be 0x13841d9884f03ba 0x171477685b51bf2 0x776070859082cb))))) (q (q (q (q (w 0x3b9c272811d036d 0xbac17881f30a26 0x1efc179817d039a 0xdd60af80a90556) (w 0x1f1c1ba810d21a9 0x55c3f583010082 0x85411681b6821b 0x362417882eb05ca)) (q (w 0xccc1c587e10fe6 0xda4018817d039a 0x57c02087bf021a 0x1b7c3f5815705fe) (w 0x93a086c0a90556 0x199458f4215963a 0x57c2c986030d8e 0x3841a14215842a))) (q (q (w 0x70634a81c08687 0x10405480df09ed 0x6ac199437581c2 0x6ae3e284730b8a) (w 0x18b45b282ff0b61 0x39d217fc7d50606 0x37c1858a2d0146 0x15dc0518eb286f3)) (q (w 0x3b4a051c0df0326 0x1f543508a5f0482 0xc2c3f587c71822 0x28c2bd8579028a) (w 0x37c05481ab0ae2 0x242a0a2c3750f8a 0x5160a2815d82ba 0x5143e48041051d)))) (q (q (q (w 0x90616182fe8327 0x88406784e51ce1 0xbb439c9043204e 0x7ac12087e90ac6) (w 0x6ac17882eb03e6 0x1a3c08681dd0f8a 0x150415581790faa 0xc0c02087bf05e6)) (q (w 0x242c0a287c90152 0x1045d0410d8326 0x5143e4810d0fd6 0x1048578470821b) (w 0x1f820a2c10d0fc2 0x34c20c9c10d2152 0x22433383370826 0x1fcc3c784fd08fe))) (q (q (w 0xbcc0808e471346 0x4343f080a90f7e 0x6ae3e288410b8a 0x55c0ac90dd0fd1) (w 0x85421a83011302 0x12b43e383030082 0x4343f080a90556 0x156c27e81ab028a)) (q (w 0x36c25687c72022 0x242c0c980d7003e 0x55e0a2810d095e 0x51c3f98fc31081) (w 0x10b462a8ee682b3 0x18a43e283f30b8a 0xdc43f9821500e6 0x101420d84250862)))))) (q (q (q (q (q (w 0xc0c02087bf05e6 0x33c06d84ad0f8e 0x242c05482ab0326 0x51408687e1095e) (w 0x776314906e8357 0xf4c416834d1031 0x85615589b31da6 0x85477e832d0f89)) (q (w 0x3b4c30183d320da 0x1c443ea86a11366 0xaac0ac81ab02ae 0xbcc0c980d7003e) (w 0x2a418180410f7e 0x12b43e3854108a2 0x7e08687e1028a 0x1fac08690d30fc1))) (q (q (w 0x21c41454041803e 0x104272884105ca 0x1f8405487bf05e6 0x7e00f87eb021a) (w 0x85c10c84e50f95 0x894391872d0eda 0x7ac81380db019e 0x10653f81f30556)) (q (w 0x1faa054c68d0481 0x4343f0805d032a 0x7e0ae801f0f92 0x29a086cbf50b59) (w 0x8820a2c7e7003e 0x4162a683e5020a 0xbb40428723042d 0x416082854682af)))) (q (q (q (w 0x1f92054c0a90fa9 0x1374162843d1626 0x9a20acccc1067a 0x3520c9c4730322) (w 0x89c0d5c16d0586 0x2e741718d92842b 0x153409c81a6842f 0x4e6202842b12aa)) (q (w 0x100438d8e0517b9 0xc742c586590cbe 0x69e1ce8399094e 0x108c047814b0271) (w 0x3dc0d3842f0856 0x1a6406a80d302e2 0x9fa047c0310e7a 0x88c0e5823913de))) (q (q (w 0x273c0478213043a 0xc439e810b00f6 0x5600680151122 0x2554047c3f510a9) (w 0x1cf467384a701ef 0x1ec0068973121a 0x391442a413986b2 0x188402d8c6d128e)) (q (w 0xd64793897f0a7a 0x42e085833e80b7 0x1ec085805b00cd 0x5b41ac8f2712fe) (w 0xd64793897f0272 0x1cf202dcd9b02da 0x16c018801506ae 0x34c06a40158312))))) (q (q (q (q (w 0xcfc4bf405b8446 0x364c10b8f3906be 0x560c48015173a 0x5143328e211ded) (w 0x3540af81730dd2 0xb2c14882ef0426 0x3ce44bf803d04da 0x72c11c85b30c42)) (q (w 0x1a542b38fb500b6 0x5d406a405b9122 0x16c60a885502e6 0x269a02dcf3912fe) (w 0x293c49b86ed09fa 0x24341fa811b12aa 0x43fc42a82d512e6 0xfec1b0805b00d2))) (q (q (w 0x159c4bf85b30c42 0x85c34a803d1e72 0x46a01ecb9d1b26 0x16e03480a7149e) (w 0xc5a033c66b1e69 0x10ec4e9845d079e 0x1d343a9871d0f1a 0x8fc02380671eae)) (q (w 0x2434033c11b022a 0x24dc05380df06d2 0x42e2b5803d0062 0x20c209cc17d014d) (w 0x2bb427389550676 0x393c2d9414b8d2a 0x1a540a5897f0c5a 0xee0b7803b0642)))) (q (q (q (w 0x4b41c3838f08d1 0x251c515862d1ade 0xec0a28139088e 0x251c0858d9b007a) (w 0xe345fd846c8077 0x28ac2238d6f0722 0x354034807d028a 0x251c0858d9b007a)) (q (w 0x2ad414c403b8076 0xec4535826d018a 0x84c4a386951456 0x88c10e81cb0472) (w 0x2cec13640c59122 0x72c11c86950762 0x52c4bf41399122 0x3143e780a70272))) (q (q (w 0x251c01d821d0446 0xee0858d9b007a 0x31b41cd807d1829 0xec1aa80bf0946) (w 0x42c6cd803d1122 0x31621586b48077 0x25fc4b9890d01ee 0x16c39e87ff0c5a)) (q (w 0x366c01d805b926e 0x3a7201dc03d0216 0x409a01ec8130092 0x7ec01e8e6b053a) (w 0x3de78a87a3137e 0x1d32085c33901e5 0x92c7ab81d70116 0x3d5a045c669103e))))))) (q (q (q (q (q (q (w 0x4e63a78721045e 0x4e43ab808b1be5 0x1c4036820f01ee 0x293c4b9890d0236) (w 0x3de28e87b48117 0x35c15482850651 0x5600a803a8273 0x25cc09c403b82da)) (q (w 0x274c394414b921a 0x38432c4175a19e 0x88c10e81ca834f 0x21e270808683af) (w 0x85e49182331289 0x29ca019c52b0065 0x110c251846b193e 0x90638485d88467))) (q (q (w 0x110c19380ef08dd 0x9fe048891484db 0x3b9c125802b02cd 0x1d3c3af82a5045a) (w 0x3bc07481448057 0xa2e16a8818850b 0x13e025804f022d 0x49e6aa81271851)) (q (w 0x24aa064c1250191 0x49606580df1c1e 0x6361ac818d0a79 0x2bfa147cd151a49) (w 0xbf42b3817382e6 0xc8c1aa86e08533 0x30a44f08e6c85c7 0x275a179ca830886)))) (q (q (q (w 0x110c43d82f306ae 0xbfe6a5820a85fb 0xc0618e85df11e9 0x35405681e702f9) (w 0x1e4113805f00ca 0xa3a02fc00d085e 0x16469240658886 0xa2c424405580aa)) (q (w 0x1e6152908a80b3 0x20a0f3cc130491 0x33c469408385a6 0x5842bd428f800a) (w 0xc448c41618c0e 0xa964a689eb0b86 0x302a181c5311cd9 0x302a18bc68f0a62))) (q (q (w 0x48443d8c030606 0xc0e4aa88bd0d1e 0x27600880170139 0xd8c53084bd092d) (w 0x3e1c3658d2c863b 0x632191c563145a 0x364a0c6c2c70c5a 0x3ed2193cd9b0062)) (q (w 0x3fda194c2c315ee 0x740a2432d858e 0x30f2009c0130032 0x38f200cc8dd154a) (w 0x75c2c68d99110a 0x27cc683828d0cee 0x38430686bb013a 0x15846888656803b))))) (q (q (q (q (w 0xb0c3188329043a 0xa6c1828eb2813b 0xa3606f89f31db2 0x39d219bc1d70cb5) (w 0x6f446e86030be2 0x197a0dec8d5051a 0xa3607086110446 0xd3607081710b29)) (q (w 0x1a3c29681991ba5 0xe0c1ae81588333 0xcf42ce84130882 0xd320acc5630b86) (w 0x24021abcd5b0c1e 0x29e404043598b92 0x2372040c62d13f2 0xd8646b88df06f2))) (q (q (w 0x196a1bac41b0025 0x7a1c3c4250c2e 0xe2e00d8011002e 0x15742fb8ff50025) (w 0x12b42ac438d8942 0xe462948012871f 0x81e103838f0a5e 0xe3e30d80d30b1d)) (q (w 0x23621c9c6691ead 0x4721cbc8d70016 0x29fc4638c6305a2 0x24921dad0e10737) (w 0x1d121dbc90d0352 0x2f0c19143bd8e72 0xaac27081048647 0x24740498842820b)))) (q (q (q (w 0x59c3a887d68127 0xc8e18583228787 0xf1630183050699 0x8dc1e4ccfb0025) (w 0x22fa1e6c7090242 0x23cc6f281530646 0x1aec1e6893f122e 0xc8e0058699097a)) (q (w 0x24946a281050351 0xc8c5ae8d45020a 0x3b1c1e288dc8353 0x237c0a78eef1dda) (w 0x2ba46a6800b05be 0x13842a6854707ca 0x151c04986df014e 0x138400582df15d2))) (q (q (w 0x2c16f83b71a9a 0x3740ab87728127 0x3467768ec701a2 0x24e19181a90125) (w 0x115c6c98de519e5 0x373a06eccf30b7a 0x24e04980dd014e 0x34fa06ec4c319ad)) (q (w 0x158c63984dd200a 0x1b7c6f2873b02a2 0x40220a8c5c3067a 0x1cc27e80f91962) (w 0xaa0abcce31346 0x8643b687791396 0x2a2446381eb03e6 0x235a0d4c2ab14fe)))))) (q (q (q (q (q (w 0x55c0d48323814e 0x24c41e6893721c2 0x170c34c84bd11de 0x55e0498915125e) (w 0x3b6c11085431759 0x1e740cd84270f16 0x43846a084dd0766 0x54439d8937074a)) (q (w 0x55c494833d1982 0x24c4477892f0b86 0x24e36f8093122a 0xc0a0a8c407213d) (w 0x9920abc9550e12 0x55c1bc894b01c2 0x99605388da8443 0x24ac4a689190442))) (q (q (w 0x18640ad40938126 0x886356870b10fe 0x174473870b0032 0x10d471640198d1e) (w 0x4541b780f908ba 0x22c52783350236 0x88602e868f0442 0xd0419c80e301e5)) (q (w 0x22e0458a4f12c2 0x20aa079c14b1061 0x20aa181c0370272 0x2c6c5314379806e) (w 0xf3605388e6878b 0x27a41e643cf878a 0xe5a1e7c3cf0536 0x1b5c85943df814e)))) (q (q (q (w 0xee4359844906c6 0x433a1b1c68f077e 0x372408d811901fe 0xbec6f943b9979a) (w 0x1d641dc82f7000e 0xefe05388de8773 0xb4479983b90ecd 0xf8e05382548773)) (q (w 0x621f5c0a711a9 0x1d0474e40198716 0x59c3a6871d00da 0x92c1278669045e) (w 0x351450880df1cea 0xfb61c58271039a 0x298c41582cb195d 0xfb61f6896b006e))) (q (q (w 0xfee18b86130025 0xfb604983ed0031 0x1c44679801d1b25 0x302c49243fd8126) (w 0x14b434783fd07da 0xfb61c580930e22 0x1cf413d8e75117d 0x24c02e83ed122e)) (q (w 0xffe388857e87db 0xffc4b582210115 0x17416f801904e2 0xfb414d838b0126) (w 0xa446df401987fa 0xffc31a80130396 0x298c634812106b6 0x22c00c89248117))))) (q (q (q (q (w 0xfb414d838b0126 0x56c11882548033 0x1cf454c835b0c2a 0x15041f6829b0032) (w 0xe2c049805d0e22 0xc1407084f68033 0xaac06f8eb306c2 0xf0c543408b8032)) (q (w 0x28bc12786c10443 0xaac50880df1cea 0xe2c13881cd0523 0x22e04580930032) (w 0x284455b80a30ee5 0x9c40e680df1d66 0xe2c049808b11aa 0x2ada045c0190556))) (q (q (w 0x37c1488361915a 0x64155808b122e 0xee200cc09300ba 0xf3c049408b859a) (w 0x231404542918032 0x1c4441e82eb0596 0x17416f868f0a5a 0x2340f643b990c6)) (q (w 0x5a435980130c2e 0x1c441088b810dfe 0xb82046c68f0a5a 0x15b46e18635052e) (w 0x1a3c29687110892 0x4c20d8dd083db 0x1c44070817114ba 0x158c0429066852f)))) (q (q (q (w 0x237455288791dde 0x84c04681ed052e 0xb7c41e808b05de 0xa6c43188d100ba) (w 0xa8415786bb16fe 0xa4400c88df0772 0xfac00c80a70126 0x9c46e7408b8032)) (q (w 0x1b7c04580b7021e 0x5c0a2408b8126 0xf8a008c01b0022 0x24c00c808b0a82) (w 0xf1414d83fe802f 0x2a1a00cc87304e2 0x1f4c34f86210282 0xb2c36886ff0e02))) (q (q (w 0x318c54482eb03e6 0x24dc42280a70556 0x235c13881cd0032 0x170c49888730e22) (w 0x14b400b892f122a 0x39aa00cc68f0126 0x2d1c5de401b83f6 0x66a045c6910d5a)) (q (w 0x391c59783a50a32 0xcf42e181010112 0x24a442280899982 0x2454477892f0032) (w 0x4a00bc6df002e 0x1c24090831704fa 0x1d8a00cc68f0d5a 0x3fc2c28e690c92)))))))) (q (q (q (q (q (w 0x4a4099408d979a 0x14dc298844909a6 0x90435681210026 0x23441e88550127) (w 0x261408d8f97047e 0xb7c1c580df041e 0x2de6a2810508e6 0x83c046c23f0119)) (q (w 0x454408811b1f2e 0x11cc16f80b7141a 0x3d5a05bc9791a8a 0xda405b41059e7e) (w 0x28c0ed8772816f 0x2adc5088eb3049e 0x279c0ab80a38556 0x2de00b8369016e))) (q (q (w 0x117426f802f0209 0x3514046410588b6 0x23606f8f97041e 0x37c087c11b022a) (w 0x28e06f80a28253 0x2de00b8c11016d 0x45401380ff00e9 0x79a03ac11b049e)) (q (w 0x4640b38d590096 0x36c3948585019a 0x1d443ac8075019e 0xb3479987670e6a) (w 0x9c2c2404b83e6 0x93c08a8763036e 0x1c8a013c11b00f2 0x3ccc02585571eea)))) (q (q (q (w 0x315c176843280eb 0x3c1460e8ee70442 0x1d40db86a5045a 0x7cc01380cf01b6) (w 0x29fc54488c703d6 0x235c04989370556 0x208c239838b0dbe 0xda449888ef0272)) (q (w 0x1e41448ab6804f 0x1d440b3820c8283 0x231c6318f330512 0x1a941108ee683cf) (w 0x50406d81e7036e 0xac3b6821912ba 0x231c17882eb03e6 0x24c49b802b8556))) (q (q (w 0x1b7c46b81391046 0x24ac47789310716 0x5c49580270b7e 0x5c60880b7125e) (w 0x1e543f28292804f 0x21439c8f711d82 0x21481340b78ac6 0x11c6f2893d016e)) (q (w 0x2af44c2811b0e7a 0x24ec49f894101be 0x5c1b486df0016 0x40cc5ac40b79a8a) (w 0x209446c84570e7a 0x29120a0c38b127a 0x21c595898307a2 0xdb421b80c30592))))) (q (q (q (q (w 0x1cf45ac893c810f 0x79e14d82ab06da 0xda44bc80870281 0x21e0f38a11058e) (w 0x28e45e80a312a9 0x2562043c5bf010d 0x6ec4b5827508ae 0xb1c05b80a3010e)) (q (w 0x21e013801706d2 0x25041b48129108d 0x9c043801700ba 0x344c1e58044810f) (w 0x24bc42280b79a3e 0x21c49589291262 0x307c7994129804e 0x19247b8814185d6))) (q (q (w 0x33c73487230e52 0x40473e8e511b3a 0x24c40458845068e 0xda446b870b11de) (w 0xbac06780748117 0x39f44638a891b3a 0xda442282ab0202 0x22c49b88ef1262)) (q (w 0x21c00b892f1252 0x86203ac129004e 0x7cc205808b8ed6 0x318c17581b30da2) (w 0x394c29a88c71512 0x24c442282d91a3e 0x24dc155892b11de 0x24b449483691bca)))) (q (q (w 0x33640d28fce8253 0x8c410885290fee 0x10ac388828d0762 0x24b409488d7034b) (w 0x21c49780750b7e 0x9e00b838b004e 0x158c17683491be5 0x14c44fd818e80eb)) (w 0x379467d85690026 0x21e34781210e12 0x94c027079a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(5,66527433515093),(7,2040039),(8,163),(9,14631420108),(10,76170886749221838834835561),(11,1148544363045388409),(12,9408979006508586254493),(13,4095654597812812046342),(14,9445872502354197774536),(15,80273342496821),(16,1368229),(17,32987295203333),(18,1012666387158558897180176982034),(19,1148544363044741173),(21,4649142514809056272437),(22,3959857172),(24,15369674953),(25,9150598493086072537208),(27,1139537164662710374),(28,16643981364),(29,76170886965403966797455465),(30,36573806527532011868184583),(31,16711950551),(32,20771337619650505187990129553841684486),(34,3911173667720197144607),(37,11053788213385055351994918124014261564289155588112),(39,4764893191),(40,3911029531088892821543),(41,1117010363385913439),(42,9076770979996406718599),(43,77380661420844620061180066),(44,67704531934419990966976565),(45,623991906020719942729307832444),(46,123703179010133),(47,574473094970033224507500585013),(49,9076694405056833142919),(50,609136020532996767301737037958),(51,3689731660297085034516),(58,6612793476107387791844601454248008),(59,9731907719),(60,68723436593172),(61,13490004103),(62,13490004101),(63,13490069641),(64,633902378396425620482678194338),(65,69827377815599),(66,57181517684783),(67,1148557008637190196),(68,38085627893845251989192735),(69,1747423596542001168),(70,32039670490568516062863369),(71,9297731038479125323842),(72,139102516093015),(73,9408979006507378294941),(74,3837386691975651647561),(75,563003284164935709),(76,8412688192243150454984),(78,77380329293848260450754628),(80,31435797935129352936636445),(81,67707741649871118646444085),(82,609138438975003871660595593416),(83,1499188),(84,1040411787265081470),(85,2150175605558739445823429243478038),(87,7563957791726800871560),(89,572025879065714767),(90,122106193817089299616407615),(91,477438191860375583),(92,1040457423105220809),(94,68177841807427),(95,69823399142073764716929186),(96,74357276821028091041325203),(97,544985588530061384),(98,8560329705424642711688),(99,14362787863),(100,7748474770410060284051),(102,20106723626711015559700079660293570564),(104,170161290143531120820783027628255530549269),(105,15369347237),(106,1044931881714614408),(108,15504023725),(110,53882311630898),(112,1908965),(113,55531041890309),(114,68177841971287),(115,6715285952850892849180),(117,8302034750497564631185),(118,86321663090740),(120,117108525670452),(121,138548935098421),(122,702643465285042229),(123,1416266117774905645673293251934004970797629460),(130,2028481146425487663295327472230420),(132,1044962121573064870),(133,2150190464163683073838761944072196),(134,38387896255731911054688272),(135,3911092589180727058452),(142,20771337609740637496645279236191780895),(144,140204712845519),(146,69219268282666969377185813),(147,631415616694129672019758039197),(148,9408875423717894619257),(149,609133602644441471966394261512),(150,1071984268623061157),(152,40878588658345833780018002468898635924),(153,77078245372370848803291298),(154,25994598643619853163020308),(156,58278545891357),(157,3911146639524423548959),(158,802216581217963555740656402436),(160,1783483730581774353),(161,262468980880201815603684622340),(162,9798992004),(165,138546787033117),(166,32040223829836485148057604),(167,1405117106305270296941760503790561607205617730),(168,436899746692014111),(169,53332018831433),(170,468429893160804397),(171,1148541058604277856),(172,311998673296354778566795796546),(173,1148541615004549206),(174,80273342496888),(176,4612154448320548741165),(178,20771641868175169650740369753394151490),(179,1315106069726666756),(180,11611185204),(181,126457260597391),(182,15503646887),(183,11074052148),(184,15369281588),(185,1044961022799683717),(186,14942277077604128309252),(187,2150183033803548788914180938383432),(188,4686036002956273795125),(189,1148544913673740450),(190,1026915284114505781),(192,161631296610310),(193,12282355879),(194,11745419399),(195,8523359642333554999349),(196,12282290311),(197,1135023666544517213),(198,140203236335751),(199,9335160511064878801074),(200,139103723774005),(201,1139477233024032821),(202,53332153114677),(203,8707908163813706997813),(204,631418941572179510276503748808),(205,20937592538597162213973322438581534738),(206,139649050722388),(207,1450151),(208,17614137148688571003413569545794240543),(209,1908903),(210,5172581493479142176932525845528697),(211,1071986469055889584),(212,2535563675180659079762177461493776),(213,1040432131049029768),(214,38386567941544214578569236),(218,3911124121526823665684),(219,38085074311363110877102110),(222,77380587408657552226558005),(223,954863187030450269),(224,1044962122311188663),(226,7932924208294592167999),(227,123709488275657),(228,631423777164358608555522703423),(229,102266259734690),(232,8043753310768690602117),(234,269902968788186869195566759985),(235,12483698850),(236,16979255381),(238,14905541237436584525841),(239,32946918338680239438708780),(240,9408979015856448528546),(241,127008962699471),(242,2576175535806227546357594954391569),(245,68725987041340),(250,2040041),(252,468430990793498671),(254,1144053407936053374),(255,1139534415213011132),(256,1463717712080592900),(257,1139540463197593652),(258,136904567431383),(259,9445881507353623863456),(260,507949),(261,702644564997996597),(263,5704736821),(266,1040432130243567752),(267,74961296923356459604623391),(269,1148557009710989474),(270,1450159),(271,892973),(272,37783433318900249588441092),(273,1450157),(274,1769950940997263366),(275,1450129),(276,139104932790487),(280,9445881505702342918306),(281,74961333875435937769693304),(282,12550823988),(283,9408875425917187055816),(286,572014334193311791),(287,46732801024005),(296,56826081301418733940015156),(297,4899266567),(298,963886880704634976),(299,3837386682628326154249),(300,2039991),(301,16711860310),(302,846774597487591476),(303,54981420294173),(304,9224480046622017249431),(306,15033172020),(307,25994524856627063637032964),(308,1139537163924217958),(309,9334845229950213267601),(310,968391031631618181),(311,140203236524128),(313,2039860),(315,5639163528150468646624258305368070),(316,16644489269),(317,1139536614907363414),(319,9334953287748799856712),(320,135805122830438),(321,77380661420849021799170253),(322,117108525670534),(323,860291444220592181),(324,4021840609816753848364),(325,4686036000755170058271),(326,140752857989293),(327,262463237818372264577114202116),(330,1148541614534877392),(331,9408870925616228466740),(332,127008962683013),(335,262470492037476332793326116884),(338,8486511197329034125408),(342,1035953266741813278),(347,76473118393303623680966832),(348,842263300809064500),(349,70126147159862928817594504),(351,103915459944500),(352,4685950429614880497685),(353,1908967),(354,110621361619237330831917126),(355,1908937),(363,1139548160517185588),(365,69827377463343),(367,876630),(369,571993588077164205907767476360),(370,4612163453320042184735),(371,14462715784781162397702),(374,66527366520839),(377,631417127851404190306226716768),(382,631417127851404190306225881140),(383,65289853518007069492551733),(384,1031443075682607240),(385,76473044606267398814187573),(387,1040449724912885926),(388,68723033800733),(391,4095636603756207259692),(392,76472860089295312356294729),(393,15638241481),(394,11953981098307493601284),(396,11953940565911115702276),(398,42374172972746025171570090562181841030),(401,14227767348),(403,9298194958170220077161),(404,135255434215599),(406,1153051260737888432),(407,1026932878649892996),(408,68725987041311),(409,7932829615108083712072),(411,9445804952206936850594),(413,1013427027636887685),(415,138552827437180),(417,125909249589300),(418,1153045214162247887),(420,12027664488512367419398),(421,12027736546106405347334),(422,129757741613108),(423,1013428127147917342),(424,1153060609606467711),(427,8449590687589555871796),(428,9445804949459567386829),(429,139103322087612),(430,468430991934496847),(432,562982942327283732),(433,5172583968452710863933089917411462),(434,139102583701625),(435,1035945575865442438),(437,544994385696727110),(438,8322211925),(440,117112150016204),(442,123709689569484),(444,1139537164662259740),(447,56631157776391),(450,6715092277722796859458),(451,9445804946159421489325),(452,7859258841836291661972),(453,1335349),(454,1153045214095122592),(455,1139538264443338925),(456,1148541615004565708),(457,10773348953438497701892),(459,963886880704634984),(461,309517049934575520405847973919),(465,14563614787),(467,414377898989232148),(470,69827377405983),(472,1148522920622260345),(473,15053020595190753755202),(474,37782843009590088593481759),(475,9298059801251923370069),(477,468427692728459272),(478,144297005627753967158412453141185139425324),(479,15435874356),(480,1842020080779714564),(484,1153061709319717070),(486,16912449588),(492,1044961022799651021),(495,963886876610854964),(501,13422362676),(504,7933005284632488460420),(505,262469584900317702059257380868),(506,572015433302425631),(507,9371914363979785339006),(509,77380661434354871335239842),(524,1148548762098712766),(531,1842040974185308206),(532,8302034751047790207121),(534,68726724976693),(546,6715177851064324644936),(550,139102583947294),(551,120411020501140),(560,77380586976267456502898741),(571,68725651185684),(580,20605184110272661353157096541172285468),(613,1148541614467752086),(614,123153825923132),(616,16711942240),(627,1107986124787589149),(630,140754468757692),(634,12839492374438441811996),(655,68727664648261),(658,2555846082063747991168796903096350),(666,68725987065947),(681,14362787860),(683,32038969473756370651242500),(692,15436906723),(694,1153061708313092311),(697,20937795367649191050651043086161362988),(698,77380550686333686760734917),(707,13503588675189469831246),(708,4899381253),(717,127008962355252),(718,31435871780660139847598089),(725,572008835024666671),(726,3910970979345934680080),(727,1139547059529613432),(739,140203236532443),(741,7896161295394677637173),(744,1135044003818602549),(759,8560262142083443753095),(764,1148541614937514185),(782,69825297104947),(787,17047142460),(789,1648386740299874350),(796,5192905996973802632397758341185702),(798,118761551593651),(808,1067478469435760772),(833,9408947487359112798260),(835,1148544913673625776),(845,12028209428465325760518),(852,572010484829167636),(860,40135731363845),(863,807168341448901064183173947460),(866,16644776003),(869,3837386691974577856580),(871,1013428127953821748),(872,1751958533391613983),(873,262463237744553761984366157830),(874,9408956492909435781240),(887,9482775003198496850098),(910,1751936540138848260),(911,53332622827593),(913,1787965337157812228),(914,9076816018191838306482),(915,1751958533056086060),(916,1823994134176776196),(917,3318039),(918,1842008532686258180),(919,138546988941399),(923,3318025),(924,468430992672825423),(925,53332153065545),(926,138552828133500),(928,468430992672219143),(929,25994340227052891329839108),(930,262470492037476332793191841836),(933,3350811),(936,3252517),(940,3252519),(942,3350823),(943,1769972931565568044),(944,1787960941393371154),(945,1783483730447679532),(947,1819512527466643500),(948,1842030525603495980),(951,143615855595693014157250052100),(952,807170154911494033511581073480),(954,7969952822025367298181),(957,68725651234869),(958,3557138461),(961,139104932782281),(962,140204712976574),(966,3318085),(969,3252551),(970,3318087),(972,14942340130748496445506),(973,2150158273189152981948456065581074),(974,14610298737421724516418),(975,125908511531209),(976,140202833805519),(977,544992186539229222),(980,2515281262251981731506388558430236),(982,9408974512256620175567),(986,20605184107795874617124120365495451668),(987,3318109),(1000,1139534415682797773),(1014,8301998720048258031644),(1016,544996034964398118),(1019,68010121097625910757654649),(1023,1071983719337238694),(1033,544992186538844167),(1036,4686036000755170132021),(1046,1819524075560099884),(1064,12818817077),(1072,8523368657785120546951),(1074,2472124941596589654032),(1080,53331616145439),(1082,544994935452770340),(1086,77078171553884201188122744),(1087,9408979023552627589282),(1088,563007134804353069),(1089,1013427027905683604),(1090,1139538264174731440),(1092,1148541614937055377),(1093,8449622215536330580174),(1095,1148555359436914878),(1099,8486515701484524347494),(1102,631423777164660360175984369734),(1114,572025875709927444),(1115,1010191112170186327141122588703),(1118,1139533865389334624),(1119,1139536064412590180),(1123,8389042221),(1125,139650191564853),(1126,851275997957562420),(1127,12214853692),(1129,2150098844208105591415719610859524),(1137,180759194819677270513513791497),(1142,1117012568181407864),(1144,3557163037),(1150,1139534415682314385),(1153,46734143561745),(1154,2576121063724932449364843182899244),(1155,1139514621251829812),(1159,8523317279),(1177,968391031027638324),(1198,68725986926609),(1202,262470492037476332792856092678),(1208,17614238560735380151424580822768017425),(1210,17614238560733868883469583248890314756),(1218,5704687638),(1219,69827377741886),(1223,122607761023046),(1224,53332152991775),(1225,46733271195701),(1226,9408812373322977894601),(1227,68725987065933),(1228,1071984270166614182),(1230,69822545387549),(1231,140204712419449),(1232,76473782489606573597958276),(1233,4899127313),(1241,69827377725500),(1242,15301640244),(1246,140204713124076),(1251,10847153946334090280966),(1252,8412417925680926089244),(1254,140754468429876),(1259,64383048432322898945949748),(1262,314467601055266502029913276420),(1263,1139548159778988084),(1266,69827377872958),(1267,1008859098793811989),(1268,140204712927420),(1270,972894631259349140),(1274,8560262144832491298952),(1275,118761685950612),(1280,140754468577468),(1281,7969952819276588228755),(1285,69825498669118),(1288,46733271146501),(1291,1153060604506030132),(1293,69825498578975),(1294,74357498235995219993215048),(1295,29140413816852),(1298,69827377725493),(1299,12214853695),(1300,8560320698775009566884),(1302,486445391383535689),(1303,68725651447861),(1304,38388006936220543708807228),(1306,5192923330550654524247300904239157),(1308,8523218975),(1309,9445881522749001547998),(1310,68725584339004),(1312,65289853518007069492412469),(1314,262473514794756239832910438404),(1315,17114833127),(1316,103912238432364),(1321,1139514621251829917),(1322,85771907293237),(1324,130300517498972),(1325,9224412492627606724791),(1327,69827377856604),(1328,9408839394920943370390),(1331,90713266470932),(1332,68725987065941),(1333,1148555905367113890),(1334,454914145604149268),(1336,68725986730013),(1337,614083549339026091572433305720),(1338,314470321470415540720478142508),(1341,1153058409375523029),(1342,118761551200325),(1343,8389115957),(1346,1237000),(1348,8389042224),(1350,136347965653052),(1351,8389001245),(1352,139654620708924),(1355,17046528094),(1357,2150185507567564412954014323359748),(1359,70126147164337935236169813),(1360,1008892084880842760),(1362,1026930678417760325),(1365,1062977067220328529),(1371,68726724927508),(1374,68725986992181),(1375,1148554809748234455),(1376,1139480532833984596),(1384,454914145604149301),(1385,136903627808916),(1386,12819284141),(1387,1122324),(1396,68725986992205),(1403,15503581351),(1406,68727664902197),(1410,100062068465751),(1413,98410317651988),(1417,123616465476733269268643844),(1418,1153052362061488304),(1422,117112082825237),(1425,9224480046622218576019),(1427,16913473660),(1429,8389484597),(1430,572013783363952671),(1431,4058752127208035762198),(1435,17047216301),(1440,972895730301067411),(1441,9150553435095270719608),(1446,3837386689776091471910),(1447,68727664525357),(1450,463922444504735766),(1454,16912310325),(1460,1031442526463230085),(1464,68725181653069),(1465,4686036001855420047430),(1466,69827377684511),(1467,8523409190730717003911),(1471,138550680191037),(1475,14647138180724011745284),(1476,9445777913566272553133),(1478,9371972920119112179817),(1479,1026930674324283422),(1480,1026930678418055273),(1481,8412670170691841892436),(1484,9150490364358582894712),(1488,123709488275652),(1489,123314344747336099095494722),(1491,10133602312),(1496,454914145604149277),(1498,382843355748802580),(1499,4685972948162437439538),(1503,572018182081609791),(1506,69825498669085),(1509,53332421550111),(1512,468427692862677060),(1513,1035937873579024485),(1514,1787969188669866002),(1520,1116962534630105183),(1521,68725986992208),(1523,118761551708181),(1526,118211795820692),(1528,9408902454662783434928),(1530,69827176046639),(1531,468430992873848879),(1536,1148539965468287123),(1537,17114833101),(1540,1040453574143418569),(1541,9445881522749001416866),(1542,9076798001594171465878),(1544,140202833797321),(1546,9298127387684947132540),(1547,2150158270771006118236879765995536),(1548,8389361709),(1557,1639378441399312433),(1559,486445941273698372),(1560,980486898419940586668629180445),(1567,8523595835),(1569,1148544913740849353),(1570,468430992873545735),(1571,118211795779732),(1577,8523849787),(1579,37782953708079925550268453),(1581,309517049676330112222436392991),(1585,8389091359),(1586,468427692459982865),(1590,1040449725718405270),(1593,3837377684776531107913),(1597,69825095983126),(1600,1148557009711014095),(1601,17114833084),(1602,8043748802220925706402),(1605,4095636594410358423596),(1608,122608969900183),(1609,8523218991),(1610,1044962122311065775),(1614,614085362838499057492575682680),(1615,7969961829224622252167),(1620,9335115446478148223133),(1622,110621398427152135985020977),(1631,69825498677279),(1632,56630687899667),(1634,4058752127208774099017),(1636,122408425186410819356295234),(1637,119688342092277903713206338),(1639,1148554809748152533),(1641,68725987065885),(1645,70126220933327874010955926),(1649,53332622778385),(1659,9445872500154771898583),(1661,140754603188429),(1662,69826371133471),(1663,9408884439714182652111),(1664,140204444549336),(1666,139105000063201),(1667,140754468946149),(1668,5839069191),(1670,9445777926760882086064),(1673,53332488675359),(1680,129757876101284),(1682,9076770979996407218326),(1687,76473819401112416920371362),(1688,2150168177918503742550628840783876),(1692,123709488275604),(1693,9445795942809799827632),(1696,68725987041367),(1697,1315106070867517444),(1698,5704802357),(1700,69827377520690),(1701,118761551708293),(1703,3557007382),(1706,972894630990553221),(1707,1153045214564884681),(1708,161631296610313),(1709,1031444175731146949),(1710,8707908163812835532964),(1711,14227628085),(1714,1153061709118496990),(1715,69825498636355),(1716,76473118420325222116303036),(1717,5839020054),(1719,1148545463832068262),(1724,1139538264443093156),(1725,3557064723),(1726,2515281262251981731508037960089628),(1727,9076770979996205965462),(1731,122601385541654),(1736,9076798002144061571207),(1737,9298194951023394496617),(1739,136904768757975),(1740,1139538264443338916),(1741,9298194966416557285481),(1742,180229),(1747,9445854497302006997205),(1748,968391031967555785),(1749,118211795853513),(1754,1031448024021803156),(1756,118761551274131),(1760,57179504140296),(1764,1787969188669833225),(1767,1035937877672796265),(1771,463918595878494230),(1775,8560302678878136598664),(1776,139103590686908),(1777,7932955736241568268438),(1778,17114833125),(1781,139653010940109),(1785,10847153946333888954374),(1797,8389115933),(1800,563003284634443793),(1802,53331481927709),(1803,70126147164364328548991125),(1804,572025879535558743),(1807,9408879935014238273736),(1816,69825498677335),(1818,1010196854899879905402200621122),(1819,123709488275589),(1821,14966988897),(1831,124808865546388),(1832,5838725128),(1833,6510329933),(1835,1026935627428962436),(1836,1035953270835585129),(1844,21763099804354644795244548),(1845,3910970977696532979718),(1847,9445872507302469804233),(1849,999917878961954963),(1850,454910296508039221),(1852,2211045119104011747347490360803356),(1854,5838725140),(1858,119687567288493311217205314),(1860,77078245444448234050519202),(1863,69824827506719),(1867,9076870067985376362662),(1868,572017632124198943),(1873,12839492374438441771036),(1877,9445872504002122743953),(1881,46733808074805),(1888,1842030525804879918),(1895,1035941177416278183),(1897,69827377856572),(1907,68723436593188),(1908,572024229798355023),(1912,572013783632502857),(1918,68727664844845),(1930,55528894341140),(1931,436900845800972297),(1934,1139536614907257008),(1939,1148544912062988454),(1940,140203236565190),(1942,9408695262138332397718),(1947,9335083949319912857620),(1948,140203236565158),(1953,141304224202848),(1954,129757876101316),(1963,10773348928149528936452),(1964,5838635027),(1975,10847153946333888954391),(1976,1819512527668027438),(1981,954832948380205109),(1984,633902378433319108630298624204),(1987,468430992873914404),(1992,1153060608063037614),(1995,3557138452),(2003,1117015860944035927),(2005,136347965653055),(2006,1116962534965837911),(2007,1116962534630088791),(2009,428359293447726618612752400430),(2014,9445872502350774812829),(2016,9261310487120478986302),(2024,9408956494009484279928),(2027,31435797993673398306627605),(2033,100064081977431),(2035,1008876143908749399),(2037,3837386691973973352455),(2045,100061397295157),(2046,1008906380478423093),(2047,262474421489161483201370275844),(2048,139103724937380),(2049,1842008535035191302),(2054,9445872513895646904477),(2061,3874271165776117669908),(2067,262473816140686350512724017158),(2069,1153060604506030237),(2071,9224371956382669693085),(2073,9408978992213727133853),(2080,9335174023512558469308),(2089,4899110929),(2091,1130507972356915350),(2098,314468810239245950951148912646),(2102,8214690355266556165292224770646037),(2106,118761551339653),(2120,123151745474580),(2123,1117002668415320073),(2124,468422194901835797),(2126,12214853719),(2129,1153058410315030729),(2130,3557007368),(2145,21441953300487),(2149,118761551593494),(2160,68725986926665),(2170,314468810239385581783668662292),(2171,139105000087740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30640da80d1029d 0x153453483e516e2 0xda446888db0316 0x29c35d800b05be) (w 0x9c00b86df0252 0x682068c027077e 0x9c05341299796 0x942068c0d1072e)) (q (w 0x16542c783050cfe 0x5a0d0c603029f 0xf7c06881b39822 0x4a441e40d1804e) (w 0x2ba45f18a6907ca 0xda416f88db0316 0x239c4688473002e 0x6cc0138087014e))) (q (q (w 0x4a62df893c810f 0x30c53483e502ed 0x23642708be3086e 0x39642b588e111b6) (w 0x30e39e80a706d2 0x7641348de50251 0x34401380170186 0x69412a40c3810e)) (q (w 0x17444b85bf127a 0x4404380c30a82 0xc8a00bc01701a2 0x68200bc017004e) (w 0x394c02240278536 0x21e34c8278808b 0x4a061d01b0209 0x484384856d0506)))) (q (q (q (w 0x3ff447340d18d5a 0x3ce46f2816d0253 0xe1446d4177802e 0x11cc16f88d111aa) (w 0x9bc0f083b68343 0x11cc16182df0342 0x68455e826e8343 0x239a0d0c0170022)) (q (w 0x5b4161868d01a2 0x5c31681a10ffe 0x18b43ff816d1ffa 0x292068c0170342) (w 0x89c32e841f1f22 0x171404e8ce31002 0x379427e893d0616 0x245c38487851476))) (q (q (w 0x1a341b6873d1276 0x68600b82c30c5a 0x2c0bb85c51295 0x68455e89191276) (w 0xb0c0f0417781a2 0x441b6873d11b2 0x2af405141a1802e 0x3440bb83690342)) (q (w 0x33fc21280128147 0x14b46b286770102 0xe1a068c5c70e22 0x1bec02b815b0446) (w 0x1a340b685b30cee 0x5de38882c30c5a 0x28c068805d11b2 0x28e00880170586))))) (q (q (q (q (w 0x6962b38171153d 0x1c2467d856d0025 0x101c0b241b38242 0x69455288dd0a9a) (w 0x234446d88d50316 0x3b4073416585be 0x206c466802104ba 0x13f444782cb1c16)) (q (w 0x2bdc33b867f14d2 0x5940c687ff1886 0x6cc1e680a711b6 0x5c008862d0586) (w 0x684073c4730146 0x1384689883c81db 0x39c05180a711b2 0x39e051826501da))) (q (q (w 0x3b63888c810791 0x171c79c819f052d 0x204388828282cb 0x5943d68013084a) (w 0xb0c2e3871101da 0x5c34680110c5a 0x24da051c0e70146 0x24540f08845076a)) (q (w 0x24c4008816d0ffe 0xb0c316892b11de 0x1a6413c80a3002e 0x10640818d8681cf) (w 0xbac46382cb0082 0xcd449b8a890556 0x35bc2d98191125a 0x24c4346816d1e72)))) (q (q (q (w 0xb0c316892b11de 0x28c0738929002e 0x1fda020c0a311ae 0x64c3d686770506) (w 0x235c0b68f390b66 0x171c316868d0b2e 0x1c4416180d11252 0x28c00880170082)) (q (w 0x5e05188d7014e 0x72a020c7410e85 0x8d439240a38d06 0x2584049882881a3) (w 0x3b6166811c81cf 0x1c442e383590025 0xf843a241658c5a 0xdcc5428a60833f))) (q (q (w 0x1cc47141a1866a 0x1ca47b888d2834b 0x46c07f80fb00e2 0x95c07fcf97022a) (w 0x1a3c10d41b38236 0x4384076883c836b 0x231c17588d503e6 0x6ee15588d11512)) (q (w 0x69204bc2b1012d 0x2f440958029051e 0x6ec4734029880e 0xe2c0da88db16ba) (w 0x239c4cf81b48377 0x3b3c030849e83b3 0x5c407080d480c3 0x214440811c83cf)))))) (q (q (q (q (q (w 0x79a0f6cc6321c2 0x356c1b1807700c2 0x18649984430d1e 0x82436383350391) (w 0x26c08e84270806 0x69c30881cb03de 0xae40308633083e 0x7b446e81d502e2)) (q (w 0x24cc1828c650ff2 0x3c41d98c5b0426 0x4384438833118c6 0x373c46a883d1036) (w 0x1a3c23982df11be 0x1864688097002e 0x26e46d81bb03b2 0x47646881391035))) (q (q (w 0x26a0d3c4890a99 0x280c642409b8022 0x128c6aa812707e2 0x227446f41c98022) (w 0xad417582cb0d92 0x239c46d881b09d2 0x128c24a83350392 0x6d4221868f0136)) (q (w 0x20f20eac011002e 0x234416f88d5076a 0x30240da847311ce 0x75446d8011002e) (w 0x36444eb849483ab 0x44221868f0946 0x5c0ea809b03b3 0x10641948a6a8137)))) (q (q (q (w 0x7b6008862d111e 0x514064848d08d5 0x5bc0108d6f06be 0x109c0f781cb0572) (w 0x1a3c0f682cb05d6 0x4407882c30886 0x97433d888e8043 0x840b48ad5057e)) (q (w 0xcc487080f10766 0x20f404b881b10e2 0x234423982df11aa 0x30240ea81b511ce) (w 0x236c00880170136 0x6ec0188e588043 0x18204dc0170042 0x6d4193809b03b2))) (q (q (w 0x4400b8021054a 0x29c44e4882a80c3 0x128c01884950392 0x6d419384430d1e) (w 0x28a04dc011002e 0x3ce42b3859b15ee 0x30240438b910022 0x110c347802100c2)) (q (w 0x5cc60a4021802e 0x60c099841920ae 0x3840da81c30c6a 0x3bc5b440618022) (w 0xcd424f8c15010f 0x28e00b84430d1e 0x188437785610b3d 0x29ac0e587050472))))) (q (q (q (q (w 0x1a3c1d8823100c2 0x18600880170886 0xc142cf8aab06f9 0x34c2c785950ac2) (w 0x28c03082230c22 0x18600881b501c2 0x8940d087dd0589 0x21463980ff034e)) (q (w 0x184073856305da 0x114436f80f30296 0x21c4486847305be 0x24940088017036a) (w 0x440da896b10aa 0x1b7c2b5802a80c3 0x6a2051c47305be 0xa4426852519c6))) (q (q (w 0x1a3c36f847301da 0xbac0f980170886 0xaac0f588c705e2 0x318c7354029a1c2) (w 0x20fc47f88fb0f46 0xa2064c2f7000e 0xef2014c47305be 0x12c631856312ba)) (q (w 0xa448e88431236 0x231c0f580a30192 0xaac17882eb03e6 0x84030847305be) (w 0x6c40ef842c8053 0x155c0d281188097 0x3fc46380db019e 0xaac54482eb03e6)))) (q (q (q (w 0x2554051c84900c3 0x6d4014891911ee 0xa6008847305be 0x7c19090cb002d) (w 0x30346c88e7301f2 0x110c34780290946 0x46a00fc021002e 0x6ac2bd8069048e)) (q (w 0x101432c812d0c06 0x52c4388c73034e 0x2154492896105d6 0x88c1618955121a) (w 0x106474482cb14fe 0x3ce42d986770ac2 0x18b41618c0902da 0x6d4228868f003e))) (q (q (w 0x11cc01082df002e 0x3b3c6f1401f8022 0x3a2409986330472 0x60c53540298022) (w 0xa6008802920ae 0xa9404d8bd30055 0x5c0da86df064e 0x4400f847305be)) (q (w 0x5442884188137 0x26c316816d0b66 0x6d4347801f0b7a 0x8405380110042) (w 0x86008817a803f 0x8601087a10331 0x26e25081c70886 0x7c0e384a10041))))))) (q (q (q (q (q (q (w 0x239a00fc0170886 0x14cc29880131806 0x300c0094021803e 0x32600f85330a62) (w 0x15ea069cd5b188d 0x9143eb82f11856 0xbb433687230486 0x130c06989610ac6)) (q (w 0x32c06d80cf098a 0x21c42a381b31afa 0x11446c9896b0a96 0xda42988533002e) (w 0x255427e8855121a 0x2a2073c01f0a5a 0x121c1af81d11b72 0x39c161816d1ade))) (q (q (w 0x14c400b80f30296 0x1b7c23982df0a66 0x2a600f80210192 0x8605480a70041) (w 0x318c46382d110c9 0xaac1cd82eb05e2 0x7cc2038c168153 0xbc4463854b0a6a)) (q (w 0xf1c41f82ab05d6 0x8429985310026 0x13f4671847305be 0x338c05440c9803e) (w 0x13f40648013078e 0x8400f85330a62 0x28a054c47305be 0x7c29680a911ee)))) (q (q (q (w 0x28e23982df0042 0x237a054c2c317e1 0x2a40f881f70fe2 0x24cc44083db0ece) (w 0x206c62d8799044e 0x318c16f87f911ba 0x4c1ab83c708e6 0x234400b85330a62)) (q (w 0x152c202833119a6 0x338c438801f09fa 0x7c051802109fa 0x4c1ab8b908043) (w 0x5c00f85330a62 0x2a4010883c8153 0x28c05380a306d2 0x7c051852d04ca))) (q (q (w 0xb44368808a8043 0x231c4b882f105d6 0x22e19882ab18c6 0x152c0458c031249) (w 0x14c400983c709fa 0x23ac00f88430a66 0x35ba045c021123e 0xb1c1cf40a382da)) (q (w 0x11c4065811b00d2 0x128c27e854b080a 0x14cc29880130636 0x22e0458017003e) (w 0xfaa054c0e11a19 0x110c6d480210116 0x14cc2988013002e 0x1a4550408b803e))))) (q (q (q (q (w 0xb1c17989f50392 0x8404589190946 0x14cc29880130a5a 0x128c17e8017003e) (w 0x14b4010808b1232 0x35ea00fc017003e 0x2a6c3a88dc91a86 0x1b411f850b1996)) (q (w 0x101c1bb81428117 0x4ec42b40c98a96 0x4b61fa884481cf 0x351400f897701cd) (w 0x4d416f808a81cf 0x54c6a284730a1e 0x322045c0df0236 0x1b4073808b152e))) (q (q (w 0x37c0a9811b00e2 0x4b449c408b803e 0x22c4778931003e 0x23ac1fa88428117) (w 0x22c00f8927123e 0x3261c78ca88117 0x39e11581c50c39 0x4b653a8e990e89)) (q (w 0xb417582a71209 0x4d60178a448267 0x1c4c09083fb1379 0x1d0408341218022) (w 0x33247b882ea8277 0x23a451382df0266 0x234423988df01be 0x40ac12c81ef0242)))) (q (q (q (w 0x50e008800f0e26 0x3220a9c50b0b55 0x44161860d0ace 0x137c0a188e48193) (w 0x3846bc416989aa 0x93c4af830502be 0x5be06f8e75176a 0x3dc43a28cc90e3d)) (q (w 0x3eac01682eb054e 0x5ce06f890912de 0x2f840998cad05dd 0x25f40b982d301be) (w 0x1e643f181690126 0x137c0a1896f1212 0xb4c0a9801109aa 0x5a4049897d02e6))) (q (q (w 0x135426f81431246 0x6bc09641338022 0x93c78a8134825b 0x3eac4be4135976a) (w 0x135426f81430126 0x4d20b9c01102d2 0x13545d187451d82 0x33f209ac02d09be)) (q (w 0x142c429854b07ce 0x25f4484896f026a 0x4cc06f83690126 0x5a426a84df0286) (w 0x18843ff41358022 0x4b44b48cfd02da 0x137c26a88530a1e 0x24c4be890912de)))))) (q (q (q (q (q (w 0x54c00880df005a 0x25f40998173026a 0x13540a181690126 0x4a096c01109be) (w 0x195c33b863707b2 0x300c36a41338cbe 0x4d6008868f0436 0xa9c760882d0b55)) (q (w 0x142c3dc87b7151a 0x24244b787a909f2 0x248c671880a8287 0x214c16a8a0a82a7) (w 0x16b20b4c13512fa 0xa9c14e809f0c4a 0x243c51c81530dda 0x214c16a896f0a1e))) (q (q (w 0x322a04fc13512fa 0x1bb4153829d03ee 0x143c16a890f1472 0x50c1d0809f10a6) (w 0x25f409786bb02d2 0x239204fc12d026a 0x4b449a809f0466 0x96453d88d6813f)) (q (w 0x27c096871303ea 0x4b64ce8852813f 0x27c417813512fa 0x4d412c81be826b) (w 0x15a40604143813e 0x35fc6d5879f0026 0x82c52a80f500ca 0x2b4c6a580c18886)))) (q (q (q (w 0x1a240a18443094a 0x27e04f8135001e 0xb7437a86f9066d 0x68c2ba40f58022) (w 0x2c8c6f186f70de2 0x25d209ac68f0476 0x8ac2c4824b019e 0x57402181891e5a)) (q (w 0xf5c2b480f5026a 0x25bc62380d307b6 0x248c4bd82ab1212 0x3d629985310daa) (w 0x5740c48b0b1e59 0x3d406580e910a2 0xaac36a848b04da 0x3eca07ac85312f6))) (q (q (w 0x298418e802907c2 0x50e3478260826b 0x1acc0b0819f11d9 0x158c2e081350286) (w 0x2da4136895f0ad2 0x24244b7800d01de 0x3649189690886 0x298401481cd01d9)) (q (w 0xb44166800d1686 0x214c07a8a7f0596 0x1394484896f0a82 0x248c417893509ae) (w 0x27c4bd84e109d2 0x2b40a9400d91ca 0x18f40eb83dd07ae 0x5ac02a80630472))))) (q (q (q (q (w 0x7445a18d2500ca 0x1a3c27e86d50a66 0x3272014c011046e 0x29fc16580291a96) (w 0x110c41788e5001a 0x1384274897d126a 0x23b2006c09f12f6 0x26540938a7313da)) (q (w 0x4422184a310fa 0x10646488de28053 0x5b46b785b31332 0x1a3c53f82cb11ca) (w 0xa4006862d0586 0x20bc270893512fa 0x3604f897b09d2 0x214a02ac2530b45))) (q (q (w 0x25ec0068063875a 0x964474400d813e 0x62a032c1f5199e 0x3404f806504b2) (w 0xeb412c883c80cb 0x2c9c0068065015b 0x65a006c09f001a 0x1962b385c90c1a)) (q (w 0x35a200cc0110031 0xdc4a6409f8ba6 0x3b615584cc806f 0x340fa8d9709a1) (w 0x49e186822081eb 0x7fc38b81370719 0x254c49a81359a72 0x25ea09bc0f5001a)))) (q (q (q (w 0x3d409b814380c6 0x26e04d897c826f 0x344a98935026e 0x1184491413781ea) (w 0x2a419685bd12be 0x109415e81d7110a 0xd144768a010c26 0x2a6008871719ee)) (q (w 0x89c0198ad7015d 0x240c40588fd028e 0x129c491803381be 0x240c40541538152) (w 0x340a9895282bb 0x3d40a180f5026e 0x22240ae89228287 0x50c4be852d1822))) (q (q (w 0x3d40068953026e 0x50e59b8286826f 0x20bc154852d1521 0x33dc1a2801282a7) (w 0x20ba0aec7170fa2 0x58607a8137025a 0x21fa0b4c2ff08d5 0x132a0b5c0110d1e)) (q (w 0x24d422184a102d2 0x25f40b5897b09de 0x344a9815302c2 0x3607a8137105e) (w 0x109400985c7046d 0x3d614a87a10856 0x4ce683860d0265 0x4de19c834112c9)))))))) (q (q (q (q (q (q (q (w 0x11a46a580bf0181 0x1a5c22184a317da 0x1abc09940bf8022 0x149c295888a8183) (w 0x5861d389348267 0x151c70a8151116d 0x1c442980fb0e5a 0x3408a811b008e)) (q (w 0x20bc06b890912de 0x214a0b4c92312a6 0x5ce006816b997e 0x3423b417b92a6) (w 0x1e7409f8bd48317 0x43840a8833114fe 0x62c06788530a8e 0x5ec4be809312f6))) (q (q (w 0x254c484896f001a 0x5a400888e51246 0x30344fa86d48127 0x45408d80f900d2) (w 0x35c251812d12fa 0x340b088e50d2e 0x4b616380d70552 0x20bc014817312f9)) (q (w 0x5ac4be4029825a 0x24d455e897b0032 0x4b4417800d0052 0x72a00cc9530126) (w 0x4452940298022 0x4b600889068127 0x32a209fc0111909 0x4469741518022)))) (q (q (q (w 0x5a60088fbc82c3 0x40ca0b5c0112055 0x4480641738022 0x62e0088a1682f7) (w 0x8c20cbc0111815 0x4402b41998022 0x67e00881e080af 0x75a0d0c01105c5)) (q (w 0x4419941a38022 0x2060088080834f 0x1262008c01102ed 0x128471b8a4102a6) (w 0x54e00c89350886 0x344728697074e 0x5de41782a901ae 0x5720d4ca2f1269))) (q (q (w 0x24d2099c4a10266 0x248c00c813302de 0xaa400689b282bb 0x26e00c809b105e) (w 0x340ae897b0352 0x26820aec82f0552 0x54c71b8ba10cde 0x248a0a9c019126a)) (q (w 0x26c4bd416f9762 0x257c0b7893502a6 0x26e006882f02ba 0x24d20a9c7170039) (w 0xce00c81350066 0x128407a89b312f9 0x6a41558019001a 0x3404d803312f6))))) (q (q (q (q (w 0x4fc15b40339246 0x129c38b8cf7110a 0x3d611381488137 0x71c49a84a70151) (w 0x2a60bb80190066 0x25f40548a2512f5 0x64019800d1822 0x24ac4f38a6c8033)) (q (w 0x96405688e88067 0x2b444b140a9964e 0x28bc49c40ad9272 0x25fc65f8854827f) (w 0x5be2e8895682bb 0x2a625282290151 0x410412c829b0c4d 0x3dec09f41778152))) (q (q (w 0x2a40bb815d157a 0x239a054c20509a2 0x8a412c88e9144a 0x2b4446b413f894a) (w 0x151a0aec25911ba 0x246c48a80df21ea 0x2a409f815d123e 0x2b6056892682bb)) (q (w 0x4fe054813f02ba 0x5ba094c12911ad 0x7d425282291b2e 0x252c019891882bb) (w 0x2a411484a90067 0x2b20b7c13f02ba 0x5740b78b27144a 0x6400680a9027e)))) (q (q (q (w 0x2b60fa8cce8153 0x150412c81210251 0x48600c80a9015a 0xca09fc20509a1) (w 0x4fc05681f5157e 0x64054800d0242 0x9643c188e6801b 0x6400682591196)) (q (w 0x150412c81288067 0xcc2f38ccf0f06 0x30442688019001a 0x3600c800d0066) (w 0x14a00ccbd51d09 0x5b474b4033801a 0x39f44a240538ace 0x85c4b440a9801a))) (q (q (w 0x344a288530a12 0x46c6e48c30815b 0x353c07e80d70a0e 0x2ac2c483c081fb) (w 0x38c477484e50766 0x2b44a941218d42 0x2ac2728d12815b 0x214c08085090a6a)) (q (w 0x2424056819112f6 0x34491894512de 0x5cc64140ad92a6 0x4fe0b988e48253) (w 0x353c4be882f13d2 0x2b442981010a36 0x576006894512f6 0x6444b4821710a5)))))) (q (q (q (q (q (w 0x574006894512f6 0x2a6054885282bb 0x1b1a0b7c82f01ae 0x5de35089b31cf2) (w 0x39d412781db024d 0x49e1558ab7176a 0x344a28e5110a5 0x18e031815c8353)) (q (w 0x51c0578fd10ab5 0x18c4be871102de 0x1a484b8431044e 0x355a031c0ad0352) (w 0x2512056c5af0e2e 0x3e9a057c00d1f5e 0x344a280ad815a 0x1bfa0a3c4fd00c6))) (q (q (w 0x23b406a86b304c6 0x34ec5c487ad03d2 0x10ac1638223051a 0x57638881990d22) (w 0x18c47290a500d2 0x51c4bd8a7112a6 0x13f441780af12fa 0x2514056897a828f)) (q (w 0x30045cc40ad89fa 0x1eb45c4807d11da 0xb1c0ae828d0446 0x239438881990856) (w 0x51c05686bb09fa 0x2bc4be800d00c6 0x4192019c03312a6 0x189437640ad8552)))) (q (q (q (w 0x1c8c3948763105a 0x1ca40ee40af80de 0x2ba0a3c2ab00de 0xdfc734406b80d6) (w 0x464153829d00d6 0x25a44298101121e 0xda44b789090322 0x2a406780db0066)) (q (w 0x344a2897d00c6 0x2bc7d6897a815f 0x2be006894512fa 0x2bc0b7813f1905) (w 0x19f41c48e4e827f 0x18b40b68f270b66 0x3ffa0aec2c70d22 0xcd40518969132e))) (q (q (w 0xb1c241853512de 0xcc05780cf01b6 0x239408080630152 0x251409f897b10a6) (w 0x3f442fc4033801a 0x2bc01989531106 0x2a406580df126a 0x3412d403380c6)) (q (w 0x1c1c85140638066 0x2a634288e711ae 0x2be2748e3111d1 0x51209fc99110a9) (w 0x24ea03dc07d00f6 0x19dc6cc416f8b96 0x342a941919a0e 0x6a62e08b4c8333))))) (q (q (q (q (w 0x6a446e80c11a0d 0x66411287570302 0x206c0b581ef043a 0x23440fa8d0901fa) (w 0xcc470800f11be 0x30603188db0a0e 0x8740c2817d01a9 0x5ec03d81450372)) (q (w 0x3f60188d551b72 0x35c6a781030159 0x237433780fd1036 0x235425880312146) (w 0x18c46881f50182 0x65a056c03311c2 0x235419e898f0d0a 0x239c05688e90152))) (q (q (w 0xcc00788df11ae 0x3d640a340a980c6 0x32c3fc80ad8236 0x514235804300be) (w 0x35546dc867300f6 0x235425880312146 0x334c29a881b0242 0x18c46881f50a0e)) (q (w 0xcc470800f11be 0x3f658280628183 0x151c27280c70155 0x428c46a8d4101fa) (w 0x2a406088e90d0a 0x3446d88d711c2 0x36019806311a2 0x23a46d3866f06a1)))) (q (q (q (w 0xcc0fa84af1a02 0x2a47f18b268153 0x235c2578d0111d2 0xcc0fa8063001a) (w 0xdb2006c03304b2 0x32054c0631ffa 0xcc12c80631ff6 0xcc00788de801b)) (q (w 0x2ae6a08120801f 0x11ac1d983e106e1 0x1fe405680cb2006 0x5144fa804300be) (w 0xc46aa8db900f6 0x14d427288d50962 0x141c71880ab1036 0x235c47088db015e))) (q (q (w 0x2a4468870d03ea 0x343898719164e 0x23a4007803300c6 0x964019800d0e1a) (w 0x8e4014400d8066 0xce0fd85a2801f 0x17e1ca85ef06cd 0x18e036804f0705)) (q (w 0x2a667184fd0255 0x9635f80250f2d 0x2092055c26912d5 0xa02056c8310122) (w 0x1c446940af8d26 0x93a060c11b00da 0x168207ec993029a 0x2112028c59f00a2))))))) (q (q (q (q (q (q (w 0x37c42241219a72 0x37c69c89388257 0x199c2ce41478196 0x5ee100813c829b) (w 0x536728814d1bad 0x5f646f8d2111b9 0x3fa088c11102f5 0x49a0bdca39047a)) (q (w 0x7e44f2412781be 0x2dcc45a8a750e8a 0xcf42e180b31de2 0x3da0cbc00d00f2) (w 0x2a207bc6630d4e 0x22c49f40a98822 0x24a20ccc00d129a 0x6a6006892b0116))) (q (q (w 0x34401808b1001 0x6d61fa883c8367 0x6ee46d81b991a2 0x235a0dfc1350239) (w 0x239c7a181bf037a 0xda40dd854111b2 0x25b4010893e8377 0x255c0458948837b)) (q (w 0x23a20dfc00d002e 0x70e00688d90042 0x71646c801f11d1 0x21320ddc1bb0385) (w 0x253447f81c387ea 0x57c10a87ee8393 0x1b403887431af6 0x414c08d811500d2)))) (q (q (q (w 0x46413383808397 0x1e746658586839b 0x10340e68dc90fbe 0x2c741828bd1004a) (w 0x21240e580db019e 0x39c53340258886 0x45403480f90356 0x6aa073c16d0236)) (q (w 0x57c12381cb95ae 0x180c4a585610af6 0x43dc36d80530b66 0xb5414d82131f82) (w 0x941fa890f1472 0x724161816d015e 0x7466dc8144804b 0x1fec10a881d20ea))) (q (q (w 0x3194430806909ce 0xbd43628dc111ee 0x2bc0068699004a 0x23a012c1c902da) (w 0x944aa808f921a 0x3dc08640258376 0x3de51c8f9701ce 0x83c0d982271092)) (q (w 0x22c06f9053035a 0x946af81990352 0x9600681bb06d2 0x66647983f5108d) (w 0x6b2012c0251276 0x23fc4b5837901ae 0x29040a18a34835b 0x1c5c09a81ff1c6e))))) (q (q (q (q (w 0x10a20a1c4430942 0x39c40684fd0862 0x84c5f384a120a6 0x50c42a80f31472) (w 0x5b436f84a10886 0x212a073c1ad015e 0x3ce38b884508c2 0x1a4126815f0355)) (q (w 0x84c086811b0cca 0x243c51c82a7053a 0x1c5c00e905301e6 0x3f0436c41ab86d2) (w 0x211448782d50536 0x5b438b81ab01be 0x3dc42a41ab8586 0x240c107880d044e))) (q (q (w 0x6ac49b814b01be 0x6b42a080e71abe 0x409a073c1bb004a 0x101414d8b1d00c6) (w 0x197433e84ed060a 0x8743188329013a 0x1184494816b03de 0x139c38b893d104a)) (q (w 0x1a54479894704f6 0x6b4161816d01ce 0x852012c1bb004a 0x414c08d880f00d2) (w 0xcd46f58cda80c7 0xd41c083f7065e 0x3194407821500d2 0x40040318b1d060a)))) (q (q (q (w 0x110c4bf8957033a 0xb0c0068369003e 0x252201ac45102da 0xb0c01a8947033e) (w 0xda400681bd037e 0x25b400f893e806b 0x24e4230896281cf 0x25fc38b8143003a)) (q (w 0x4434a816d1292 0x6ec012803501ce 0x7616f800d06d2 0x364c47f83030391) (w 0x322012c00d06d2 0x2e4440d85670652 0x1a4c00683690272 0x239c468801d004a))) (q (q (w 0xa6410a8804806b 0x2c46bd814502be 0x127c1d1835f0e86 0x152c50d84fd0932) (w 0x1b4038837b01f2 0x171408d811500d2 0x3482984430d26 0x159c64a80c881ef)) (q (w 0x63a064c94b104e 0x3640698c95001e 0x5b408486930ace 0x11ac1d183f5171e) (w 0x139c06480f70196 0x110c01a816d002a 0x17142de83690d26 0x3e00e8025001a)))))) (q (q (q (q (q (w 0x18bc014837114b5 0x1a540298c9502c2 0x3647a2832511b2 0x251c49e85670c1a) (w 0x342e285bd001e 0x252a007c01d004a 0x24f201ac95500ca 0xd4045894700ca)) (q (w 0x17141b4800f0352 0x3e00e8025001a 0x341432f86b10345 0x38dc09986511cae) (w 0xda418887171742 0xec47340358b7a 0x342de80350077 0x326293801280cb))) (q (q (w 0x201411388fd1d56 0x42427389031052 0x54c5c98b9102da 0xda418887170d26) (w 0xec00685c50b7a 0x34012800f00ca 0x4002007c01d0b7a 0x3ca2012cb8d033a)) (q (w 0x24f46b28e1f07f2 0x9400f86ad0e12 0x25fc0108946804b 0x7f404589568043) (w 0x840128451002e 0x8600685c506d2 0x964bf801f128d 0xd400f81531719)))) (q (q (q (w 0x39c01080250622 0x3a010c369001a 0x3e00e802105be 0x3400781930e5d) (w 0x8602988e6803b 0x239c0518335027d 0x11cc05582c312fe 0x19dc1414035801a)) (q (w 0x171c3d680a50026 0x8401a89550e22 0x744bf868d0c5a 0x11cc0c980ab0586) (w 0x3e0068369001e 0x315a00ec6b913b9 0xb7c0bc40218f36 0xd41d6883e806b))) (q (q (w 0xd447b8058806b 0xa2c41e4035801e 0x2e9a01dc00f11a2 0x8ac1178de31b92) (w 0x2f9c45a824b0ec6 0x20fc40c82cb059e 0x213422184a102da 0x166155890f05b6)) (q (w 0x2112032c6a1024d 0xaac48782df00b2 0x13c1c0405980ca 0x15dc6e485c5204e) (w 0x93c3b18289045e 0xf4c16d88b50496 0xaac4d986a115fa 0x164423408b801a))))) (q (q (q (q (w 0x3c01d82ab121e 0x146c00e4035806a 0x38644a7401d8202 0xbe400e403b8bea) (w 0x5e4424401d9d1e 0x359c47b40599656 0x20b202cc01d00b2 0x22c83680a3918e)) (q (w 0xf4c5958819059e 0x1a8457e82ab1366 0x7402c8541107e 0x215a00ec00f006a) (w 0x2a201ac847003e 0x7c4ab405980e6 0x23cc03040739276 0x25dc03040a59282))) (q (q (w 0xd4052801f1222 0x29600e800f001a 0x26442848f170231 0x645c340a98202) (w 0x1e7406d80cf0782 0x438414f80198766 0x23fc4a68d410e76 0x18a069cb2b0556)) (q (w 0x1cec87088e90032 0x255c0ca8d41033a 0x660698b2b1222 0x34c40d284750701) (w 0x33c84c8a7d18ae 0x10b43bd85890196 0x6dc11680791dce 0x438401581f30b8a)))) (q (q (q (w 0xbc46a0873b118e 0x3459582ab14fe 0x12ec00c80171092 0x3c00683690d32) (w 0x660528473003a 0x15a00ec01d10ad 0x1eb433b86390446 0x20f40b680530b66)) (q (w 0x1a3431687110b8e 0x6442682c3003a 0x1dba00cc00f0d76 0xbc446380cf05a2) (w 0x268c0368c6305d6 0x4047288e7d0d72 0x29400782ab0032 0x135c010804a801f))) (q (q (w 0x8b4773842d0ef6 0x7621283748033 0x158c3f88bb705dd 0x1d443b68f570432) (w 0x343b1875f1cd6 0x12e11e8c928043 0xa7411780bb0041 0xb7c1fa80c10e86)) (q (w 0x1b47cb811520a6 0x170c025811b00e2 0x13f461f4021801a 0x168c22184991cd6) (w 0x351447988ef0d2e 0xbdc46882fb0d8a 0x3e4036804b0042 0x1a6408a811b1f2e))))))))) (q (q (q (q (q (q (q (q (w 0x8600682df0b86 0x440983930e81 0x170c6e48117020e 0x2112029c751001a) (w 0x15e42a884903fe 0x3d5c14d89c70216 0xc002822f051e 0x1cac3a8875900a6)) (q (w 0x3c2e187670ec6 0x1ed402b4005801a 0x198c353829b012a 0x1bb437482e90cc2) (w 0x170c312823d05a6 0x3c16f81390042 0x8416f8005001a 0x16423800f005a))) (q (q (w 0x14e00685c302f5 0x15e408813510a9 0xc1442a8f3701e5 0x212402b88451d66) (w 0x15e006800f0b86 0x251c49d827b117d 0x141538f1500ae 0x3416f813900a6)) (q (w 0x50a002c00f0042 0x23bc2d1869702fe 0x23dc6a288f3121a 0x1417b88d105f6) (w 0x3400785c30042 0x1e3418c40058dbe 0x20b41dd81cd019a 0xbc417581a5059e)))) (q (q (q (w 0x12c06780db01be 0x3416f83f50b86 0xd04176813c8043 0x1d8c3c687291b92) (w 0x8414e8f7100a7 0x33c06d80df05be 0x8600685c30096 0x37cc2d08373177d)) (q (w 0x1b411287570302 0x46202bc00d0b86 0x92433480570082 0xa9c10482f1039e) (w 0x36c16f83f50042 0x342e1804b019e 0x1b144fb88f28043 0x1a642a081a90042))) (q (q (w 0x37c0658369001a 0x1ca41a0813c8043 0x20b40d280cd0f1a 0xbac17882d3059e) (w 0x37c00680418b86 0x1d9a02bc0cf01b6 0x12c029c5c300a6 0x18e14e800d0b86)) (q (w 0x36c06f82df00ae 0x132409b4057819e 0xdbc1b986e507aa 0x35646f9811f0b42) (w 0x1d5c3a3811909ea 0x89439187430f72 0x37c00685c32006 0x25606780d701b6))))) (q (q (q (q (w 0x19ac04a834100a9 0x74c12486650cd2 0x824178821f039e 0x6bc0d885c305be) (w 0x15c00682a7121e 0x15600780050042 0x243447781351039 0x8402a88f711e6)) (q (w 0x3c00280df01ae 0x1c3ac89c6800b 0x22c3b1828905ee 0x20c2e18079116a) (w 0xaac4d98ed307a6 0x314c0294021801a 0x33c06d80650106 0x14463800d0042))) (q (q (w 0x39aa010c00f05be 0x35242d1822d118e 0x8417b800705f6 0x170c16f80050106) (w 0x2522002c00d001e 0xd400640219906 0x1d4c1c985a080ab 0xbbc39481f103ee)) (q (w 0x3fc2ab80fb010a 0x46c036807100aa 0x15600685c3022a 0x15e006815712ad) (w 0x140078f9700a9 0x250400f897680ab 0x186030803480cb 0x34002806500a9)))) (q (q (q (w 0x23cc00f891080ab 0x7cc16680528117 0x25600682f105d6 0x3e1c4b1860d02a1) (w 0x311c113826b060a 0x20cc0ce8059101e 0x170c00f86970886 0x7bc01080a5801a)) (q (w 0xa6c14e824700a6 0xd406f80cb012a 0x7141b48541037e 0x4e401280db019e) (w 0x8600680650116 0x60c04383f71bc5 0x7c052883312c6 0x379445f4035801a))) (q (q (w 0x21d411580351292 0xbc416581cf0492 0x84153821f0412 0x4e41b48541037e) (w 0x37c06580650116 0x8600681c5004a 0xd6006801f028d 0x2524412817313d1)) (q (w 0x7140108057006a 0x1940458139004a 0x22c02a8061001a 0x34007800500ca) (w 0x861b288e6800b 0xd642a80911089 0x2cb42e1800b032e 0x14e006833d06d6)))))) (q (q (q (q (q (w 0x10600680630081 0x21d433581111bad 0x87c17881cf0492 0x36c6608041054e) (w 0xcf41b585c30016 0x4f2020c053001a 0x1d4c38e878d00da 0x13400d40538e9a)) (q (w 0x19ac66285a31bae 0x170c0b3824d0cd2 0x136006833d06d6 0x19a4662801b0b45) (w 0xbc127824d0566 0x170c00080710702 0x3403c833d06d6 0xbe15983608037))) (q (q (w 0x56400d8053009a 0x170c005833d00f2 0xd200dc00d1982 0x170c005801b0112) (w 0x66a00dc041001a 0x199c21e83ef0066 0x170c5aa8dd7165e 0xce0068cc1067a)) (q (w 0x40c088822505cd 0x10400d80db0066 0x342e1800b067a 0x1f9445a862a8037) (w 0x1e40fd875d1cd6 0x426466285a31ede 0x1c17d80bd1ad6 0xcf41b5801b0752)))) (q (q (q (w 0x3400785c3000a 0x25ac01b882a800b 0x8b4151824a801f 0x454023811a8037) (w 0xd63348fd68067 0x45408d803304ed 0x258c00f893c806f 0x4540658bec8083)) (q (w 0x127a026cc6d01f2 0xc1404f83991c76 0x2ec125845d0536 0x8fc07c8743045e) (w 0x46c08a803300d2 0xb0c026884501be 0x2bc421885506aa 0x1361fa81c3108e))) (q (q (w 0x245406f810f1085 0x249448c8821026a 0x3145a0807a80a7 0xb0c41e8849094e) (w 0x3f0487b405586aa 0x26c46d816d0ffe 0x243c16a82130536 0x15616180551472)) (q (w 0x239c0e3816d00b5 0x4e4029805512aa 0x18c404940538586 0x15638b835b1cde) (w 0x84c14d90f70cb9 0x1abc4238a39121e 0x1c5c50e80550026 0x24ec0b686950856))))) (q (q (q (q (w 0x245c4a3882511b2 0x13400782c300a6 0x43da007c0050272 0x1ffc33b88330126) (w 0x5b40e084e7060e 0x1a4c4938355038a 0x3407382c3003e 0x1345238948809b)) (q (w 0x3c012800d01ce 0x3e16f8005001a 0x351403d81a111dd 0x23ac47983551682) (w 0x1a6446888ff0d8a 0x2ec061404d801a 0x8fc3a1822f1af6 0x37c4c2811b008e))) (q (q (w 0x3a02ac84500a7 0x2212007c005009a 0x1c5c09a838d01ea 0x15e22185bd0132) (w 0x16e0c6828502b9 0x25fc09c80ad0042 0x2ac0c3873d0e5e 0x11cc07280bd0326)) (q (w 0x3e0068005001e 0x128c0d0807d07ed 0x2fc40d406198da 0x1b609780be80c7) (w 0x1d2038c0e505bd 0x3d5c03ac5630e72 0xdc083806f045e 0x1cac3ca87510eb2)))) (q (q (q (w 0xcc3b387630e6e 0xb47cb81150236 0x2fb44214033801a 0x11cc02580330196) (w 0x237201bc3f5000a 0x36e43cf8145193e 0x110c03184a31aaa 0xfd401b85bf1086)) (q (w 0xde002800d0272 0x327c0318d5503a1 0x234436288eb00da 0x1c434c8443006e) (w 0xde0068005001e 0x11cc025812b0065 0x1c401b8d5f07ea 0x154002800f001a))) (q (q (w 0x11cc01b8d5f07ea 0xde006800500e2 0x1dd464f8db9034d 0x41202ac4430946) (w 0x8bc05d8d7b010a 0x11c02987430066 0x261408d823f011a 0x20cc02a893901be)) (q (w 0x22c49381c50272 0x11cc00f8071006e 0xce006800f000a 0xde00680910331) (w 0x11e48b836d1229 0xdc6af83f50899 0xde00680710066 0x2522029c0e51281))))))) (q (q (q (q (q (q (w 0x8404880ad0252 0x15600680530272 0x152031c01703f9 0xdc031809111e6) (w 0x1e8a019c00d0066 0x3406f804f007a 0x1ac09d8112806f 0x434028872b0dca)) (q (w 0x19a4117823d105a 0x6c47882eb0cca 0xaa43be8a1f133a 0x28e200dc2df01ae) (w 0x46c083806f0432 0x60008003022a 0x1446f986230691 0x1d9c39580008007))) (q (q (w 0xb7c016875f0eda 0x1d0486185a28003 0x19a41178729009e 0x1c9c3a680011eae) (w 0x3e5c01682df0ece 0x1d9c3ca80028003 0x2001c75f0eae 0x4944a5403d88e6)) (q (w 0xa6c6f040559232 0x34e44968845121e 0xf601e80cb00aa 0x13c08b80490f45) (w 0xb478a8003188a 0x158c006847305be 0x3e1c18a857a8093 0x158c7b882470f1a)))) (q (q (q (w 0x21240658120809f 0x12406d804f121e 0xcc23982df007a 0x1ef201ec005001e) (w 0xfa43b885210f26 0x28e433086a70b3e 0x8f416986e90dda 0x3c5400140498c4a)) (q (w 0x42b180370007 0xf406f8001841e 0xcc23982df0092 0xaea01ec00f000a) (w 0xa02ac4ad0626 0x271a001c563005a 0x1d5c3c883710d36 0x32c112846b13da))) (q (q (w 0x10c02a893d0006 0x36e419d807b028a 0x6c4948825095a 0x3445e8053122e) (w 0xe025800d1582 0x606f80490001 0x14c45e800300ba 0x3c019800d007a)) (q (w 0x4cc02b4003800a 0x1c409c401b838e 0xa94495403d801a 0x6e250801a8087) (w 0x26c024c21d02d1 0x6c48a8823125a 0x165c0218717007a 0x16fc2de80050066))))) (q (q (q (q (w 0x6e007800d0006 0x6c01ec0df00cd 0x3400185bf000a 0x12478e401b801e) (w 0x97c02387ed0e2e 0x22f445f827b0122 0x3400185bf0036 0xe002800f0066)) (q (w 0x23dc47981c711dd 0x3405e88eb1a8a 0x10e13f89168037 0x14019801b0005) (w 0x255c0e389388007 0x56a023c01f124e 0x1c2c21585551806 0x10c04884ad1292))) (q (q (w 0x340238063117a 0x1f94751862a8087 0x1da402881750f6e 0x38c01b80850ece) (w 0xf47cb85bf0ac6 0xdb4032801b0272 0x10c06f800d005a 0x3c00280330006)) (q (w 0xc4b9808e8007 0x25cc02288548037 0x24940e3833e8067 0x6c002893712aa) (w 0x16fc01e40378006 0xdb44b9890d0002 0x3c00d8037001a 0xca000c003000a)))) (q (q (q (w 0x401288550a12 0x6e006800f0006 0x13c39181411cd1 0x1544b082ed010a) (w 0x39f46ce8069019e 0x255442a81011ca2 0x243400289250036 0x5c193836d12e6)) (q (w 0x4012859712fe 0x6006800f0006 0x2cac0bc8d670099 0x249a001c001000a) (w 0x2092007c917003e 0x24e200dc833003e 0x2522012c01f00c2 0x714012816f00b6))) (q (q (w 0x39c007801b157a 0x45388541000a 0x24e200dc003001a 0x57441e4025802e) (w 0x210c019c84d10ae 0x6dc03c80cb006f 0xbc446381f305ca 0x941558a7f1656)) (q (w 0x14001801b032a 0x3572001c00d0002 0x20fc0bc401b8626 0x6201ecb2b075a) (w 0x1042df85630e72 0x13940af86030036 0x1dec773842d019e 0x34012808b00f2)))))) (q (q (q (q (q (w 0xac2df80748033 0x1d9c3af87950eae 0x7cc01e800f0032 0x29fc59582f1118e) (w 0x400282ab157a 0x5e200cc00d0006 0x6e2a08d670076 0x152a01dc4e51c69)) (q (w 0x46201ec50506ba 0x2c4c1e086671fd6 0x135c01d8fff2006 0xf406780db09ca) (w 0xec2df802a8077 0x19b2015c00d1656 0x1a9401582f905f6 0x6dc11680790ef6))) (q (q (w 0xbc446382e503e6 0x6c1558a7f1656 0x400280030032 0x661a788468007) (w 0x6e28f8605185d 0x31ec23e81030695 0xae1d58511087a 0x212c40c906d0169)) (q (w 0x2dd43508b2b107e 0xaac4d98ed307a6 0x2dd442280cb1b6a 0x2dd4421800d00ba) (w 0x1ee401584f28077 0xb401787690f2e 0xb6c595805d0076 0xaac4d98ed307a6)))) (q (q (q (w 0x57c0e5402b801a 0xc2408e821311fe 0x4bc06b8a8f0272 0xae5958fe70056) (w 0x23ac01dc6871221 0x231c1f9821311fe 0x2cac1558c631512 0x32c01b80cf01b6)) (q (w 0xde006805d004a 0x1ec0a28b771099 0xcc40880ef01d2 0xec47f4033895a) (w 0xcc54781390426 0x9401b8e7d1086 0xce0068b2b00ba 0x5c413805b11b5))) (q (q (w 0x246447b89570272 0x2cac0158033129a 0x140008003001a 0x158c01a80dc8057) (w 0x20fc42582ad02ee 0x165c0068b2b0556 0x12b46da8471060a 0x2cc5ba88450196)) (q (w 0x3402e82ab1366 0x28c4c3403381ae 0x23ac0bb906d0a22 0x2cc59580d70066) (w 0xaac4d98ed307a6 0x234a019c00d00ba 0xd61d7851106fe 0x1d147ff80071be5))))) (q (q (q (q (w 0x58c3ab85bf006a 0x1d7c1448669045e 0xb4017824b049e 0xf4c05980831656) (w 0x3415589b31da6 0x1c0198848800f 0x35ac1f9400796ea 0xaac6318101118e)) (q (w 0xce06780db1656 0x215c2fc87a10721 0x210c01ac883095a 0x17401280cb0066) (w 0x1adc8174037801a 0x11f400981a309fa 0x119419a835301aa 0x27d46ef839d0312))) (q (q (w 0xb1c215807b028a 0x2044256833b01d2 0xd64218035107a 0xbdc1d485bf0ae5) (w 0x57c01a813904be 0xbc125824f0cd6 0x9401b802d1cfa 0x3459582ab00ba)) (q (w 0xb40198848805b 0x4001802b000e 0x1c0169091000a 0x400180050056) (w 0x6600c8842800f 0x1400c402b875a 0x220c0ad85f88033 0x3c02380251292)))) (q (q (q (w 0x140068019075a 0x32c00380030002 0x3b4039401981be 0xc000800d0032) (w 0xb6c07e4019800e 0x2adc5da824f0aee 0xaac508802f05be 0x6400280070056)) (q (w 0xaac00184cd0002 0xc6c0ad402b8002 0x1eb42fc801100be 0x71c163842b0062) (w 0x71c4a481c5095a 0xbaa008c00d0d76 0x4540178a110aae 0x5c49c88570556))) (q (q (w 0x22c00780730022 0x1c00c802b00ca 0x400680050006 0xc0429580c88003) (w 0xe253807f01d6 0x377c5bb83210289 0x1625682c700f6 0x81c1138a030291)) (q (w 0x12b400287ad0026 0xb1c2e387110d0e 0x2046b240058062 0x1c440b2841b0a5e) (w 0x363888f80800f 0x342007c00105ad 0xd0c6ad80290002 0x159c2cd81e30652)))))))) (q (q (q (q (q (w 0xf32008c0010d26 0x29c01040198002 0xb600080a68057 0x8740c2807703cd) (w 0x8c0e6402f8002 0x1e743a58dc90246 0xb3c70a8bc50766 0x51405883f505d6)) (q (w 0x1643fc86cb005e 0x71440d88db1b9e 0xb446888d511be 0x3c36d829b025a) (w 0x19dc2b083050656 0x446cc834d0ce2 0x244099860d01c2 0x43cf844302e2))) (q (q (w 0x4015801900e2 0x460008272801f 0x3c016802391ca 0xae0008038801f) (w 0x5c438b80e10321 0x3c4727402f8002 0x3c46da40338002 0x23840dc40358002)) (q (w 0xee0e2803791b6 0x28a401980971035 0x2344007831f0626 0x20f2019c00102e2) (w 0xcc01ec8d50152 0xa22019c8db0076 0x26cc76984f1043e 0x2dfc467403b98a6)))) (q (q (q (w 0xcc46c86cf0d76 0x10600081c5001e 0x18c414d899904b9 0x180c0148ed315ee) (w 0x15ac46f817d01b2 0x5c407882b9001e 0x237a021c00101c2 0x384003883d0112)) (q (w 0x23a401a88d511a2 0x20f4063814c806b 0xd2022c47311a2 0x2fd401d4035a13a) (w 0x206c35d8a8f16fe 0xee007856b0d42 0x384003804511bd 0x235401a803b11d2))) (q (q (w 0x10c5bf40358062 0x1c30188e91da6 0x16f42e18dcf02fa 0x10401888d5006a) (w 0x3c35d856b02e2 0x1b4a003c0010066 0x1a007ce7d18c6 0x440008039005a)) (q (w 0x26cc0138a5e800f 0xb0435440278002 0x5c46b88e111d2 0x71447081b48063) (w 0xc600388d10062 0xa6c0008a59029d 0x4401888e48067 0xd6000825c8063))))) (q (q (q (w 0x1d8201cc00101e1 0x44da403b8002 0x10e00089de8083 0x62a022c0011399) (w 0x415c40478002 0x12e00081708093 0xc3a000c0010405 0x261c4f282a1055e)) (q (w 0x13ac0f2404d9462 0x180c5248034809f 0x19c433a858f1c2e 0xcc51e4035800e) (w 0x318c027403389b6 0x237c41e87f905aa 0x206c46880b90006 0x384025802709de))) (q (w 0xc446d802f11ce 0x29d2001c00711ae 0xb545a789e518c6 0xcc468883d0d42) (w 0x12c01384eb0d42 0x236c01788e701c2 0xce00388d70062 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,139104060448925),(1,1031442525658202239),(2,9408974511706662936777),(3,1876181),(5,66527433515093),(6,631425590922509368911141142732),(7,2535563670041359057637373431226374),(8,249),(9,14631420108),(10,76170886749221838834835561),(11,17114497145),(12,2064508),(13,4612235514763444789325),(14,15101280465),(15,17114521721),(16,117659959001209),(17,1491064),(18,116556689252436),(19,70126146885094417374085205),(20,12483674284),(21,2031736),(22,183),(23,16980418785),(24,15369420897),(25,125906296234087),(26,74659729681887829607555194),(27,15033876607),(28,14295474325),(29,218256950845458),(30,109963377385559),(31,16711950551),(32,1867876),(33,139104999973021),(34,17181941947),(35,17181941934),(36,102815344337044),(37,1876133),(38,38388006936220543708807214),(72,139102516093015),(77,9335097460120071250096),(78,77380329293848260450754628),(80,31435797935129352936636445),(91,477438191860375583),(108,15504023725),(112,1908965),(152,40878588658345833780018002468898635924),(170,468429893160804397),(172,311998673296354778566795796546),(182,15503646887),(209,1523889),(226,100064014835798),(255,1139534415213011132),(275,1450129),(298,963886880704634976),(353,1908967),(355,1908937),(367,876630),(374,66527366520839),(404,135255434215599),(546,6715177851064324644936),(551,120411020501140),(698,77380550686333686760734917),(739,140203236532443),(930,262470492037476332793191841836),(945,1783483730447679532),(976,140202833805519),(982,9408974512256620175567),(1089,1013427027905683604),(1159,8523317279),(1219,69827377741886),(1266,69827377872958),(1302,486445391383535689),(1308,8523218975),(1351,8389001245),(1362,1026930678417760325),(1418,1153052362061488304),(1466,69827377684511),(1471,138550680191037),(1480,1026930678418055273),(1530,69827176046639),(1531,468430992873848879),(1577,8523849787),(1585,8389091359),(1700,69827377520690),(1741,9298194966416557285481),(1800,563003284634443793),(1803,70126147164364328548991125),(1918,68727664844845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2715732 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xca470b80490051 0xcc46f856701b2 0x13bc40d8003006a 0xbc47386a1004e) (w 0x1c46b804b01c2 0x8a001c03111b6 0xc4003800304aa 0x23a400b80228007)) (q (w 0x24d2001c0070006 0xb40014007804a 0x2401d8d488007 0x8e01680368013) (w 0x2392012c0030081 0x1140d140278042 0x16fc00d40298136 0xfbc28a804d0e8a))) (q (q (w 0x28e44f2898717ea 0x1a8477e8c5305aa 0x26c00c401b804a 0x1c5c022402f858e) (w 0x84c0d18a3910aa 0x237a017c023005e 0x19bc301809d145a 0x206c0218001008e)) (q (w 0x235c55288d50142 0x1c5c0ff802d11a2 0x8c487829b0032 0x20f2000c003004a) (w 0xbc0008019805a 0x540b68d9a8003 0x5600185bd11ce 0x2e42014c7170051)))) (q (q (q (w 0x16f400a8029005a 0x600180230002 0x6c5fa80090ec5 0x1a8477e8a3918c6) (w 0xb7c0008019004a 0x401688d88003 0x2600889448003 0x8c01f80010055)) (q (w 0x82000c0010012 0x4239883d16ea 0x6008802b005a 0x712004c00311b9) (w 0x11cc01340158002 0x239200cc8e5002a 0x2dc41e401b802a 0x1e84009402191c2))) (q (q (w 0x23542568883089e 0xe447488d102b2 0x4e01088db0002 0xbb40aa800f1079) (w 0x206c5bf8a8f17ee 0x2c00388e10026 0x1aec2b188d10b7e 0x400d80090032)) (q (w 0x23a2003c02d11ca 0x89c32c40018002 0x101430182c30c5a 0x38442a686cd0ff2) (w 0x236a004c2b109d2 0x5c0488005088a 0x237c01388e106d2 0x400a801f000e))))) (q (q (w 0x1eb42ba8130800b 0x236c38885c7003a 0x7c161862d007a 0x5c01c868d0122) (w 0x237c00a881b0006 0x2e0028001000e 0x171c00e8b150019 0xc161862d0e22)) (q (w 0x2454788db0426 0x237c01388d50016 0x7c00a8091000a 0x23940038001002e) (w 0x11005a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z191 u76 76),Z4003,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1452 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z519 12),Z4090,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2385,Z3261⟩,⟨(R (R Z957 u20 20) u27 27),(R (R Z1842 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨Z35,Z3949,Z35,Z35⟩,Z1220,Z2048,Z2806⟩,⟨⟨Z359,(R Z4023 u20 20),Z359,Z359⟩,(R u32 Z1504 32),Z2250,(R u57 Z3106 57)⟩,⟨⟨(R Z643 u5 5),Z4109,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1753,Z2404,Z3319⟩,⟨(R u92 Z1023 92),(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨Z87,(R Z3968 u79 79),Z87,Z87⟩,Z1293,Z2086,Z2858⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1544,(R u37 Z2278 37),Z3168⟩,⟨⟨(R (R Z745 u16 16) u143 143),Z4127,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,Z1775,Z2435,Z3417⟩,⟨(R u85 Z1065 85),(R u101 Z1896 101),Z2650,Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3985 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1370 92),Z2145,(R u57 Z2923 57)⟩,⟨⟨Z478,(R Z4059 u27 27),Z478,Z478⟩,(R (R Z1600 u79 79) u96 96),Z2341,Z3226⟩,⟨⟨Z901,Z4146,Z901,Z901⟩,Z1813,Z2488,Z3519⟩,⟨(R u85 Z1104 85),Z1958,(R u120 Z2686 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3913,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1168 85),Z2018,(R Z2776 u56 56)⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u85 Z1478 85),Z2202,(R u121 Z3028 121)⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,Z1724,Z2389,(R u120 Z3292 120)⟩,⟨Z970,Z1846,Z2583,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1229 u96 96),(R u120 Z2053 120),(R Z2829 u56 56)⟩,⟨⟨Z396,(R Z4027 u20 20),Z396,Z396⟩,(R u32 Z1512 32),Z2255,(R u57 Z3118 57)⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1757,Z2411,Z3325⟩,⟨(R u92 Z1030 92),(R u37 Z1878 37),Z2626,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3972 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u120 Z2890 120)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R Z1548 u96 96),(R Z2299 u173 173),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z4132,(R (R (R Z824 u76 76) u79 79) u96 96),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,Z1787,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3446⟩,⟨(R u85 Z1073 85),(R u37 Z1906 37),(R u120 Z2674 120),Z3774⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R u92 Z1376 92),(R (R Z2164 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z492,(R Z4064 u27 27),Z492,Z492⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2345,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z920,Z4151,Z920,Z920⟩,Z1818,Z2537,Z3525⟩,⟨(R u85 Z1109 85),(R u37 Z1969 37),(R u120 Z2691 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3940 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,Z2029,(R u120 Z2792 120)⟩,⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1487 85),Z2214,(R u121 Z3038 121)⟩,⟨⟨(R u12 Z567 12),Z4101,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1729,Z2394,(R u120 Z3298 120)⟩,⟨Z981,Z1853,(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1256 u27 27),(R u120 Z2057 120),(R u120 Z2839 120)⟩,⟨⟨Z406,(R Z4032 u20 20),Z406,Z406⟩,(R u32 Z1516 32),Z2263,(R u121 Z3138 121)⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z4118,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,Z1762,Z2420,Z3351⟩,⟨(R u21 Z1046 21),(R u37 Z1885 37),Z2641,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1316 92),Z2117,(R u120 Z2902 120)⟩,⟨⟨(R u12 Z463 12),(R Z4051 u27 27),(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 Z1561 32),(R u101 Z2322 101),Z3193⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4136,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1797,Z2478,Z3491⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),(R u120 Z2678 120),Z3800⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3995,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1424 92),(R (R Z2169 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2349,Z3240⟩,⟨⟨Z924,Z4157,Z924,Z924⟩,Z1824,Z2551,Z3551⟩,⟨(R u21 Z1130 21),(R u37 Z1974 37),Z2700,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2043 120),Z2796⟩,⟨⟨Z333,(R (R Z4018 u20 20) u27 27),Z333,Z333⟩,Z1496,Z2219,Z3052⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z4105,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1737,Z2400,(R u120 Z3307 120)⟩,⟨Z1016,Z1867,Z2600,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3963 u20 20) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1274 121),(R u57 Z2070 57),Z2849⟩,⟨⟨(R u1 Z420 1),Z4037,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1532,(R Z2273 u76 76),Z3155⟩,⟨⟨(R Z719 u110 110),Z4123,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1771,(R Z2431 u79 79),Z3372⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),Z2645,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3981 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1328 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨⟨(R u12 Z472 12),(R Z4055 u27 27),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1573,Z2333,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1801,(R Z2484 u110 110),Z3501⟩,⟨(R u21 Z1082 21),(R u101 Z1934 101),Z2682,Z3816⟩⟩,⟨⟨⟨Z174,Z3999,Z174,Z174⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2185,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u37 (R u1 Z1677 1) 37),Z2354,Z3257⟩,⟨⟨Z930,Z4161,Z930,Z930⟩,Z1834,(R (R Z2562 u58 58) u178 178),Z3560⟩,⟨(R u21 Z1140 21),(R u101 Z1995 101),(R u37 (R u21 Z2720 21) 37),(R Z3902 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),Z2009,Z2753⟩,⟨⟨(R Z270 u5 5),Z4004,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1456 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z521 12),Z4091,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u101 (R u65 Z1704 65) 101),Z2386,Z3262⟩,⟨Z967,(R (R Z1843 u44 44) u164 164),Z2574,Z3612⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u120 Z1221 120),(R u120 Z2049 120),Z2823⟩,⟨⟨Z365,(R Z4024 u20 20),Z365,Z365⟩,Z1506,Z2251,(R u57 Z3111 57)⟩,⟨⟨(R Z644 u5 5),Z4111,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1754,Z2406,Z3321⟩,⟨(R u92 Z1024 92),(R u37 Z1874 37),(R (R Z2618 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z88,(R Z3969 u79 79),Z88,Z88⟩,Z1294,(R u121 Z2093 121),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1545,(R u37 Z2281 37),Z3178⟩,⟨⟨(R (R Z746 u16 16) u143 143),Z4128,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1782,Z2437,Z3427⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),Z2655,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1372 92),Z2147,(R u57 Z2924 57)⟩,⟨⟨Z479,(R Z4060 u27 27),Z479,Z479⟩,(R (R Z1603 u79 79) u96 96),Z2342,Z3227⟩,⟨⟨Z903,Z4147,Z903,Z903⟩,Z1814,(R u57 Z2490 57),Z3521⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),Z2687,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),Z2020,(R Z2777 u56 56)⟩,⟨⟨Z288,Z4011,Z288,Z288⟩,(R u85 Z1481 85),Z2203,(R u121 Z3029 121)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,Z1726,Z2390,Z3293⟩,⟨Z971,Z1847,Z2586,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1235,(R u120 Z2054 120),(R Z2830 u56 56)⟩,⟨⟨Z400,(R Z4028 u20 20),Z400,Z400⟩,(R u32 Z1513 32),Z2257,Z3129⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4115,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1758,Z2413,Z3326⟩,⟨(R u92 Z1032 92),(R u37 Z1879 37),Z2630,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3973 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u120 Z2893 120)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,Z1553,(R u101 Z2313 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z4133,(R (R (R Z828 u76 76) u79 79) u96 96),(R (R (R Z828 u76 76) u79 79) u96 96)⟩,Z1788,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3449⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2675,Z3793⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3992,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1384,(R (R Z2166 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z921,Z4152,Z921,Z921⟩,Z1819,Z2541,Z3545⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),(R u120 Z2692 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R Z2034 u56 56),(R u120 Z2793 120)⟩,⟨⟨Z305,Z4015,Z305,Z305⟩,(R u85 Z1488 85),Z2215,(R u121 Z3039 121)⟩,⟨⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z4102,(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140)⟩,Z1732,Z2395,(R u120 Z3301 120)⟩,⟨Z982,Z1855,(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1265 121),Z2059,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z408 1),(R Z4033 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1518,Z2266,(R u121 Z3143 121)⟩,⟨⟨Z698,Z4119,Z698,Z698⟩,Z1763,Z2425,Z3352⟩,⟨(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),Z2642,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1319,Z2122,(R u120 Z2903 120)⟩,⟨⟨Z469,(R Z4052 u27 27),Z469,Z469⟩,(R u32 Z1562 32),(R Z2325 u110 110),Z3199⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4138,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1798,Z2479,Z3495⟩,⟨(R u21 Z1079 21),(R u37 Z1913 37),(R u120 Z2679 120),Z3810⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3996,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1429 92),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z505,Z4083,Z505,Z505⟩,Z1659,Z2351,Z3242⟩,⟨⟨Z925,Z4158,Z925,Z925⟩,Z1825,Z2553,Z3553⟩,⟨(R u21 Z1131 21),(R Z1983 u167 167),(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3945 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,(R u120 Z2045 120),Z2797⟩,⟨⟨Z336,(R Z4020 u20 20),Z336,Z336⟩,Z1500,Z2220,(R u92 Z3097 92)⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z4106,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1749,Z2401,(R Z3313 u96 96)⟩,⟨(R u92 Z1017 92),Z1868,Z2606,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3964 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1277 121),(R u57 Z2074 57),Z2850⟩,⟨⟨(R u1 Z421 1),Z4038,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1533,(R Z2274 u76 76),Z3158⟩,⟨⟨(R Z722 u110 110),Z4124,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1772,(R Z2432 u79 79),Z3375⟩,⟨(R u85 Z1061 85),(R u101 Z1892 101),Z2646,Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3982 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1331,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2909 120)⟩,⟨⟨(R u12 Z473 12),(R Z4056 u27 27),(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1579 u27 27),Z2335,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4142,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1808,(R Z2485 u110 110),Z3505⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),Z2683,Z3817⟩⟩,⟨⟨⟨Z177,Z4000,Z177,Z177⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2188,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z513 12),Z4087,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u37 (R u1 Z1678 1) 37),Z2355,Z3258⟩,⟨⟨Z932,Z4165,Z932,Z932⟩,Z1837,(R (R Z2563 u58 58) u178 178),Z3561⟩,⟨(R u21 Z1142 21),(R u101 Z1996 101),(R u101 (R u85 Z2736 85) 101),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),Z2011,Z2770⟩,⟨⟨(R Z272 u5 5),Z4006,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1458 21),Z2198,(R u121 Z3026 121)⟩,⟨⟨Z530,Z4092,Z530,Z530⟩,Z1712,Z2387,Z3263⟩,⟨Z968,(R (R Z1844 u44 44) u164 164),Z2577,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u120 Z1224 120),(R u120 Z2051 120),Z2824⟩,⟨⟨Z372,(R Z4025 u20 20),Z372,Z372⟩,Z1507,Z2252,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4112,Z650,Z650⟩,Z1755,Z2408,Z3322⟩,⟨(R u92 Z1026 92),(R u37 Z1875 37),(R (R Z2619 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3970 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1296,(R u121 Z2096 121),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1546,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z749 u16 16) u143 143),Z4130,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,Z1783,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3428⟩,⟨(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z2661,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3989,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1373 92),Z2152,(R u57 Z2925 57)⟩,⟨⟨Z484,(R Z4062 u27 27),Z484,Z484⟩,(R u32 Z1608 32),Z2343,Z3231⟩,⟨⟨(R Z904 u20 20),Z4148,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1815,Z2511,Z3522⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),Z2689,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2022,(R u120 Z2790 120)⟩,⟨⟨Z293,Z4012,Z293,Z293⟩,(R u85 Z1482 85),Z2205,(R u121 Z3036 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4099,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1727,Z2391,(R u120 Z3295 120)⟩,⟨Z972,Z1848,(R Z2588 u122 122),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1242 57),Z2055,(R u120 Z2837 120)⟩,⟨⟨Z402,(R Z4029 u20 20),Z402,Z402⟩,(R u32 Z1514 32),Z2260,(R u121 Z3132 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4116,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1760,Z2414,Z3327⟩,⟨Z1038,(R u37 Z1880 37),Z2636,Z3706⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u120 Z2897 120)⟩,⟨⟨(R u12 Z460 12),Z4048,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u32 Z1556 32),(R u101 Z2316 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z830,Z4134,Z830,Z830⟩,Z1791,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3488⟩,⟨Z1076,(R u37 Z1908 37),Z2676,Z3794⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3993,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1393,(R Z2167 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2347,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z922,Z4153,Z922,Z922⟩,Z1821,Z2544,Z3546⟩,⟨Z1128,(R u37 Z1971 37),Z2693,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1190 32),(R Z2035 u56 56),(R u120 Z2794 120)⟩,⟨⟨Z306,Z4016,Z306,Z306⟩,(R u85 Z1490 85),Z2217,(R u121 Z3040 121)⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z4103,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,Z1734,Z2398,Z3302⟩,⟨Z983,Z1865,(R Z2593 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3961 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1268 121),Z2064,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z411 1),(R Z4034 u27 27),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1519,(R Z2271 u76 76),(R u121 Z3144 121)⟩,⟨⟨Z700,Z4121,Z700,Z700⟩,Z1765,Z2429,Z3353⟩,⟨(R u21 Z1057 21),(R u101 Z1889 101),Z2643,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3979 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1325 92),Z2124,(R u120 Z2906 120)⟩,⟨⟨(R u12 Z470 12),(R Z4053 u27 27),(R u12 Z470 12),(R u12 Z470 12)⟩,(R u32 Z1563 32),Z2330,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4139,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1799,(R Z2482 u110 110),Z3496⟩,⟨(R u21 Z1080 21),(R Z1931 u166 166),(R u120 Z2680 120),Z3811⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3997,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1435 92),Z2181,(R u121 Z2938 121)⟩,⟨⟨(R Z506 u76 76),Z4084,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2352,Z3247⟩,⟨⟨Z927,Z4159,Z927,Z927⟩,Z1828,Z2557,Z3557⟩,⟨(R u21 Z1132 21),(R u101 Z1985 101),(R u37 (R u21 Z2716 21) 37),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1215 120),Z2046,Z2799⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4021 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1501 32),Z2221,(R Z3099 u122 122)⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1750,Z2402,Z3317⟩,⟨Z1018,Z1869,Z2613,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3965 u27 27) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),(R u57 Z2076 57),Z2851⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1536,(R Z2275 u76 76),Z3166⟩,⟨⟨(R Z723 u110 110),Z4125,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1773,(R Z2433 u79 79),Z3388⟩,⟨(R u85 Z1062 85),(R u101 Z1894 101),Z2647,Z3753⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1339 u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2910 120)⟩,⟨⟨(R u12 Z474 12),(R Z4057 u27 27),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1592,Z2339,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4143,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1809,Z2486,Z3506⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),(R u120 Z2684 120),Z3820⟩⟩,⟨⟨⟨Z183,Z4001,Z183,Z183⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z516 12),Z4088,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2382,Z3259⟩,⟨⟨Z934,Z4166,Z934,Z934⟩,(R (R Z1839 u44 44) u164 164),(R (R Z2565 u58 58) u178 178),Z3598⟩,⟨(R u21 Z1144 21),(R u101 Z1997 101),(R u101 (R u85 Z2742 85) 101),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3911,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),Z2016,Z2771⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R u85 Z1475 85),Z2201,(R u121 Z3027 121)⟩,⟨⟨(R Z538 u27 27),Z4093,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1723,Z2388,Z3291⟩,⟨Z969,Z1845,Z2579,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u120 Z1227 120),Z2052,Z2826⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4026 u20 20),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,(R u32 Z1511 32),Z2254,(R u57 Z3117 57)⟩,⟨⟨Z651,Z4113,Z651,Z651⟩,Z1756,Z2409,Z3323⟩,⟨(R u92 Z1029 92),(R u37 Z1876 37),(R (R Z2620 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3971 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1305,(R u121 Z2100 121),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1547 u96 96),(R u37 Z2287 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z818,Z4131,Z818,Z818⟩,Z1785,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3445⟩,⟨(R u85 Z1069 85),Z1905,(R (R Z2670 u20 20) u56 56),Z3773⟩⟩,⟨⟨⟨Z139,Z3990,Z139,Z139⟩,(R u92 Z1375 92),Z2158,(R u57 Z2926 57)⟩,⟨⟨Z491,(R Z4063 u27 27),Z491,Z491⟩,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2344,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z906 u20 20),Z4149,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1817,(R u121 Z2516 121),Z3524⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),(R u120 Z2690 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2026,(R u120 Z2791 120)⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1484 85),Z2213,(R u121 Z3037 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4100,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1728,Z2392,Z3296⟩,⟨Z980,Z1849,(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1245 57),(R u120 Z2056 120),(R u120 Z2838 120)⟩,⟨⟨Z405,(R Z4031 u20 20),Z405,Z405⟩,(R u32 Z1515 32),Z2261,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1761,Z2416,Z3328⟩,⟨(R u21 Z1044 21),(R u37 Z1882 37),Z2639,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3975 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2112,(R u120 Z2899 120)⟩,⟨⟨(R u12 Z462 12),Z4049,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u32 Z1557 32),(R u101 Z2320 101),Z3188⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4135,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1796,Z2470,Z3489⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),Z2677,Z3795⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3994,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 Z1422 92),(R (R Z2168 u110 110) u122 122),(R u121 Z2935 121)⟩,⟨⟨Z503,Z4081,Z503,Z503⟩,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2348,Z3239⟩,⟨⟨Z923,Z4156,Z923,Z923⟩,Z1822,Z2548,Z3547⟩,⟨Z1129,(R u37 Z1972 37),Z2697,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3943 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1196 32),Z2042,(R u120 Z2795 120)⟩,⟨⟨(R Z323 u5 5),(R Z4017 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1493 85),Z2218,(R u121 Z3041 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4104,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1735,Z2399,(R u120 Z3304 120)⟩,⟨Z988,Z1866,Z2594,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3962 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z414 1),Z4036,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1525,(R Z2272 u76 76),(R u121 Z3150 121)⟩,⟨⟨Z709,Z4122,Z709,Z709⟩,Z1770,(R Z2430 u79 79),Z3357⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2644,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3980 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1326 92),Z2135,(R u120 Z2907 120)⟩,⟨⟨(R u12 Z471 12),(R Z4054 u27 27),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1569,Z2332,(R Z3206 u122 122)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1800,(R Z2483 u110 110),Z3500⟩,⟨(R u21 Z1081 21),(R u101 Z1932 101),Z2681,Z3813⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2183,(R u121 Z2939 121)⟩,⟨⟨(R Z509 u76 76),Z4085,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2353,Z3251⟩,⟨⟨Z929,Z4160,Z929,Z929⟩,Z1831,Z2560,Z3559⟩,⟨(R u21 Z1133 21),(R u101 Z1986 101),(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u120 Z1218 120),(R u120 Z2047 120),Z2804⟩,⟨⟨Z353,(R Z4022 u20 20),Z353,Z353⟩,(R u32 Z1503 32),Z2222,Z3105⟩,⟨⟨(R Z639 u5 5),Z4108,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1752,Z2403,Z3318⟩,⟨(R u92 Z1020 92),Z1870,(R (R Z2615 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3967 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,(R u57 Z2080 57),Z2852⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1543,Z2276,Z3167⟩,⟨⟨Z743,Z4126,Z743,Z743⟩,Z1774,(R Z2434 u79 79),Z3390⟩,⟨(R u85 Z1064 85),(R u101 Z1895 101),Z2649,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1369 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2911 120)⟩,⟨⟨(R u12 Z475 12),(R Z4058 u27 27),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1597,Z2340,Z3211⟩,⟨⟨Z883,Z4145,Z883,Z883⟩,Z1811,(R Z2487 u110 110),Z3517⟩,⟨(R u85 Z1103 85),(R Z1957 u110 110),(R u120 Z2685 120),Z3821⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z517 12),Z4089,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2383,Z3260⟩,⟨⟨Z936,Z4167,Z936,Z936⟩,(R (R Z1840 u44 44) u164 164),(R (R Z2566 u58 58) u178 178),Z3608⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),(R u101 (R u85 Z2745 85) 101),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
