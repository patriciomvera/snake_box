import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2712893 : Store4 := (node (node (node (node (node (lf 155653) (lf 972891882010476680) (lf 16712114357) (lf 155653)) (node (lf 1252047976952643590) (lf 50583239688212) (lf 9482770504547611443392) (lf 1252047976952643590)) (node (lf 7315234853) (lf 15101321435) (lf 117659824472116) (lf 7315234853)) (node (lf 4362575925) (lf 132507057627309) (lf 4362575925) (lf 4362575925))) (node (node (lf 13221666949) (lf 14832738501) (lf 1153058410315284696) (lf 13221666949)) (node (lf 10805797015) (lf 9076770979996205891734) (lf 3326231) (lf 10805797015)) (node (lf 12819243183) (lf 53332689952801) (lf 117660629778496) (lf 12819243183)) (node (lf 12953575599) (lf 132507191861423) (lf 12953575599) (lf 12953575599))) (node (node (lf 1187977) (lf 1712209) (lf 1153058959936815292) (lf 1187977)) (node (lf 1351717) (lf 6376087635) (lf 3178821) (lf 1351717)) (node (lf 11879702673) (lf 486445941139456068) (lf 139653010145376) (lf 11879702673)) (node (lf 1153027620096835744) (lf 132507057660081) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 172037) (lf 15101206673) (lf 17249067257) (lf 172037)) (node (lf 127005338427527) (lf 15101305045) (lf 3318163) (lf 127005338427527)) (node (lf 32988906012692) (lf 1108016365720846502) (lf 32988906012692) (lf 32988906012692)) (node (lf 56630687948871) (lf 2007251) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1204359) (lf 118761216049288) (lf 16443547861) (lf 1204359)) (node (lf 2147663892) (lf 9002984002601856041108) (lf 3227907) (lf 2147663892)) (node (lf 15906250925) (lf 140202833862863) (lf 131953475846196) (lf 15906250925)) (node (lf 12685107381) (lf 1957999) (lf 12685107381) (lf 12685107381))) (node (node (lf 2617434119) (lf 5436465223) (lf 2056315) (lf 2617434119)) (node (lf 270353) (lf 14564384981) (lf 3309861) (lf 270353)) (node (lf 16040583343) (lf 53332488618016) (lf 126458065109076) (lf 16040583343)) (node (lf 17114325167) (lf 1144046262788341966) (lf 17114325167) (lf 17114325167))) (node (node (lf 44533509398537) (lf 62128917192721) (lf 1153055660864929980) (lf 44533509398537)) (node (lf 1315106069726666756) (lf 53332555817045) (lf 3293511) (lf 1315106069726666756)) (node (lf 16174686381) (lf 1099008066820260036) (lf 136355548954736) (lf 16174686381)) (node (lf 55530505150469) (lf 9445818464107209818288) (lf 55530505150469) (lf 55530505150469))) (node (node (lf 5704425477) (lf 5704933395) (lf 141304358904033) (lf 5704425477)) (node (lf 11812520100) (lf 1826911) (lf 3342703) (lf 11812520100)) (node (lf 1098981675319574692) (lf 9076870067985174806694) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15503843527) (lf 2023635) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 1409359877) (lf 5436448837) (lf 16712130791) (lf 1409359877)) (node (lf 1270064576834265106) (lf 52232641372183) (lf 3326211) (lf 1270064576834265106)) (node (lf 1433647) (lf 14967070935) (lf 1753174) (lf 1433647)) (node (lf 864795044787683500) (lf 69826572574767) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 13355901063) (lf 7449731143) (lf 2056411) (lf 13355901063)) (node (lf 6510092321) (lf 15101272277) (lf 3244331) (lf 6510092321)) (node (lf 35737416622097) (lf 9445746397716005126304) (lf 123159664394326) (lf 35737416622097)) (node (lf 35738289143856) (lf 1974385) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 5570224147) (lf 16174948559) (lf 69827176415294) (lf 5570224147)) (node (lf 15369281669) (lf 6510321749) (lf 3244363) (lf 15369281669)) (node (lf 16174686353) (lf 1099008066820014244) (lf 16174686353) (lf 16174686353)) (node (lf 15369609413) (lf 1007699) (lf 15369609413) (lf 15369609413))) (node (node (lf 46732801122309) (lf 14698586323) (lf 17249018081) (lf 46732801122309)) (node (lf 163831125229612) (lf 69825498701911) (lf 98965710602256) (lf 163831125229612)) (node (lf 4228341787) (lf 66528037642341) (lf 4228341787) (lf 4228341787)) (node (lf 127008023109831) (lf 2056371) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 10000343173) (lf 7315497029) (lf 16577781975) (lf 10000343173)) (node (lf 6241624097) (lf 51682885550102) (lf 3326217) (lf 6241624097)) (node (lf 4228243495) (lf 17114587351) (lf 1966192) (lf 4228243495)) (node (lf 1432179870104240174) (lf 140203907735783) (lf 1432179870104240174) (lf 1432179870104240174))) (node (node (lf 1140924421) (lf 14027448463) (lf 17248919741) (lf 1140924421)) (node (lf 53330676293649) (lf 1117015867454570708) (lf 3211583) (lf 53330676293649)) (node (lf 62126769446957) (lf 6913040483) (lf 136353804124246) (lf 62126769446957)) (node (lf 1153027620231151792) (lf 508967238281003056) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 172051) (lf 16174948557) (lf 9445881521099733975230) (lf 172051)) (node (lf 161631296610310) (lf 123709890978005) (lf 3178833) (lf 161631296610310)) (node (lf 12148170899) (lf 495453140528414758) (lf 12148170899) (lf 12148170899)) (node (lf 125908377247941) (lf 679987) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 116558232961156) (lf 1744981) (lf 17248821441) (lf 116558232961156)) (node (lf 4094042157) (lf 12913153249393756520526) (lf 123154966773776) (lf 4094042157)) (node (lf 35738222026805) (lf 1639370194458083372) (lf 35738222026805) (lf 35738222026805)) (node (lf 14027382981) (lf 9224480056518695862450) (lf 14027382981) (lf 14027382981))))) (node (node (node (node (lf 141838207991812) (lf 114362498449544) (lf 2007269) (lf 141838207991812)) (node (lf 14429642899) (lf 9003002018649834406084) (lf 3162371) (lf 14429642899)) (node (lf 7315365933) (lf 123710025162959) (lf 123157382692916) (lf 7315365933)) (node (lf 4362575917) (lf 15906676941) (lf 4362575917) (lf 4362575917))) (node (node (lf 1543577607) (lf 15906480325) (lf 136905708437720) (lf 1543577607)) (node (lf 12819112087) (lf 9076798002144061472918) (lf 3244315) (lf 12819112087)) (node (lf 16040468655) (lf 53332622934096) (lf 123158187999296) (lf 16040468655)) (node (lf 140200686117039) (lf 140203773452495) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 9887797121270329483268) (lf 62128917192783) (lf 1153058959936684220) (lf 9887797121270329483268)) (node (lf 55528894341157) (lf 14967087323) (lf 3227973) (lf 55528894341157)) (node (lf 16174686383) (lf 486445941139456036) (lf 126459138850916) (lf 16174686383)) (node (lf 1613893) (lf 1153054011731837136) (lf 1613893) (lf 1613893))) (node (node (lf 434197) (lf 1728595) (lf 17249067249) (lf 434197)) (node (lf 126455515504774) (lf 15101305037) (lf 3309933) (lf 126455515504774)) (node (lf 29140413874196) (lf 1071983720075411622) (lf 29140413874196) (lf 29140413874196)) (node (lf 56630687883271) (lf 2007219) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 9798992004) (lf 181425459019852) (lf 16443547829) (lf 9798992004)) (node (lf 1476558856) (lf 9003002017000365523092) (lf 3252619) (lf 1476558856)) (node (lf 12684992677) (lf 15101321423) (lf 139650057355316) (lf 12684992677)) (node (lf 12953559221) (lf 69826572574823) (lf 12953559221) (lf 12953559221))) (node (node (lf 4764917767) (lf 6376005711) (lf 8523833435) (lf 4764917767)) (node (lf 532513) (lf 15101272279) (lf 3211559) (lf 532513)) (node (lf 16040452239) (lf 9445746397716005191888) (lf 131955623329876) (lf 16040452239)) (node (lf 1581121) (lf 1080995317645164718) (lf 1581121) (lf 1581121))) (node (node (lf 7674638256168252850312) (lf 12396644407632502292496) (lf 2089087) (lf 7674638256168252850312)) (node (lf 12148121765) (lf 6510321755) (lf 3342663) (lf 12148121765)) (node (lf 132504104607917) (lf 1099008066820260004) (lf 139654620758136) (lf 132504104607917)) (node (lf 55531042021381) (lf 1153054011731607728) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 5704687637) (lf 6107619411) (lf 141304358904001) (lf 5704687637)) (node (lf 11812520072) (lf 53332690034775) (lf 3252619) (lf 11812520072)) (node (lf 9002857884217955877012) (lf 62129454243941) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15503909063) (lf 2023603) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 2483101701) (lf 6241787981) (lf 16712130775) (lf 2483101701)) (node (lf 12550627475) (lf 51682885648454) (lf 3350935) (lf 12550627475)) (node (lf 3288719399) (lf 17114587355) (lf 1835104) (lf 3288719399)) (node (lf 1564735) (lf 69826438291535) (lf 1564735) (lf 1564735))) (node (node (lf 13356032135) (lf 7449862223) (lf 2056379) (lf 13356032135)) (node (lf 4362346513) (lf 136904298930389) (lf 3309867) (lf 4362346513)) (node (lf 62126769446959) (lf 9445746397715736690848) (lf 125358687682646) (lf 62126769446959)) (node (lf 35738289143840) (lf 62129856946257) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 10134659219) (lf 14027448465) (lf 69826371108926) (lf 10134659219)) (node (lf 125906229436549) (lf 6510321741) (lf 3260747) (lf 125906229436549)) (node (lf 3959857203) (lf 1892455) (lf 3959857203) (lf 3959857203)) (node (lf 15369674949) (lf 1007667) (lf 15369674949) (lf 15369674949))) (node (node (lf 117110136283283) (lf 14295916691) (lf 17249018049) (lf 117110136283283)) (node (lf 1532079) (lf 69825498701903) (lf 1179664) (lf 1532079)) (node (lf 8254906427) (lf 1941613) (lf 8254906427) (lf 8254906427)) (node (lf 127007486173319) (lf 1859795) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 11074084997) (lf 7315628109) (lf 2039929) (lf 11074084997)) (node (lf 270233571573268492) (lf 9076798002144061571270) (lf 3178765) (lf 270233571573268492)) (node (lf 7449468967) (lf 17114587343) (lf 2031736) (lf 7449468967)) (node (lf 1432213954964701230) (lf 132507192058031) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 1188959098322862084) (lf 16040714439) (lf 17248788669) (lf 1188959098322862084)) (node (lf 12953329809) (lf 6376104027) (lf 3309887) (lf 12953329809)) (node (lf 62126769446929) (lf 15504023779) (lf 139652339056726) (lf 62126769446929)) (node (lf 1153027620231151776) (lf 508967238012370992) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 3556941843) (lf 14027432081) (lf 9445881521099197104318) (lf 3556941843)) (node (lf 11745419399) (lf 15101305051) (lf 3211601) (lf 11745419399)) (node (lf 12550824083) (lf 468430992672604198) (lf 12550824083) (lf 12550824083)) (node (lf 125908377182341) (lf 2023669) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1237015) (lf 51132995510293) (lf 141303956250849) (lf 1237015)) (node (lf 7315267629) (lf 12913288357932669026382) (lf 1474612) (lf 7315267629)) (node (lf 4362575931) (lf 16175177957) (lf 4362575931) (lf 4362575931)) (node (lf 14027382921) (lf 2040053) (lf 14027382921) (lf 14027382921))))) (node (node (node (node (lf 1106053) (lf 118760544960648) (lf 2007253) (lf 1106053)) (node (lf 14429642887) (lf 8117540287063797563540) (lf 3187075) (lf 14429642887)) (node (lf 11879686309) (lf 140202833862871) (lf 125356405981236) (lf 11879686309)) (node (lf 106115557187765) (lf 15906676909) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 2617319431) (lf 15906611405) (lf 140754200477912) (lf 2617319431)) (node (lf 999903581619536014) (lf 9076798001593970114710) (lf 3178789) (lf 999903581619536014)) (node (lf 12819226791) (lf 53332622934048) (lf 139650862661696) (lf 12819226791)) (node (lf 17114341567) (lf 140203773452463) (lf 17114341567) (lf 17114341567))) (node (node (lf 11745239183) (lf 62128917192781) (lf 1153058959399813308) (lf 11745239183)) (node (lf 55528894275589) (lf 9224371956933029675162) (lf 3293509) (lf 55528894275589)) (node (lf 132504104607919) (lf 468429893160960036) (lf 131956697071716) (lf 132504104607919)) (node (lf 55531042086981) (lf 1153054011731837104) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 696341) (lf 5839167571) (lf 17249067233) (lf 696341)) (node (lf 11879620745) (lf 14832804045) (lf 3285391) (lf 11879620745)) (node (lf 32988905898004) (lf 1108012517094375590) (lf 32988905898004) (lf 32988905898004)) (node (lf 1468229558850871302) (lf 2056439) (lf 1468229558850871302) (lf 1468229558850871302)))) (node (node (node (lf 1089541) (lf 1794253) (lf 16443416757) (lf 1089541)) (node (lf 2147663880) (lf 9003002018649834291348) (lf 3260675) (lf 2147663880)) (node (lf 15906218149) (lf 17114603743) (lf 1572928) (lf 15906218149)) (node (lf 12953559213) (lf 62129856897103) (lf 12953559213) (lf 12953559213))) (node (node (lf 11208302727) (lf 7449747535) (lf 8523833403) (lf 11208302727)) (node (lf 794657) (lf 136904298930391) (lf 3227943) (lf 794657)) (node (lf 8781505959783715618958) (lf 8302034753247350751392) (lf 136353669906516) (lf 8781505959783715618958)) (node (lf 35738356260913) (lf 1144046262788145326) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 1543675923) (lf 12396716465226540220432) (lf 69827176546398) (lf 1543675923)) (node (lf 15369347237) (lf 6241869909) (lf 3162443) (lf 15369347237)) (node (lf 12953460881) (lf 1062975421309026468) (lf 12953460881) (lf 12953460881)) (node (lf 1459221259950268420) (lf 1153054011597390000) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 5704425477) (lf 5839151123) (lf 141304358772929) (lf 5704425477)) (node (lf 11812503688) (lf 69825498701915) (lf 3187075) (lf 11812503688)) (node (lf 1098981675319459988) (lf 66527500755045) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430036103) (lf 2056419) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 4630585349) (lf 5436448781) (lf 17114783975) (lf 4630585349)) (node (lf 14698111123) (lf 51682885648406) (lf 3178761) (lf 14698111123)) (node (lf 4228259887) (lf 140202699579599) (lf 1867876) (lf 4228259887)) (node (lf 69823350956091) (lf 69826438291503) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 7305658333200028598407) (lf 14027448519) (lf 17114816731) (lf 7305658333200028598407)) (node (lf 6509830161) (lf 16711885013) (lf 3326251) (lf 6509830161)) (node (lf 62125695688721) (lf 9445746396616225063072) (lf 126458199326806) (lf 62125695688721)) (node (lf 35738289045536) (lf 62129856716849) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 10403094675) (lf 132506252353743) (lf 9445881521099734106334) (lf 10403094675)) (node (lf 1026919682631049348) (lf 6241820749) (lf 3293515) (lf 1026919682631049348)) (node (lf 3557187603) (lf 61029942616135) (lf 3557187603) (lf 3557187603)) (node (lf 14295801989) (lf 811091) (lf 14295801989) (lf 14295801989))) (node (node (lf 117110136283269) (lf 14698602707) (lf 17248952545) (lf 117110136283269)) (node (lf 12483674284) (lf 69825364451415) (lf 116557896908816) (lf 12483674284)) (node (lf 12819341499) (lf 62129722662989) (lf 12819341499) (lf 12819341499)) (node (lf 127008023044231) (lf 1859763) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13221568645) (lf 14832771277) (lf 1153058410315284696) (lf 13221568645)) (node (lf 414348759649124364) (lf 8191327264458147414166) (lf 3244301) (lf 414348759649124364)) (node (lf 7449600047) (lf 1843297) (lf 2080894) (lf 7449600047)) (node (lf 12953575611) (lf 140203907735759) (lf 12953575611) (lf 12953575611))) (node (node (lf 1122439) (lf 16040845519) (lf 15906611389) (lf 1122439)) (node (lf 15100813457) (lf 6241869907) (lf 3326271) (lf 15100813457)) (node (lf 11216124826914795126800) (lf 1876069) (lf 131956428636256) (lf 11216124826914795126800)) (node (lf 9445602264933595480224) (lf 508966138500743216) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 5704425491) (lf 132506252353741) (lf 9445881518900173848766) (lf 5704425491)) (node (lf 15503581351) (lf 14832853205) (lf 3277149) (lf 15503581351)) (node (lf 1482805) (lf 495453140528185382) (lf 1482805) (lf 1482805)) (node (lf 1026937276964839556) (lf 2056437) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 5838659603) (lf 50583239802900) (lf 141303956250817) (lf 5838659603)) (node (lf 4094009381) (lf 123710025195735) (lf 105565196386356) (lf 4094009381)) (node (lf 4094124085) (lf 16175177933) (lf 4094124085) (lf 4094124085)) (node (lf 14564335753) (lf 16712114405) (lf 14564335753) (lf 14564335753))))) (node (node (node (node (lf 1204357) (lf 118761216065672) (lf 2007221) (lf 1204357)) (node (lf 2214780949) (lf 9003002018649834406036) (lf 3195139) (lf 2214780949)) (node (lf 12685025453) (lf 15101321431) (lf 126455917625396) (lf 12685025453)) (node (lf 12953559227) (lf 1080994217999302828) (lf 12953559227) (lf 12953559227))) (node (node (lf 4764803079) (lf 1695823) (lf 140754200461528) (lf 4764803079)) (node (lf 1318945) (lf 123709622509781) (lf 3227941) (lf 1318945)) (node (lf 16040452263) (lf 53332622835744) (lf 123159530176596) (lf 16040452263)) (node (lf 17114325179) (lf 131407143362735) (lf 17114325179) (lf 17114325179))) (node (node (lf 11745222791) (lf 53331750395921) (lf 1126034063100707004) (lf 11745222791)) (node (lf 1315079681447600132) (lf 1810525) (lf 3227975) (lf 1315079681447600132)) (node (lf 12953460909) (lf 486445941139210276) (lf 131956831289446) (lf 12953460909)) (node (lf 46734412128261) (lf 1085498367919390896) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 3556941829) (lf 6107603027) (lf 17249067201) (lf 3556941829)) (node (lf 96768164659336) (lf 1008927827197329612) (lf 3309935) (lf 96768164659336)) (node (lf 846776247694688404) (lf 1108016365720617126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430101703) (lf 2023651) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 872488965) (lf 14631420108) (lf 17114800375) (lf 872488965)) (node (lf 2147647496) (lf 1761367) (lf 3293443) (lf 2147647496)) (node (lf 15906349229) (lf 140202699612375) (lf 1736788) (lf 15906349229)) (node (lf 12685058221) (lf 69826572574799) (lf 12685058221) (lf 12685058221))) (node (node (lf 13355786375) (lf 6375989319) (lf 2089211) (lf 13355786375)) (node (lf 4362346513) (lf 16711885015) (lf 3326247) (lf 4362346513)) (node (lf 1450033) (lf 9445746397716005191840) (lf 139652204838996) (lf 1450033)) (node (lf 35738356260897) (lf 1144045712428351662) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 1812127763) (lf 15101206735) (lf 69827176546366) (lf 1812127763)) (node (lf 15369412773) (lf 53332555767885) (lf 3195211) (lf 15369412773)) (node (lf 16174817457) (lf 1099004218327990436) (lf 16174817457) (lf 16174817457)) (node (lf 14295867589) (lf 1007715) (lf 14295867589) (lf 14295867589))) (node (node (lf 5704687637) (lf 14430150867) (lf 17249018097) (lf 5704687637)) (node (lf 385069) (lf 53332690001999) (lf 3219847) (lf 385069)) (node (lf 4228358203) (lf 66528037642343) (lf 4228358203) (lf 4228358203)) (node (lf 15503777927) (lf 2056403) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 4630814725) (lf 6241755205) (lf 17114783959) (lf 4630814725)) (node (lf 14698373275) (lf 47834259308566) (lf 3211529) (lf 14698373275)) (node (lf 7449485359) (lf 14967038159) (lf 1884262) (lf 7449485359)) (node (lf 69823350956079) (lf 13503521126143398363182) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1122313) (lf 16040730831) (lf 17114816699) (lf 1122313)) (node (lf 6510092321) (lf 16711950553) (lf 3244337) (lf 6510092321)) (node (lf 35737416605713) (lf 1859683) (lf 131955757547606) (lf 35737416605713)) (node (lf 35738154827808) (lf 508967238281003088) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 1220629) (lf 15101206733) (lf 9445881521099734106302) (lf 1220629)) (node (lf 1368103) (lf 12839366271999406669900) (lf 3342667) (lf 1368103)) (node (lf 12550840499) (lf 495453140528414790) (lf 12550840499) (lf 12550840499)) (node (lf 15369543813) (lf 811059) (lf 15369543813) (lf 15369543813))) (node (node (lf 98966046916740) (lf 14430134419) (lf 17248952513) (lf 98966046916740)) (node (lf 3288703013) (lf 69825364418639) (lf 117657408552976) (lf 3288703013)) (node (lf 1548349) (lf 62129722662957) (lf 1548349) (lf 1548349)) (node (lf 1035945575865442438) (lf 1728691) (lf 1035945575865442438) (lf 1035945575865442438)))) (node (node (node (lf 11074183301) (lf 15906513101) (lf 140754200477940) (lf 11074183301)) (node (lf 414364153214615564) (lf 9076798002144061571222) (lf 3277079) (lf 414364153214615564)) (node (lf 11879702695) (lf 53332690051153) (lf 116561118134336) (lf 11879702695)) (node (lf 140200686117051) (lf 140203907735727) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1122437) (lf 16040714383) (lf 1153058959936815324) (lf 1122437)) (node (lf 15101075617) (lf 8255152219) (lf 3350935) (lf 15101075617)) (node (lf 12953460911) (lf 59930162274341) (lf 136354475212896) (lf 12953460911)) (node (lf 1153027620231053472) (lf 132507192107185) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 46732801122323) (lf 16175079633) (lf 9408965512754617893054) (lf 46732801122323)) (node (lf 15503515783) (lf 123709890928845) (lf 3211615) (lf 15503515783)) (node (lf 33538661834789) (lf 1108016365720846534) (lf 33538661834789) (lf 33538661834789)) (node (lf 1630279) (lf 2007267) (lf 1630279) (lf 1630279))) (node (node (lf 5838659591) (lf 46734747664404) (lf 141303956119745) (lf 5838659591)) (node (lf 3020201997) (lf 140202833862875) (lf 116560312827956) (lf 3020201997)) (node (lf 35738221977645) (lf 16175177901) (lf 35738221977645) (lf 35738221977645)) (node (lf 118761216065732) (lf 16712114389) (lf 118761216065732) (lf 118761216065732))))))
set_option maxRecDepth 65536 in
private def p2712893 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153628b836f0a31 0x59e0b383e302d9 0x3d20b6c2650529 0x11420cfc19f0346) (w 0xf7422241a387a2 0x1ac0b043dd8892 0x105c18a829a87c7 0xd341ef8350888b)) (q (w 0x121425280c8869b 0x11521a8c0030906 0xa12224c3e907de 0x10fa142c28d07c2) (w 0x9f2146c405085e 0xfa415144a584ca 0xc0c0f3829d853a 0x1d40ea82888547))) (q (q (w 0x60403181608a9f 0xdec282455187b2 0xf9421f45538a12 0x6740d080f48aab) (w 0x68619c8356833b 0x155e21784670885 0x109621383db0849 0x110a213c4ef099d)) (q (w 0x101c2ab4559885e 0xdbc1dd455b8316 0x157e0d2851c8abb 0xd222b0c4250a35) (w 0xd922b1c1d306f6 0x7ac150456583d6 0x15a60e782828acf 0x11022b5c26504fd)))) (q (q (q (w 0x7b414e456d885e 0x15c623285588adf 0x7022b9c14701e9 0xdcc2234575829e) (w 0x11340cd4577858e 0x14ea0cdc3d302a6 0x14b22bcc40f0826 0x13fa2bdc3fb080a)) (q (w 0x135227fc407080a 0x3c410584b309c2 0x15fe1cf80f48afb 0x110a2c0c14f0371) (w 0x12d22c1c4070316 0x29225ac0f10926 0x10cc07a40a5834a 0x161e1c584528b0b))) (q (q (w 0xa82250c4930941 0xfdc14542a183da 0x118420f458982d6 0x53c076458b881e) (w 0x163e21584508b1b 0xcaa2c8c4310589 0xf6413f459385c6 0x12ce25980f08b2b)) (q (w 0xf322cbc0df01d5 0x2922ccc37f0292 0x3aa052c0bf061a 0xdc104459b829e) (w 0x74c1a7459d8482 0x168615a84228b3f 0xf640b045a387fe 0xffc20885a08b4b))))) (q (q (q (q (w 0x169e21784548b43 0x12c42d4c4eb0911 0x63c07a45ab8006 0x16a426845ad8312) (w 0x13422d4c20b0006 0xbc414945af89d6 0xe0e1c183488b63 0x56e0ad843307f1)) (q (w 0x11421fcc4930921 0x9f2248c1930852 0x16ce168849380de 0x107a2dac401083d) (w 0xfec20f45b78822 0x16ee05b83248b73 0xf1411a8381041d 0xad420e43818796))) (q (q (w 0x10dc07a441d87fe 0x16f61248326886f 0xa2dfc2410651 0x6e2244c48b0912) (w 0x9f2092c125023e 0x13a2245c16307b2 0x1ec04444e9896a 0x170e06e80f48b83)) (q (w 0x3c22d5c5ab01e1 0x134410540f18962 0x134603581628963 0x11422e2c3850695) (w 0x120c00145c787a6 0xb4413e4483890a 0x17261688324890b 0x172e16880ad0649)))) (q (q (q (w 0x13a22e6c42f08ad 0x114408e8397032a 0x104421144e9889a 0x76c1a7441187f6) (w 0x1746033808e8b9f 0x174e03782d10949 0x109e105842709bd 0x6da2eac13b09e5)) (q (w 0xc1c19645d78276 0x176e1b983b88bb3 0x17761e5821f0789 0x5a22efc3d506ad) (w 0x42422083f1020a 0x12e022804a820b 0x10822f0c38b0899 0xa6a2f1c3ff0566))) (q (q (w 0xd622f2c27505fa 0xe542be45e78672 0x95c19a43938726 0xc1c199433585c6) (w 0x17ae1fe84228bd3 0x11022f6c1c30689 0xbc1b245ef86f6 0xf7c1fa81688be3)) (q (w 0x17d620a83648be7 0xa2fbc25f0795 0x97c1e643f987f2 0x17ee0f782068bf3) (w 0x115a2fec38b0771 0xb8414345ff886e 0x6340c380f48c03 0x181615b84248c07)))))) (q (q (q (q (q (w 0x117422c839f086d 0x82c2d784c28c0f 0x69c22c44c3839a 0x117221bc43701ea) (w 0xa8a22dc45b07ca 0x11ec30242a38556 0x11ee01e859688bb 0x17122cbc4090b3d)) (q (w 0x10242e7459f8806 0x4160c781048b5f 0xa247c48f0005 0x12340014487890e) (w 0x1236266820a8007 0x82a266c4cf0415 0x135410544cf89a6 0x82e26b820a89a7))) (q (q (w 0x121a246c4ed0919 0x13bc266448789de 0x129e27584a6899b 0x131a256c4eb0959) (w 0x139400144c789d6 0x133e27284ce8007 0x1322262c4e10989 0x138424744c989c2)) (q (w 0x134e27084d2891f 0x12ba25ec4bf0979 0x12fc24c44af897e 0x41620381048933) (w 0x2a25fc3d702c5 0xa1c142827303aa 0x16aa26ac40505c2 0x6da26bc15502a6)))) (q (q (q (w 0x5240c844e18302 0xf7421f83cd0866 0x110a272c40306f6 0x13b61c384eb821e) (w 0x6d2277c3990789 0xdc428c45ab8276 0xdc42a345c58a2a 0x13b421f454786da)) (q (w 0x173e12a832a89db 0x10bc141822309d9 0x88e1708405051a 0x99e13482670b51) (w 0x182616880650501 0x894305c10d070d 0x110422181690c1b 0x582307c3e507d6))) (q (q (w 0x4242c246118b2a 0x11622c2c3dd0886 0xbb42c74613885e 0x90c122820a8b1f) (w 0x185e1ba820a8c2b 0xef230cc375076d 0x127a2bbc3290aee 0xde2001c0810006)) (q (w 0xc921bcc4d309c6 0x138e164849f85da 0x110a30dc4170c25 0x69430d461d8866) (w 0x127a30fc4670632 0xaa4143449f8596 0x188e11284428c43 0x15a2312c2dd041d))))) (q (q (q (q (w 0xc44107456985ca 0xe2c1ab4311862e 0x119c30946278672 0x18ae163827c8c53) (w 0xca2316c373076d 0x2142b7462f848a 0x21604282a08adf 0x113a150c40d0a9d)) (q (w 0x114a2a7c115022e 0x15b2318c115022e 0x123426c463388ce 0x118c2d3424d849a) (w 0x18d6015835a89b3 0x18de08b81130bcd 0x99a31cc3390685 0x71613e8281038a))) (q (q (w 0x18ee117823306ad 0x12da014c0290c69 0xce41a044b78912 0x143423b85188c6b) (w 0x12c402c84888c7b 0x188613786208c7f 0x19060ca842d08a1 0x10fa321c1eb06bd)) (q (w 0x8b4226464586e6 0x1472323c2f3064e 0x14413e46498632 0xaa42b3405d80ba) (w 0x10b4227456784de 0x63c1bf856c8c97 0x118c2ac464d880e 0x9041034559880e)))) (q (q (q (w 0x27610a809c8c9f 0x52c0a2819f0bfd 0x964107421588d6 0x10cc22045ff84a2) (w 0x194e11583248ca3 0x186c2d38129086d 0xdfc22044378c9a 0x134a32ac0f50b5a)) (q (w 0xc92176c2f305da 0x51407a4657858e 0x19340cf41458296 0x19360f3820e8297) (w 0x7fa32cc26f0541 0x7fa00ec207003a 0x1cc14441dd83ba 0x169c09483aa8cb7))) (q (q (w 0x9dc005461b8c36 0xdf4172828c8cbb 0xe7c0d484568cbf 0x18ee31d83268cc3) (w 0xd5a329c6530651 0x8b631d822d0452 0xa0209bc137036d 0x109231dc1cb00d2)) (q (w 0x2c42e44663856a 0x199612783328b93 0x11d421f46678616 0x19ae17082848cd3) (w 0x852336c37b087d 0x17c210ac4150732 0xefc319402d805a 0x17341cf86030372))))))) (q (q (q (q (q (q (w 0x17c623385cc877f 0x130624184c10399 0xefa20fc46f083d 0x4bc1dc43bf8296) (w 0x11cc2dc466f8712 0x19c615784228b73 0xac4339c1d30505 0xce41b583428ceb)) (q (w 0xaec160827c8cef 0xa0c01082868583 0x19ee03180888cf3 0x2dc044467d815a) (w 0x1a0617885c88cff 0xcaa341c39f08b5 0xd7a342c25f0556 0x7a620a83a303d2))) (q (q (w 0x1a1e20a839908a9 0x582344c4190c85 0xa22345c06f0302 0xc6c22d468d83a6) (w 0x740ee468f873a 0x97c155837d03bb 0x63422045f98bf2 0x1a461c28403085e)) (q (w 0x165a349c06504fd 0x101430046958676 0x1a5e21786608c03 0xc614d8031053d) (w 0xcaa34cc37b0695 0x1024346469b8616 0x15a620285688d1b 0x15ba34ec26f0552)))) (q (q (q (w 0x100c336469f862e 0xcec06f85f48cdb 0xaac2b745f583de 0x53c1e646a1860e) (w 0x19461bd86508d47 0xd3a352c1210791 0xc2c19646a78676 0x164617e85908d53)) (q (w 0xf2a2f7c4030bdd 0x8dc1e246ab84a2 0x118c34b46ad879a 0x10de23184368d2f) (w 0x1676047859d0651 0x79c12881d303fd 0x1ac61d083c48d5f 0xd22359c275053d))) (q (q (w 0x118c21f46b587e6 0x1ade201842f06f6 0x158a20fc3fb083d 0x7d432e45638676) (w 0x7d620c829d053e 0x5a232ec1230759 0x15ca0abc0cf02ae 0x99414b4573827e)) (q (w 0x1aee20a835e8d73 0x3622b3c4190acd 0x1af61ab835b0236 0x1afe02f807107f1) (w 0x164616d82750b21 0x95e1278257041d 0x10fc087817501e9 0x135c0b046c18886))))) (q (q (q (q (w 0x4ac11f83aa89af 0x8fe11481e48257 0x19621d5c2b70841 0x2ac04444218552) (w 0xb8c1c384408cb3 0x9bc154868c8d87 0x1b1e1f985968d8b 0x1b261cc84150b99)) (q (w 0xb1c1b98177088d 0x2e419483bd036e 0x190a1dec13b0492 0xacc21246438676) (w 0x11fe23f86048d97 0x55e205818502ad 0xd92355c39d0d55 0x18ba366c0df03de))) (q (q (w 0x15c0b2462f859e 0x50402546cf82ee 0x1b4617883248097 0x16c22ddc2f10b75) (w 0x1b4e323822907a2 0x19c2084c109070d 0x8dc1d7438787fa 0xf321d7c3c5079a)) (q (w 0x1a42338c37d04ba 0x118c364469188ce 0x1b561b685e68d93 0x194233ac4090ce9) (w 0xaa435746518806 0x135615884d48d5f 0x18e2313c36b0c4d 0x1194111463986da)))) (q (q (q (w 0x183e1ed860e8447 0x52a30dc4170c35 0x101c32a414b88d6 0xefe23583be8cab) (w 0xd9a2fcc4750bf1 0x10da1b1c36307ce 0x101c1df4367882e 0x10de0628162877f)) (q (w 0x198a36bc4650b4d 0x97c19846d988de 0x4f625b813c8db7 0x12de1bf818f07b9) (w 0x1b7612f82b10655 0x1f42d4c1e10b51 0xbea36fc16d0526 0xa9217dc4cd09be))) (q (q (w 0x117a26fc41704ea 0x11842d346e1874a 0x44c08d83ba8dc7 0xeec07d83788237) (w 0x2cc09b40fb876e 0xc1c04181f4826f 0xddc2be4007800e 0x7d61a283430432)) (q (w 0x179620c81eb0bc9 0x10ae21582f50899 0x15f2372c4cb03c9 0xf8a373c2f505ee) (w 0xe1421f43e382a6 0xfcc145438589da 0x84c19246e987be 0xdb428b4213864e)))))) (q (q (q (q (q (w 0x1372376c5150dd7 0x120c24a44cf899e 0x12b406c44838076 0x103c371449581e2) (w 0x1b8e17b845289bb 0x1bbe1be82590785 0x1bc612f837b0799 0x6e075801b01d1)) (q (w 0x1bce17782eb0961 0x75414280190401 0x12c426381e48033 0xe1e209838683cb) (w 0x17c2263c3f90dc9 0x15400545f1882a 0x9bc33c40218042 0xa2a02ac2e1080a))) (q (q (w 0x3041a1428b8bda 0x19e61fc84ca8bdb 0x5a2372c0b70369 0x6da1f5c3db07d6) (w 0x3040b246f582ee 0xddc1ba857c8def 0x1bee131827c8df3 0x82a37ec17702c1)) (q (w 0x101431046ff85ee 0x1c060ca864a8c43 0xa2ecc2ab0bb1 0x21c252405d80ba) (w 0x1fc1fc470382da 0x70c2b5470580fa 0x1c2609b803a8e0f 0x1c2e0cb81950965)))) (q (q (q (w 0x362386c2310415 0xf3c1ac470f895e 0x1c461c585e106b3 0x16ca389c2410401) (w 0x16aa38ac68b07b2 0x60c38545ab8166 0x19e633c823e8e2f 0xea38cc4650c25)) (q (w 0x97c15c471b8166 0x23a38ec2050406 0x1c7401b871f8156 0xa4a38ec28f03be) (w 0x10a42264721847e 0x85c2604723888e 0x1c9e00a84c08e4b 0x22c11780150985))) (q (q (w 0x5404744c3852e 0x5b416084c28e53 0x99413e827f042e 0x26604c81648987) (w 0xca2395c11d0331 0x30c0b2472d816e 0xafc386472f82fe 0x123c385845108a6)) (q (w 0x72c3978705057f 0x1fc03e821700d6 0x224013871a8e1b 0x126438282970116) (w 0x9c054803a8e37 0x1c1414b808b0112 0x85c17b820b0932 0x9fc0e582c104fa))))) (q (q (q (q (w 0x1b6a398c26500d6 0x11e40e0473388d2 0xfe415f47358316 0x1cde11881e4857f) (w 0x124622184910375 0xede1148231076d 0x5be216816f08a1 0x9fa216c37b0699)) (q (w 0x1422228c27d0e4a 0x1c9628585050d6e 0x181c2d381750afd 0x10b41a4810b07ce) (w 0x10bc2f7837b0806 0x11d423b85228217 0x15fe17a86fe8a47 0x7360e684c50951))) (q (q (w 0x1b5a254c3ed0691 0x15ca262c415074a 0x11b40df81bb030a 0x52c2c04185834a) (w 0x1b0a0a5c18b08ce 0x15cc2c281570866 0x1cd42ba813f020a 0x812082c4070316)) (q (w 0x6a4341413f8082 0x13ea219c5ad037f 0xa435e446d80d6 0x5e40bf84b28053) (w 0x994032827c8b0b 0x42e231810a8c0f 0x1a0e20a81a90dc1 0x156235ec2d10c0d)))) (q (q (q (w 0x18b2219c4630866 0x10fc28c822b0466 0xb54232843305f6 0x10bc15d82e90a26) (w 0x1af430382c7080e 0x102c06786a68467 0x8ce11984fa8ab3 0x5260a1814901e9)) (q (w 0x1432316c6bd0a25 0x105409546c3817e 0x1194052862908b6 0x1b0c399850d034a) (w 0x4ae09884e0814b 0x26c07f84d70086 0x122424e84a30122 0x2ac1f18165002e))) (q (q (w 0x1fc03e80a50302 0xbec117829700f6 0xb1c174826504fe 0x1bc316831d0576) (w 0x147430382d50466 0xb4438183248123 0x99424940ff8122 0xc9c01b87128467)) (q (w 0x48c2d642bb811e 0x9643778441079a 0x83a091c40706fa 0xf2217dc3130636) (w 0x6242d68149073e 0x36c02380348637 0x36e05c85bc808f 0x143427d80bf0309)))))))) (q (q (q (q (q (q (q (w 0x145a0c2c0ff0a26 0x16b400a84c50dbe 0x110c186827f011e 0xb5416680650156) (w 0xb1c217840708ca 0x5b413282930056 0x3fc04886070a26 0x11420c2c4fb030a)) (q (w 0x3fc28943e3802e 0x1ec18680a481ff 0x5b4132827d058e 0x61407f806b0122) (w 0x3fe0358184814b 0x125c259812b0075 0x1c9c243848f0e5e 0x54c0b2808f002e))) (q (q (w 0xac34581810156 0x9fc13e82170526 0x3fc0b6807d04ca 0x14740488185014a) (w 0x1c14114820a8123 0x1a419384e30426 0xbc40b682f1010e 0x121413280910b62)) (q (w 0x2fc289408784ca 0x3fe23c8104814b 0x143404380a50a26 0x51c0ce408789f6) (w 0x4ae0558728820b 0x9fc10b820b0e36 0x21c1328065094a 0x51e04882f705ea)))) (q (q (q (w 0x1a4a0c2c391089d 0x1c2438f449d84ca 0x121c15f84970306 0x4ac13282930056) (w 0x5b403284a5042e 0x12740488087028e 0x21e0a3816d00fa 0x574132846d04fd)) (q (w 0xe441dc412b810e 0x5c04c85d0828f 0x1cc42618705002a 0x85c105827b010e) (w 0x124c04882f705ea 0x266095808704ca 0x19b41bd84030951 0x5c0d78164857f))) (q (q (w 0x1f43938451011e 0x85c13d82650e1a 0x24434585c70056 0x5b41328293010e) (w 0x46438742f58132 0xc04185820e85ef 0x53c36d86710617 0xf72249c0bf08f2)) (q (w 0x11341b983d30dfa 0x1c421dbc231076e 0x794105858705ee 0x124c28c82cd076e) (w 0x24417a850d08f2 0x4ac10b827b058e 0x21c149816d00fe 0x13ca048c09904ca))))) (q (q (q (q (w 0xae415d80b5027e 0xa4c0ef80910a26 0x9e409581c304f6 0x26420d8265051e) (w 0x123a043c0870466 0x3342cf409180fe 0x10fc10f83308133 0x10bc232830d09da)) (q (w 0x50c1d083c8819b 0x4fe2d6843d0257 0xd2a119c4750cd9 0x19741af427b8872) (w 0xaee23886048573 0xbd620784610b69 0x147217bc6810a25 0xfec2c543318d02))) (q (q (w 0x4fe12a813e86bf 0xe861d184150dad 0xfaa1dbc1a70291 0xdfc0ce43dd819e) (w 0x83a1f5c1b90882 0x51a21cc2db05c6 0x8d40fb44938266 0xd3a251c2050412)) (q (w 0xd6a252c3db07ce 0x1c841914025804a 0xa425686f286b7 0x138e0f185a88987) (w 0x58c228801704fd 0xe940d485cc8b17 0xfb434c459f882a 0x83a2d4c4030466)))) (q (q (q (w 0x1394218825504ba 0xf8c0b244e58466 0x4c0b243e38c22 0x173609c84948b6b) (w 0x2fc0e081050375 0x6ee348819e820b 0x8f4309460588b2 0x83a303c42f08ae)) (q (w 0xcd4197866705b6 0x2943334611814a 0x199e180820e8c5b 0x184619a862d0c22) (w 0x67a316c2c3041d 0xbc42e5468b86fe 0x1af415b85128b97 0x1a462868473084a))) (q (q (w 0xe64364868b0789 0x34c1a74215842a 0x1afc265468b83ae 0xd6e132827d06b6) (w 0x5140e886ad041d 0x1a620a2c3490862 0xf7c15c44cb8806 0x29c22181bd07b6)) (q (w 0x113419381930852 0x89c11882290dc6 0xb1c16782c903ca 0x5b40ef802b06b6) (w 0x112c13282f10b62 0x70c37b834e844f 0x51215cc56b0463 0x100c2f7865107da)))))) (q (q (q (q (q (w 0xe942f8414586f6 0xd6e1d28360859f 0x2642b985c301d1 0x55e19d8157019e) (w 0x134036802b0cf1 0x9f42d8816d0646 0x13616882f104ca 0x1b60eb80d10d4d)) (q (w 0xb3a0ebc6910a35 0x636301818d033e 0x67e28c81450a29 0x71c16487370899) (w 0x114413e83d30b62 0x71e132856b0b16 0x1414026c36d0099 0x21c2e98509028a))) (q (q (w 0x97c2cc819c8593 0x53c0528513037a 0xb261648519037b 0xc9416384b70339) (w 0x53c0dc8575014e 0xb240de82cf8a32 0x6f4082853c837b 0x15320dec2c9059e)) (q (w 0x89e04384fb044e 0xb262b587290981 0xec4043836f044d 0xb1c0528490844f) (w 0x9942e2840304fa 0xb5413e42cf810e 0xb3a164c2650592 0x89e1d8846d044e)))) (q (q (q (w 0xb3e2a681570b89 0x6f404383b1044e 0x147410a8516837b 0x53c2af81b8842b) (w 0x89431641b98a32 0x155c2b684590c0e 0x10bc20a84030376 0xec428e854d0b8a)) (q (w 0x6f404381b90377 0x41608285128373 0x22403f807d0591 0x6e41788104837b) (w 0xdb410a85c4820b 0x4140dcc087067a 0x6ec0cf421583ae 0x75c0828087042a))) (q (q (w 0x67e1cd85f6820b 0x145a026c04d010d 0x1340cfc513033e 0xcf42e2808706da) (w 0x8c2026c573010e 0xafa0ddc56b0676 0x9942b581c30c56 0x153210ac51500ca)) (q (w 0x100c27d80870376 0x180c02682150a2a 0x62c032818702ee 0x1bc42428540809b) (w 0x1941bd83c5073e 0x14740c6854c8377 0x6e42b985150376 0x61c04382650c06))))) (q (q (q (q (w 0x1360eb8105009a 0x41604383710c79 0x11341aa81c70a25 0x1fc03e858b07a6) (w 0x21c132816d0526 0x5b4178851282db 0x75c082846d09f6 0x150a082c04d08f2)) (q (w 0x4120b6c54506de 0x11dc0eb8087059e 0x119c28e4105809a 0x1362868105009a) (w 0x105407a85c306b5 0x61e0e88382820b 0x47e093811f0789 0x1a6a0dcc07d07c5))) (q (q (w 0x90c1bc41bb849e 0x10fc10f84ec838f 0x75e099858483a3 0x179205cc0b9036d) (w 0xc3c26f42158556 0x89e20c8642843f 0x19c202ac2a700a9 0xff41d5423188ea)) (q (w 0xb3e205868a8593 0xd9a191c4750de1 0xdbc2fe43198632 0xd6e19185f886ab) (w 0x1b2a09fc475027d 0x1314360436188e2 0x69c32a43678c26 0x6ec333832a86f3)))) (q (q (q (w 0xaec2d985408377 0xe0e132835f0a16 0xaec1d5c5cb0a25 0xbd428e43838706) (w 0xbd61c182bb0756 0x42622081090381 0x116a0e0c07b0cb1 0xe0e1ce86ab076e)) (q (w 0x81c1b182390759 0x7bc06f8035008e 0x70c2548446806b 0xbd428d4047858e) (w 0x40e08183b88473 0x10bc2cf83790d91 0x188c2b642f588c6 0x484161845a86f3))) (q (q (w 0xdec09183c505ce 0x17bc2d6839f0cda 0x9f2091c463085e 0x11e132856b008e) (w 0x48c2f7825f0635 0x48e1bd842f08c6 0xae603781810571 0x1302161c24f0d51)) (q (w 0xe04082431b8422 0x69c35d83130292 0x118c36483990d0e 0xe0628e8313885e) (w 0x52407a837f09dd 0x118c3648697034e 0x69e1c083e70a3a 0xe06282836d0a0d))))))) (q (q (q (q (q (q (w 0x145411c86eb010d 0x1c142bf41a7834e 0x72c38e86b90526 0x15ac13e81c3042e) (w 0x106c132827900d6 0x13ec0d38239009a 0x8c0dc43ab8a2a 0x11c047808902ee)) (q (w 0xcf4132806b016e 0x144a0dcc04d0806 0x1940de43b78ba6 0x4bc2df83cc837b) (w 0x5dc058812f836e 0x140c231856d058e 0x1341db850b0e4a 0xeac1bd8403067a))) (q (q (w 0x30421643b78762 0x9fc0bb81c302ca 0xdec2018265008e 0xdec0dc8512808f) (w 0x1a0428141b98756 0x6e60dc804d076e 0x11e1d5806f008d 0x54427880af0379)) (q (w 0xcf40dc80470646 0x69a023c04d0756 0x1272037c04d05ee 0x11c067842d0386) (w 0x187407a406f80de 0x67a057c4070b5a 0xc7405783530286 0x9f41638143896e)))) (q (q (q (w 0x1bc23a804704ca 0x8e404386ed00ca 0x17bc09f820e82a3 0x132c16d82e307da) (w 0x11d40a880cf0b52 0x5b2023c04700de 0x11c2e2406f8a8e 0x13ea09fc239010e)) (q (w 0x4fc201833b0572 0x8e4043854d009a 0x1c1c2ac404d808e 0x21c2a6813f009a) (w 0x11e03280470472 0x13a2026c15502c5 0x22209fc3d30c8e 0x1fc044415180fa))) (q (q (w 0x59406284d682db 0x6cc0cb819f8e5e 0x8fc15e8292834f 0xa520dcc4c909a6) (w 0x134c0dc82bd00fe 0x8fe38581b2837b 0x155a132c4730b6d 0x7c14242b9831a)) (q (w 0xa3200fc1db0b5e 0x76e202842f09d6 0x16c413583f90c29 0xbc41938243098e) (w 0xa36369832684d7 0x1c8a15ec72b0899 0x6d217bc3730766 0x6d638581b303ae))))) (q (q (q (q (w 0x3a400d810d01a9 0xb74172820e8037 0x43609080f481d3 0x67a090c3a3041d) (w 0x168428741d78266 0x1c2a191c51b008e 0x3442d743ab8272 0x12fc1a243b38676)) (q (w 0x1b021dbc013002a 0x86437343c587da 0x171c0c283450686 0x8661e983d702be) (w 0x124c371842b0c2d 0x1c1424480f10722 0x1cbc0bc8219086e 0x6c2078c07f00fa))) (q (q (w 0xdc403f80f103ae 0x5e62c2819e81e3 0x6c60cb81af033d 0x6bc044807d0121) (w 0x12ca048c161086e 0x6da0bdc17b0306 0xbea0d7c1b30756 0xae4314821985ca)) (q (w 0xd0e28e855f082a 0x82418081cf041d 0x984158832d0586 0x29c059803709e6) (w 0x143c17080890116 0x541a2408b808e 0x23c1eb815f0587 0x6c40cf8091091e)))) (q (q (q (w 0x171407881970e16 0x1cbc03f807d0a32 0xfbc33440918a2a 0x6ec078c37d0ad2) (w 0xac4048847504be 0x11c28782e1080a 0x119418683668123 0x16120afc42f082a)) (q (w 0x3be0da81af01de 0x9cc005802d0069 0x1ec158867507d2 0x147404883b30676) (w 0x22c20282e102be 0xd6023850f0a1a 0x24401a847509c9 0xb84045815f0a3a))) (q (q (w 0x1434023850f080a 0x90c0dc403589f6 0x1b92045c2f101de 0x5e4385803b0262) (w 0x1cbc243848f092e 0x24409f84368123 0x1452048c0b70e5e 0x22c28c80910ac6)) (q (w 0x16ec17883270426 0x11c287840506a6 0x22403f807d011e 0xedc241408b816e) (w 0x101428a85c5077a 0x24628c80470a1e 0x9cc04982dd0589 0x7a400582fb041e)))))) (q (q (q (q (q (w 0xecc08285f5030e 0x1014048833b0132 0x1fc03e80470a1e 0x8641e24091885e) (w 0xc4c36486610d0e 0x10bc20a809108c6 0x224047808b0a3a 0x143401a8513016e)) (q (w 0x13ec023850f080a 0xac430840358646 0xc740528479063a 0x246023850f0117) (w 0x144a049c0ad0111 0xaf2077c091015a 0x5bc1e985c70976 0x90c0b281630372))) (q (q (w 0xc9c19282130026 0xd0a082c2f104d6 0x180c30e4131880a 0xf2c2cc839b01ea) (w 0x146431e814f027f 0xc9412082c7020a 0xbc4077808f064e 0x24c03e807f0262)) (q (w 0xd40d580910a26 0x11c27d850f080a 0x9cc03b403586a6 0xac41708675050a) (w 0x3dc0db409183a6 0xd2049c17f02ca 0x764107403580c6 0x41605b81b281df)))) (q (q (q (w 0x176a0b1c03509f5 0x6a4096416f823a 0x15f2022c141008a 0x1ad4346412d85a6) (w 0x506202837b03a6 0x101416e82710505 0x110c04b819082f3 0xfa416e82c503b6)) (q (w 0x10143478459041e 0x5fe217865f05f6 0x67e30182fb037d 0x10140cf86250aad) (w 0x67e0d2868f0cbe 0x69613183d50515 0x6741f880cb02d1 0x62c0a7858107d6))) (q (q (w 0x10bc0d486c08197 0x6c61f685ee833b 0x3ba0dac0630cfd 0x3be33682bf0862) (w 0x7660a786b10c05 0xda210cc18b07b9 0x3861d380e103e6 0x160c06783f102d1)) (q (w 0xc241d041f38316 0x2be25b80ae84c7 0xfe2135c2d30651 0x5b4105824d0072) (w 0x127c031808f02a2 0xe617883270426 0x5b632f82fb0865 0x9342be8183026d))))) (q (q (q (q (w 0xc9c109849f0da6 0x134a09bc2f10c82 0x6dc0d783b50856 0x17840b98198835f) (w 0x10a432241738b0e 0x386070820e8333 0x6662f0819906a9 0x2c40db87170dc9)) (q (w 0x5ec0b78446849b 0x2c40db86e502ee 0x23c007809a82df 0x9142bb400f80c2) (w 0x6dc0b7817709a6 0x69414b40618162 0x23402b863f004e 0x3c38280c70cb2))) (q (q (w 0x82c2be84a702e2 0xbbc05882d30de6 0x3c021409b85d6 0x9aa007c171013e) (w 0x7840d04043848a 0xbc4146409f871a 0xb1c1658060818f 0x161c08c817282df)) (q (w 0x4741cb41198e22 0x4761e881a3089a 0xa4c14a802b03c9 0xbac16583248057) (w 0x15f4007810482e3 0x134c099813902f6 0x3e021848d0936 0xc9412082c7027d)))) (q (q (q (w 0x67a09fc477064e 0xb2c30a417388ee 0x10aa0cfc327064a 0x16f427941a38716) (w 0xa2e23b86a283cb 0x1014231819d02fd 0xb1c0bb812e82ff 0x10bc35b84630bde)) (q (w 0x5cc286412f86f6 0x5fe0b9817e833b 0xb1404b81db01e9 0xe0c10782dd04e2) (w 0x10bc231865f037e 0x1040258602837f 0x18fa025c5570176 0x84c14c82290596))) (q (q (w 0x9aa05dc327064a 0xec05d86f3048e 0x1642448487092e 0x11dc06540bb8022) (w 0x76e0e982028197 0x13ca0bfc17f0a31 0x120a025c50d0096 0x224046826d00ce)) (q (w 0x19e14c81e3052a 0xb1c0bf82490095 0x101419383250482 0x147414680388097) (w 0x10ac266417f8096 0x147408c838b0972 0xc9c109817f0486 0x58c28b84fb0096))))))))) (q (q (q (q (q (q (q (q (w 0x197c17d81be8097 0x2a0bfc51908c6 0x75a01fc03d007e 0x1454270818100c6) (w 0x154414941d780fe 0x1040eb81db03be 0x10141de824109e6 0x5fc1de8067064e)) (q (w 0x19e217804b080a 0x22414c80270175 0x36436a4027811a 0x67c1da8133095e) (w 0xc9c121832502de 0x19e03384fa82ff 0x147401cc0c70071 0x174406282c283af))) (q (q (w 0x58425e819a818b 0x67c1da8133020a 0xc9c270818100c6 0x18c4126419b83ae) (w 0x84c0b8813709a6 0x6b40cc4137818e 0xec40d785870902 0x66c28580c7026e)) (q (w 0xc7420d840500ce 0xb1c10983270356 0x58c28b804b064a 0x10ac0cb83968097) (w 0x12fc01440678b1e 0x23c14887050026 0x82c25680630112 0x66617582ef0de6)))) (q (q (q (w 0x67428c819b8086 0x12c17884fb0a3a 0x6ae17481be833b 0x66602582d30331) (w 0x1fc02480130279 0x23c049811502aa 0x4140b281610112 0xca4270818100c6)) (q (w 0x12a024c19d0332 0x412024c0490336 0x3ec025c17b0136 0x10c09c813309a6) (w 0xbbc194855d058e 0x12427d40fb85d6 0x1462024c1630a2e 0x5b209ec50d0296))) (q (q (w 0xb1c28c804908c6 0x195c2ad414b864a 0x77c1ae416d8092 0xed409981db01b2) (w 0x5fc0b784af0a2a 0x90c1208325033e 0xef42798041064e 0x1fc0a5842f080a)) (q (w 0x3660b6850d004e 0x101428680cb0a31 0x12f408c414b8092 0x3640a5851d033e) (w 0x46409b851c8233 0x10a4030414b81b2 0x17842c3842b035a 0x52c063838b035e))))) (q (q (q (q (w 0xc9410982c70a3a 0x101406c8119064e 0x184c10c860e81b3 0x1434233818b0abe) (w 0xba428e813d0762 0x4e4163809a8233 0x4140db8111001e 0x57420281770b5a)) (q (w 0x26e17582ef0092 0xd0406081c30b11 0x101422383730c72 0x138c01241058672) (w 0xca412280590176 0x15c0088105058e 0xce41758089011a 0x46420283bd0136))) (q (q (w 0x4606c804905e2 0x13340e483750c69 0x1f401484ab090e 0xce4008829100fe) (w 0x4606c82eb05de 0x117c22d83e704f5 0x3c18f80fb0712 0x5dc2d681b70352)) (q (w 0xbac17782e902ba 0xbc408c8405077a 0x14640088515019e 0x12421780d90356) (w 0xa4402184c2804b 0xcdc0b580570112 0x33c012859707ea 0x6ac28c80110a2a)))) (q (q (q (w 0x10bc02480d9080a 0x4606c82f10a3a 0x16b42e183a50089 0xd02012c18f0312) (w 0x1c141ea81a5002e 0x84c0b8819f0056 0x111c1b983270486 0x14641de84f3004a)) (q (w 0x4428b802705ea 0xb1c21784050092 0xa60b6850d064a 0x120c0098015068d) (w 0x1fc0148057011e 0x94223837300fa 0xbd428c83bd09e6 0x1240088517004e))) (q (q (w 0xc94163842f080a 0x1a52012c16d0a1a 0x11628a8029819e 0x4428b8049004a) (w 0x1f60a7813e804b 0x5341ea85ed01d9 0xbdc0f2802b0082 0x127c163807d0a32)) (q (w 0xa3419383250426 0x10140c581570a2a 0x1f600885170092 0x147403e81370a19) (w 0x124c0bd408d804a 0x6bc0de817705ee 0xc9410982c7011a 0x1f428680c7064e)))))) (q (q (q (q (q (w 0x4420280250a3a 0x4e4099804a804b 0x10141948577058e 0xba434185ad02ba) (w 0x146402184d3085e 0x143428e804905ea 0xbc400885170262 0x12e01282eb05de)) (q (w 0xb74172812108bd 0x3c37280610326 0xbbc174804b063e 0x14641de841505d6) (w 0x10bc202804905ea 0x145c098850d0a3a 0x11401282f10022 0x2b400880490a2e))) (q (q (w 0x4608f859a801f 0x58c00781730a99 0x96431280ee804b 0x154c0a2828b03b2) (w 0x11dc1b6836f0702 0xdbc0b1851d0072 0x58c007854d001e 0x14340b18517004a)) (q (w 0xe61a986ec804b 0xdb4012812f0a29 0xec40eb4025801e 0xdbc28c84fb004a) (w 0x9600781630a2e 0xe406781d30859 0x143201cc025001e 0x11601284050196)))) (q (q (q (w 0xe401282f50a2d 0x474033802a8093 0x84c03f81b909ce 0xbc42dd8027064e) (w 0x114024851d018e 0x1712013c3b10072 0x94013854d0052 0x111a007c0ad001e)) (q (w 0xfb420286e90d9e 0x55403f8350804b 0x584044809302ca 0x23a013c18100c6) (w 0x18c01380298b6a 0x33c0b140278302 0x1014078402b8d2a 0x92a01cc2b105c2))) (q (q (w 0x133438584db0b56 0xeec1bb837509a6 0xbc0ff40458772 0x3c28940498412) (w 0x97c15881ba8097 0x13e2030c2e10072 0x22c02540678152 0x3dc1aa407d8a1a)) (q (w 0x78c37c81f5092a 0x189c04f85e70856 0x65c19c85190716 0x11d4030408b832a) (w 0x97c0dd40618096 0x6dc05e85d4811b 0x14640bb80ab019a 0x147417084050ae2))))) (q (q (q (q (w 0x26e03e80610096 0x78c02286370b99 0x189c21585e70c96 0x22c28c838b013e) (w 0x2ac013400f801e 0x26c0078514804f 0x3e03e806100de 0x19d2022c47903e5)) (q (w 0x1be06780618d8e 0x182013c33d004d 0xb84030c09101a2 0x13f203ec04b02ba) (w 0x114030408b80de 0xb84202807d0116 0x3a022c00f0096 0x13ea013c045004e))) (q (q (w 0x9c02582e100de 0x58c007c517001e 0xfcc1f486cc804f 0x111c305816a808b) (w 0x135407085ac80c3 0xfcc13881cf00c2 0x19ac1f483ef07ee 0xac417084050c02)) (q (w 0x1be07980ae80c3 0x11ea03ec4750285 0x81c111824f0cba 0x37c01e804506c6) (w 0x1cc03a800b03de 0x3c158807d00c2 0xac013804b05c2 0xf8414d400f801e)))) (q (q (q (w 0xae2d2827c804f 0x2a022c4650c35 0x97c35081d1059e 0x97c33a81d08097) (w 0x642030c2db0862 0xf9c22183850096 0x25404b86b307b6 0x10c410685910142)) (q (w 0xcac12f832f017e 0x9c4030404b85b6 0x14e203ac52d0af6 0xcac03a80470096) (w 0x104c288404b85b6 0xfec12f81d10592 0x143a03ac43105b6 0x74416483e900c2))) (q (q (w 0xfec03a823904be 0xb6c19584310096 0x18637a84428097 0x4ec03084e109fd) (w 0x147c27a825f0a56 0xb6c2188047001e 0x1d62eb853680c3 0x1acc25280d30015)) (q (w 0x1f6350829d03f2 0x1f4290807509ed 0x12c030825f03a2 0x5dc19580bd014e) (w 0x25c0c880a1012a 0x10fc087832f017e 0x1f621882db0886 0x13dc03ac25f00e9))))))) (q (q (q (q (q (q (w 0x5dc03e85910a42 0x12c03084310886 0xcbc05e80a7017e 0x1d203ec2db0656) (w 0x148427b85010302 0x101c16280a1053e 0x18403e83db07c2 0x10c405f80bd0096)) (q (w 0xb6c19780a70656 0x1860f3829a8097 0xa9c02a80770c01 0xaac030405584de) (w 0xc0c33240618606 0xfcc14d40758556 0x1f6201834f094a 0x1552045c4170dad))) (q (q (w 0xbf4025409187b6 0x9e1ed8026812b 0x2a04bc0bf01fd 0xe3c229409b8d42) (w 0x7c435d409f85e6 0xc1438c40a18746 0x8c0e240a9882e 0x2be31d8089011e)) (q (w 0x9f4011801504cd 0x2ee044808f0502 0x1444063c0470a1d 0x3461228618819b) (w 0x34e023800f0a4d 0x36618a830f041d 0x22a070c42705f1 0x9a413e408b860a)))) (q (q (q (w 0x8ac05d405f80be 0x2fe05f85e881df 0x2ce09d80b3036d 0xa0a078c2610bb1) (w 0xc0c01840f3856a 0xc617e803081f7 0xa7207fc4650095 0x196a082c23b047a)) (q (w 0x592087c273081a 0xcca07bc0f901ee 0x1da051c1050146 0x11ac3434105800a) (w 0x8d422484448223 0x3643434119846e 0x10bc23183990dde 0x119c20b8604823b))) (q (q (w 0x1b6036800a823f 0x7ac19d812706c9 0x4861d483ad0832 0x1362022c3050089) (w 0x4be1ce8315082e 0xb12004c0090209 0x3ca010c2830042 0x118c32f40f387fe)) (q (w 0x1b0409485a6820b 0x432094c42f08b2 0x14e2083c175020e 0x992086c52d008e) (w 0xbfc07f413187f6 0x4ce201818681ff 0x3c2018c2750061 0xc5408c40bd817a))))) (q (q (q (q (w 0x46623b814481e3 0x4a2026c05b0099 0x9e1828465004e 0x16e28f80470a41) (w 0x4de20c833b0ac9 0x4e6023800f0a51 0x772070c2c101c1 0xf2209ec1ff0442)) (q (w 0xe7412a845b020e 0xb6c171820f0612 0x10bc119837b0bde 0x4fe0c584fa820f) (w 0xc601880fb041d 0x14aa07dc4750b25 0xad429b8143808e 0x5162398425055e))) (q (q (w 0x1401e80d50b19 0x3040318164800b 0x5dc1e581fd0b1a 0x140718125024e) (w 0x53c0ae801b06fe 0x1623e8131084a 0xf341d781fd0021 0xdec0024011829e)) (q (w 0x109422581310022 0x11c297400588fa 0x198c20f835f0af2 0x32a002c00508fa) (w 0x51400284fb0802 0x15240078142800b 0x6e04182a28023 0x59a057c653015d)))) (q (q (q (w 0x62c319855b0c1a 0x14d402385288197 0x38e09c853481ab 0x332069c0d30a61) (w 0x1044092c2b5055e 0x2e609d80b8824f 0x169a016c02d0bf5 0x2ba098c3a3062a)) (q (w 0x57a057c0ad05a2 0x28a09cc2630872 0xc14022808b01e2 0x146405984f28147) (w 0xddc06186768167 0x1014010828681e3 0x13ea09dc43105ba 0x19cc27641458632))) (q (q (w 0x55e041829c8297 0x115a07dc25d01f5 0x13ea0afc39f0d4a 0x153c1dd415982b2) (w 0x4041aa41638722 0x2ac03180928203 0x5a60b484fa8127 0x1da0b3c16709f5)) (q (w 0x1cc27d407782ba 0x5ae20384fa80e7 0x13ea0b6c40b09f5 0x16b427d40cf819e) (w 0x5c62f984fa82df 0x13ea0b9c60f09f5 0x156c27d41758542 0x5fe1df84fa82f7)))))) (q (q (q (q (q (w 0x13ea0c3c42109f5 0x57401a4189859e 0x48e09184fa806b 0x152037c06f09f5) (w 0x43c27d405582ba 0x25e04b84fa821f 0x13ea004c15d0011 0x165421b40cb8196)) (q (w 0xf64268415d8396 0x54009818b84fe 0x7ac21c80268027 0x22c20b82ab0746) (w 0x119415580a2802b 0x1640a840278152 0xaac018813a80b3 0x82018c2fd04de))) (q (q (w 0xf6c1f282870d42 0x9bc15582fd0062 0xa1c029809a8043 0x1840f3801907b6) (w 0x9bc15582a3049e 0x64010820e8033 0x11d436e40198d3a 0x1a840c3800a8043)) (q (w 0x6c107403180aa 0xc400c82df05b2 0xb6c171864c8033 0x10d418784548037) (w 0x4fc08c4031882e 0x15600780cc80a7 0x64288408b851e 0x22c289809b8a1e)))) (q (q (q (w 0xcd4025820e8147 0xc1c025c2ab00ea 0x144c0668479014a 0x65c28680a304f2) (w 0xca4190809c80eb 0x28e067834c813b 0x1892052c2cb0259 0x74c0ff821d04a2)) (q (w 0x1a740bc820e8153 0x167208cc6af03a6 0xb1c0e98063015a 0x4b417080d2825b) (w 0x3941e3412d8232 0xd42ff823b0946 0x74c0bc837b01d2 0x46409685390152))) (q (q (w 0xf0a01ac1d3085a 0x7ec11d837b08de 0xd409384a303ee 0xd60e980a90232) (w 0x2601a80090281 0xfcc139801f00ed 0x10240048283050a 0xfcc0ba400983a6)) (q (w 0xf04075401f8312 0x12401780330146 0x24087801f0016 0xf4102402f83a6) (w 0x43c00f800b005e 0x83a004c1d30012 0x8f4312401f84e2 0x42c23186b70786))))) (q (q (q (q (w 0xbe0e9837b020a 0x24154800f0a21 0xd6368854a8067 0xf621d812b02dd) (w 0x1260e9837b0145 0x94401780ad0069 0x14e4158853f01d2 0x2415482b50066)) (q (w 0x941a44009858e 0x1240e9840906f6 0x74c21680c10012 0x61c039800a8013) (w 0x177c14940258d8a 0xbe177838d03c2 0x62a019c2570655 0xd241a581c30182))) (q (q (w 0x46c1ac403580d6 0xd62024c38b02c6 0x2ea051c54f0226 0x572054c2810422) (w 0x3fc019407180e2 0xce155830508ca 0x12a05dc257017d 0x152a025c30708f2)) (q (w 0x25405d40bf88fe 0x2fa05dc4790556 0x14ec023852f001e 0xb44287400f8176) (w 0x2fe02385108177 0x604080010075 0x2060b5817f0195 0x4fc0bd82250c65)))) (q (q (q (w 0xfb408840cb82d6 0x1932050c3150142 0x7b4137869d0276 0x24c08a84d681cb) (w 0x2240db80230366 0x24e0318181011e 0x1442075c42f06f1 0x1054098405580aa)) (q (w 0x42e004812281ff 0x41a087c42f023d 0x641ad410788ca 0x28e08b80a28223) (w 0x4a01ec43d0079 0x194057401380d2 0x604014809280d3 0x39a014c0ab00c6))) (q (q (w 0x74005409381ae 0xcec0908237005a 0x760f58419044e 0x10fc0b7821d02bd) (w 0x5ac217837d01d6 0x2be18185ce805b 0xaa06bc1b10995 0x1442015c177058e)) (q (w 0x144a043c50f010e 0x1bea073c50d0e2a 0xcc03082c700d6 0x10e2019c417008a) (w 0xc142348685025e 0xce28780e70066 0x352022c0470a6d 0x34a022c04506de)))))))) (q (q (q (q (q (q (q (w 0x34e01980618e2a 0xdb429b81070a65 0x354023808706de 0xcc02d803301a6) (w 0x3bc39640338a1e 0x2dc05d80650b92 0x34e28980b70c5e 0x34c01981450a31)) (q (w 0x39e04380d58a1a 0x9e0198145004d 0x352043c08701ce 0x1140434027804e) (w 0xdb42994045804e 0x11402380e30216 0x143c01380870066 0x10407640278c3e))) (q (q (w 0x2b40214033829a 0x143c01380be808b 0x9d40ad806c804f 0x100c04c820f01ea) (w 0x37406f833b0266 0x105419d81e9026e 0x3b419f866e80db 0xfcc060827f0d12)) (q (w 0xc152804d04d2 0x22401b802300f6 0x2dc0388649011e 0xa3c28c85130a2a) (w 0x1b42e2806b03d6 0x9c28684150896 0x1b402d806100db 0x9c00a80cc80b7)))) (q (q (q (w 0x2fc013811d00b6 0x3ac18782e6802b 0x634201810f0572 0x187c00a405b88ce) (w 0x2841074015817e 0x1861cc846b0062 0x1b628c80d30a19 0x118c0168031041d)) (q (w 0x10540368399025e 0xb602a8015004e 0xc6016805b004d 0x15c05385c1043d) (w 0x20408480ff041e 0x10bc065813f02d6 0x5420a803108ce 0x182018c02703d6))) (q (q (w 0x53c23583990bba 0x2fc013802d0062 0x9c0b58138805b 0x56287802d002a) (w 0x1a7406c80e50535 0x54154826f082e 0xfec0928422804f 0x254057820e805b)) (q (w 0xeea018c47501f6 0x4c02e4057826a 0x8c4326811080b7 0x1761558475012a) (w 0xb200dc01b0279 0xd02016c51b0826 0xb5a030c21b042e 0x60411f406d899e))))) (q (q (q (q (w 0x184269806d0162 0xce407880470346 0x434170802080c3 0x1b60c081a68043) (w 0x43401080390615 0xe601685108043 0x1582038c2f10a39 0x20628d850d08e6)) (q (w 0xf941f485690295 0x1da043c3fb083a 0x34079828504e6 0x12c428a848903a6) (w 0x49c28b802f00c2 0xb1c09280470a1e 0x96c129801e801b 0x14540e9820901e6))) (q (q (w 0xb4c165800d06d6 0x13cc0208325058e 0x6d405c805900fe 0x143c09280810302) (w 0x49c023851d0a2e 0x146401c80710a36 0x118420e400d815a 0x11c28d840f0a1e)) (q (w 0x362898039001a 0xadc28782e1010d 0x11c40168511008e 0x83a006c00d0a36) (w 0x198c28f401f84a6 0x146c00683b1000a 0x1423e850c800b 0xe2002c00d0a36)))) (q (q (q (w 0x1b2002c005008e 0x145403181b500fe 0x2dc01c800d0012 0x1892002c0050a26) (w 0xffc26e8129073a 0x41417d8105081e 0x143c00680050a3a 0xb8404840058a36)) (q (w 0xdf4046402d8bc6 0x146c15982e1005a 0x11c002850f001a 0x146c006846f0072) (w 0x3607c8102800b 0x592016c22f01c1 0x3400280f70202 0x9c28e400d8716))) (q (q (w 0x9c290402f8a22 0xb8401840398a4a 0x5f40b04031854e 0xbb40cf405982a6) (w 0x11402c84b50966 0x23a022c063015a 0x18c33d80618046 0x186030808880db)) (q (w 0xea02bc24900ad 0x82c1e98499086e 0x201dc09f030a 0xeec30a84990942) (w 0x23c036803b022a 0x15c056867d093e 0x1502000c39101a2 0x3e2888027001e)))))) (q (q (q (q (q (w 0xa6c1038277007d 0xaac10a8257060e 0x19f2013c1eb0832 0x145c288856700f6) (w 0x5c18d403b8a1e 0x1b4245832900be 0x2b403482d10c12 0x144a00bc03b00d6)) (q (w 0x5c2888517004e 0x8c168805a802f 0x18c056867d011e 0xb540e6403b8a1e) (w 0x14402f80c904fe 0x8c0098003009a 0x1460358089011e 0x5e002808b002d))) (q (q (w 0x51a00fc25b003d 0x1240518001038e 0x10c24f800d008a 0x141b78063015a) (w 0x2741924001802e 0x13406180a50afa 0x8b40628003009e 0x8c02c85150672)) (q (w 0x19f403180ad011e 0x53c04985e6801b 0x34060850d072a 0x8c0628003009a) (w 0x2b424f808f006e 0xce41b680630cfa 0x1428c80090a2a 0x1401780170002)))) (q (q (q (w 0xa4002808b0076 0x7c033867a8003 0x2c0ea820102f2 0xa7403d8083007e) (w 0xaa418880e50ade 0x114a004c0190d3a 0x68424a8075005a 0x3f41c980510bce)) (q (w 0x17c0b082cd05aa 0x1640018155009a 0x23c00980610cf6 0x144a001c00500d6) (w 0xc053850d0096 0xe004850f051e 0xfb42f7802b0cd9 0x148c201837b006a))) (q (q (w 0xdb41b785190a2a 0x143c001800500d6 0xe00280550012 0xa3c001800f0071) (w 0x4014800500aa 0x1c00e4001802e 0x1a7c0ab800a8007 0x3a40ea864d062e)) (q (w 0xaa4310828905ba 0xa002c40504de 0x1a7400240038556 0xaa42528084800b) (w 0x33c13781d3004a 0x16a2003c0550002 0x146a004c001019e 0x12942d14007800e))))) (q (q (q (q (w 0x1c00080cf03a6 0x2a2006c0bb000f 0xc9419482f300ca 0x1c287802f001a) (w 0xcc4287400d816e 0x36003800d002a 0x400680530a19 0x92405d8328801f)) (q (w 0x33c01984f3016a 0x34286800f0a32 0x3628d8001000e 0x143c02383870a21) (w 0x5a2006c00d000e 0x40b3400f8002 0x5e00080728027 0x5b200cc00102b1))) (q (q (w 0x409f401d8002 0x8e0008170803f 0x61a012c00102e5 0x40c440298002) (w 0xb6000806e8057 0xf2019c001012d 0x406740358002 0x10e412a80348003)) (q (w 0x423a800901ae 0x104c15685ea8013 0x144c0048518806b 0xac03c4009801a) (w 0x4c0078019000e 0x1f2007c01f0046 0xd5c13f81df0386 0x161c17483cf07a2)))) (q (q (q (w 0xe2c1558001089e 0x1534147802f0a2e 0x5400483b10006 0x3428980350a36) (w 0x3a009c0070a1e 0x1252000c001003a 0x2f41ae80b30306 0xa8c14e843903be)) (q (w 0x4c030807b032e 0xc1c03280ab0cb2 0xe2c000850d0e02 0xaac00185170a9a) (w 0xbc00a80090762 0x144c01a851b051e 0x334003850f001a 0x15bc0054001800e))) (q (q (w 0x5c18880290552 0x144428780050d3a 0x403485148007 0x146a001c0030a26) (w 0x1e00180058116 0x143c00386d90a31 0x26001828f017e 0x193a005c0c70005)) (q (w 0x428a400d8082 0x13cc0068326801f 0x3c31381df01b6 0x49c28b400d85e2) (w 0x4c15a800c8027 0x2400380ad0a1a 0x168a005c00b0006 0x400f8473004a))))))) (q (q (q (w 0x2c00483b1000e 0x11cc01285b8800f 0x11c00f808b0a5a 0x2c00483b10006) (w 0xe2898001000e 0xaac12f801b0d09 0x6000803108ea 0x418184390059)) (q (w 0xc02e814908ea 0x22c000c5190a22 0xa3c0108002800f 0xc22e8001000e) (w 0x1c0088000800f 0x1c0a1800306c2 0x1940e040018002 0x189c0ef8307053a))) (q (q (w 0xc04d82ab0002 0x401385168003 0x6288800f0006 0xc00080330a19) (w 0xa000c51b0116 0xbc000c0010576 0x1472001c51b000a 0xd7c00140018002)) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2712893 : (runProg 5 (evenMask 217) (s2712893,get4 s2712893 0) p2712893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u12 := (R (R (R Z3924 u27 27) u76 76) u91 91)
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u126 := (R (R (R Z4063 u27 27) u62 62) u91 91)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2712893 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1866 100),(R u121 Z2976 121),(R u1 Z5 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3315,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1083 21),(R u79 Z2412 79),Z4040,(R u21 Z1083 21)⟩,⟨(R u14 Z1512 14),Z2795,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1936 101),(R Z3101 u92 92),(R u65 Z70 65)⟩,⟨(R u79 Z751 79),Z2220,Z3430,(R u79 Z751 79)⟩,⟨(R u85 Z1157 85),Z2444,Z4069,(R u85 Z1157 85)⟩,⟨(R u79 Z1587 79),Z2842,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2011,(R u126 Z3206 126),(R u100 (R u84 Z186 84) 100)⟩,⟨Z883,(R u37 Z2287 37),Z3632,Z883⟩,⟨(R u84 Z1214 84),(R (R Z2562 u58 58) u178 178),Z4140,(R u84 Z1214 84)⟩,⟨(R Z1658 u92 92),Z2901,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u100 Z2055 100),(R u126 Z3291 126),(R u14 (R u12 Z470 12) 14)⟩,⟨Z981,(R u126 Z2367 126),Z3756,Z981⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2642 u116 116),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1782,(R u121 Z2933 121),Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u100 Z1870 100) u116 116),(R u121 Z2980 121),(R u65 Z25 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2167,Z3321,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1106 85),Z2416,Z4046,(R u85 Z1106 85)⟩,⟨(R u126 Z1533 126),Z2806,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1959 37),Z3105,(R u1 Z102 1)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u100 Z2251 100),Z3495,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1170 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4117,(R u85 Z1170 85)⟩,⟨(R u79 Z1599 79),(R Z2853 u117 117),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨Z372,Z2031,(R u126 Z3210 126),Z372⟩,⟨(R (R Z906 u17 17) u20 20),Z2330,Z3649,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),(R Z2588 u116 116),Z4162,(R u84 Z1221 84)⟩,⟨Z1731,Z2909,Z1731,Z1731⟩⟩,⟨⟨(R u12 Z474 12),(R u57 Z2074 57),Z3298,(R u12 Z474 12)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2382,Z3825,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1336 u92 92),Z2646,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 Z1797 100),(R u121 Z2937 121),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1906 37),(R u121 Z3027 121),(R u1 Z37 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2188,Z3327,(R (R Z644 u5 5) u15 15)⟩,⟨Z1129,(R u79 Z2421 79),(R (R Z4055 u27 27) u91 91),Z1129⟩,⟨(R Z1547 u78 78),Z2815,(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1970 37),(R u126 (R u121 Z3137 121) 126),(R u65 Z129 65)⟩,⟨(R u14 Z793 14),(R u100 Z2260 100),Z3521,(R u14 Z793 14)⟩,⟨Z1190,Z2485,Z4124,Z1190⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z2859,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z421 1),(R u100 Z2043 100),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z421 1)⟩,⟨(R u84 Z925 84),(R u14 Z2342 14),Z3665,(R u84 Z925 84)⟩,⟨(R u84 Z1227 84),(R Z2593 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z1750 100),(R u57 Z2924 57),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨Z479,(R u121 Z2096 121),(R u126 Z3302 126),Z479⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2388,Z3901,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1461 21),Z2658,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1808,(R u121 Z2941 121),Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1911 37),(R u121 Z3039 121),(R u65 Z63 65)⟩,⟨(R u14 Z687 14),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359,(R u14 Z687 14)⟩,⟨(R u21 Z1140 21),(R u79 Z2427 79),(R (R Z4061 u27 27) u91 91),(R u21 Z1140 21)⟩,⟨(R (R Z1574 u15 15) u27 27),Z2837,(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩⟩,⟨⟨(R u12 Z152 12),(R u101 Z1988 101),(R u126 Z3199 126),(R u12 Z152 12)⟩,⟨Z797,(R Z2272 u76 76),Z3608,Z797⟩,⟨Z1197,(R u57 Z2490 57),Z4130,Z1197⟩,⟨(R Z1654 u92 92),(R (R Z2881 u64 64) u184 184),(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u100 Z2049 100),Z3260,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2356,Z3689,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 Z1271 121),(R (R Z2616 u59 59) u179 179),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1755,(R u57 Z2928 57),Z1755,Z1755⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z2117,(R u126 Z3306 126),(R (R Z507 u76 76) u78 78)⟩,⟨(R u21 Z1078 21),(R Z2404 u15 15),Z3909,(R u21 Z1078 21)⟩,⟨Z1501,(R (R Z2778 u53 53) u62 62),Z1501,Z1501⟩,⟨(R u100 Z1845 100),(R u121 Z2945 121),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u100 Z1867 100) u116 116),(R u126 (R u121 Z2977 121) 126),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z551 79),Z2164,Z3317,(R u79 Z551 79)⟩,⟨(R u21 Z1085 21),Z2413,Z4041,(R u21 Z1085 21)⟩,⟨(R u14 Z1514 14),(R u126 Z2796 126),(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1937 101),(R (R Z3102 u92 92) u116 116),(R u1 Z90 1)⟩,⟨(R u79 Z756 79),Z2221,Z3445,(R u79 Z756 79)⟩,⟨(R u85 Z1159 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4070,(R u85 Z1159 85)⟩,⟨Z1588,Z2849,Z1588,Z1588⟩⟩,⟨⟨(R Z270 u5 5),Z2019,(R u126 Z3207 126),(R Z270 u5 5)⟩,⟨Z901,(R u101 Z2304 101),Z3635,Z901⟩,⟨(R u84 Z1215 84),(R (R Z2563 u58 58) u178 178),Z4141,(R u84 Z1215 84)⟩,⟨Z1712,(R Z2906 u116 116),Z1712,Z1712⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2064,(R u126 Z3292 126),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z988 u81 81) u91 91),(R u126 Z2369 126),Z3816,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2643 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1785,(R u121 Z2934 121),Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2981 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2168,Z3322,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1107 85),(R u79 Z2417 79),Z4049,(R u85 Z1107 85)⟩,⟨(R u126 Z1539 126),Z2811,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1960 37),(R u57 Z3117 57),(R u1 Z103 1)⟩,⟨(R u14 (R u12 Z789 12) 14),(R u100 Z2254 100),Z3500,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1171 85),Z2482,Z4120,(R u85 Z1171 85)⟩,⟨Z1606,(R Z2855 u117 117),Z1606,Z1606⟩⟩,⟨⟨Z404,(R Z2033 u36 36),Z3211,Z404⟩,⟨(R u84 Z920 84),(R u14 Z2333 14),Z3651,(R u84 Z920 84)⟩,⟨Z1223,(R Z2589 u116 116),Z4166,Z1223⟩,⟨Z1732,(R Z2910 u116 116),Z1732,Z1732⟩⟩,⟨⟨(R u12 Z475 12),(R u57 Z2076 57),Z3299,(R u12 Z475 12)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2383,Z3854,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1339,Z2648,Z1339,Z1339⟩,⟨(R u100 Z1799 100),(R u121 Z2938 121),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1907 37),(R u121 Z3028 121),(R u1 Z38 1)⟩,⟨(R u79 Z656 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,(R u79 Z656 79)⟩,⟨(R u21 Z1130 21),(R u79 Z2424 79),(R (R Z4056 u27 27) u91 91),(R u21 Z1130 21)⟩,⟨Z1553,Z2823,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1972 37),(R u126 (R u121 Z3138 121) 126),(R u65 Z130 65)⟩,⟨(R u12 Z794 12),Z2261,Z3524,(R u12 Z794 12)⟩,⟨Z1191,Z2486,Z4125,Z1191⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z2862,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z2044 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z434 65)⟩,⟨Z929,(R u14 Z2344 14),Z3666,Z929⟩,⟨(R u57 Z1242 57),Z2594,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z1752 100),(R u57 Z2925 57),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨Z495,(R u121 Z2100 121),(R u126 Z3303 126),Z495⟩,⟨(R u85 Z1066 85),Z2390,(R (R Z3902 u27 27) u91 91),(R u85 Z1066 85)⟩,⟨(R u21 Z1462 21),Z2753,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z1810,(R u121 Z2942 121),Z1810,Z1810⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1913 37),Z3052,(R u65 Z64 65)⟩,⟨(R (R u14 Z692 14) u142 142),Z2217,Z3372,(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1142 21),(R u79 Z2428 79),(R (R Z4062 u27 27) u91 91),(R u21 Z1142 21)⟩,⟨(R (R Z1579 u15 15) u27 27),Z2839,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u101 Z1996 101),(R u126 Z3200 126),(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z811 79),(R u37 Z2278 37),Z3611,(R u79 Z811 79)⟩,⟨Z1202,(R u121 Z2516 121),Z4132,Z1202⟩,⟨(R Z1655 u92 92),(R (R Z2884 u64 64) u184 184),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R u12 Z462 12),(R u100 Z2050 100),Z3261,(R u12 Z462 12)⟩,⟨(R u84 Z968 84),(R u126 Z2358 126),Z3690,(R u84 Z968 84)⟩,⟨(R u121 Z1280 121),(R (R Z2618 u59 59) u179 179),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1758,(R u121 Z2930 121),Z1758,Z1758⟩⟩,⟨⟨Z512,Z2135,Z3307,Z512⟩,⟨(R u21 Z1080 21),(R Z2406 u15 15),(R (R Z4034 u27 27) u91 91),(R u21 Z1080 21)⟩,⟨(R u14 Z1503 14),(R u126 Z2790 126),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u100 Z1851 100),(R u126 (R u121 Z2973 121) 126),(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u100 Z1868 100) u116 116),(R u126 (R u121 Z2978 121) 126),(R u65 Z19 65)⟩,⟨(R u79 Z556 79),Z2165,Z3318,(R u79 Z556 79)⟩,⟨(R u85 Z1103 85),Z2414,Z4042,(R u85 Z1103 85)⟩,⟨Z1527,(R u126 Z2797 126),Z1527,Z1527⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1939 101),(R (R Z3103 u92 92) u116 116),(R u1 Z91 1)⟩,⟨(R u79 Z775 79),Z2222,Z3488,(R u79 Z775 79)⟩,⟨(R u85 Z1166 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4078,(R u85 Z1166 85)⟩,⟨(R u79 Z1589 79),Z2850,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u79 Z334 79),Z2025,(R u126 Z3208 126),(R u79 Z334 79)⟩,⟨Z903,Z2325,Z3639,Z903⟩,⟨Z1217,(R (R Z2565 u58 58) u178 178),Z4144,Z1217⟩,⟨Z1729,(R Z2907 u116 116),Z1729,Z1729⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u57 Z2067 57),(R u126 Z3293 126),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u84 Z1027 84),(R u126 Z2372 126),Z3823,(R u84 Z1027 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2644 u116 116),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z2935 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1891 101),(R u121 Z2982 121),Z35⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2169,Z3323,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1109 85),(R u79 Z2418 79),(R (R Z4050 u27 27) u91 91),(R u85 Z1109 85)⟩,⟨(R u126 Z1541 126),Z2812,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1961 37),(R u57 Z3118 57),(R u65 Z117 65)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2255,Z3501,(R u14 (R u12 Z790 12) 14)⟩,⟨Z1180,Z2483,Z4121,Z1180⟩,⟨Z1608,(R Z2856 u117 117),Z1608,Z1608⟩⟩,⟨⟨(R u1 Z408 1),(R Z2034 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z408 1)⟩,⟨(R u84 Z922 84),(R u14 Z2336 14),Z3661,(R u84 Z922 84)⟩,⟨(R u84 Z1225 84),(R Z2590 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z2911 u116 116),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u14 Z477 14),(R u57 Z2080 57),Z3300,(R u14 Z477 14)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2385,Z3866,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R Z1340 u92 92),Z2649,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u100 Z1800 100),(R u121 Z2939 121),(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1909 37),(R u121 Z3036 121),(R u1 Z39 1)⟩,⟨(R u79 Z657 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351,(R u79 Z657 79)⟩,⟨(R u21 Z1131 21),Z2425,(R (R Z4057 u27 27) u91 91),(R u21 Z1131 21)⟩,⟨Z1557,Z2824,Z1557,Z1557⟩⟩,⟨⟨Z139,(R u101 Z1985 101),(R u121 Z3143 121),Z139⟩,⟨(R u12 Z795 12),(R u100 Z2263 100),Z3525,(R u12 Z795 12)⟩,⟨Z1192,Z2487,Z4126,Z1192⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2869,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z437 65),Z2045,Z3258,(R u65 Z437 65)⟩,⟨(R Z934 u81 81),(R u14 Z2347 14),Z3668,(R Z934 u81 81)⟩,⟨(R u57 Z1245 57),Z2600,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z1753 100),(R u57 Z2926 57),(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z505,(R u121 Z2102 121),(R u126 Z3304 126),Z505⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2394,Z3907,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1475 85),Z2765,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1811,(R u121 Z2943 121),Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1933 101),(R Z3099 u116 116),(R u65 Z65 65)⟩,⟨(R (R u14 Z693 14) u142 142),Z2218,Z3375,(R (R u14 Z693 14) u142 142)⟩,⟨(R u21 Z1144 21),Z2435,(R (R Z4064 u27 27) u91 91),(R u21 Z1144 21)⟩,⟨(R u79 Z1582 79),Z2840,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u101 Z1998 101),(R u126 Z3204 126),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u79 Z812 79),(R u37 Z2281 37),Z3612,(R u79 Z812 79)⟩,⟨(R Z1205 u20 20),Z2541,Z4137,(R Z1205 u20 20)⟩,⟨Z1656,(R (R Z2885 u64 64) u184 184),Z1656,Z1656⟩⟩,⟨⟨(R u12 Z463 12),Z2051,Z3262,(R u12 Z463 12)⟩,⟨(R u84 Z969 84),(R u126 Z2361 126),Z3746,(R u84 Z969 84)⟩,⟨Z1288,(R (R Z2619 u59 59) u179 179),Z1288,Z1288⟩,⟨(R Z1763 u97 97),(R u121 Z2931 121),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3308,(R u12 Z516 12)⟩,⟨(R u21 Z1081 21),Z2409,Z4035,(R u21 Z1081 21)⟩,⟨(R u14 Z1506 14),(R u126 Z2793 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u100 Z1862 100),(R u121 Z2974 121),(R u100 Z1862 100),(R u100 Z1862 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u100 Z1869 100) u116 116),(R u126 (R u121 Z2979 121) 126),(R u65 Z21 65)⟩,⟨(R u12 Z566 12),Z2166,Z3319,(R u12 Z566 12)⟩,⟨(R u85 Z1104 85),(R u79 Z2415 79),Z4043,(R u85 Z1104 85)⟩,⟨(R u126 Z1530 126),(R Z2802 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u1 Z92 1),Z1958,(R (R Z3104 u92 92) u116 116),(R u1 Z92 1)⟩,⟨Z777,Z2250,Z3491,Z777⟩,⟨(R u85 Z1168 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4115,(R u85 Z1168 85)⟩,⟨(R u79 Z1595 79),Z2851,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u79 Z343 79),Z2026,(R u126 Z3209 126),(R u79 Z343 79)⟩,⟨(R (R Z904 u17 17) u20 20),Z2329,Z3645,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),(R (R Z2567 u58 58) u178 178),Z4150,(R u84 Z1219 84)⟩,⟨Z1730,(R Z2908 u116 116),Z1730,Z1730⟩⟩,⟨⟨(R u12 Z473 12),(R u57 Z2070 57),(R u126 Z3294 126),(R u12 Z473 12)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2377 u78 78),Z3824,(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1335 u92 92),(R Z2645 u116 116),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u100 Z1796 100),(R u121 Z2936 121),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3026 121),(R u1 Z36 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2170,Z3325,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),Z2420,(R (R Z4054 u27 27) u91 91),(R u85 Z1111 85)⟩,⟨(R u126 Z1544 126),Z2814,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1969 37),(R u126 (R u121 Z3132 121) 126),(R u65 Z118 65)⟩,⟨(R u14 Z791 14),(R u100 Z2257 100),Z3506,(R u14 Z791 14)⟩,⟨Z1182,Z2484,Z4123,Z1182⟩,⟨Z1609,(R Z2858 u117 117),Z1609,Z1609⟩⟩,⟨⟨(R u1 Z417 1),(R u100 Z2042 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z417 1)⟩,⟨(R u84 Z924 84),Z2340,Z3663,(R u84 Z924 84)⟩,⟨(R u84 Z1226 84),(R Z2591 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u100 Z1749 100),(R u57 Z2923 57),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u14 Z478 14),(R u121 Z2093 121),(R u126 Z3301 126),(R u14 Z478 14)⟩,⟨(R u21 Z1044 21),Z2387,Z3868,(R u21 Z1044 21)⟩,⟨(R u21 Z1449 21),Z2652,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u100 Z1801 100),(R u121 Z2940 121),(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1910 37),(R u121 Z3037 121),(R u1 Z45 1)⟩,⟨(R u79 Z660 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352,(R u79 Z660 79)⟩,⟨(R u21 Z1133 21),(R u79 Z2426 79),(R (R Z4058 u27 27) u91 91),(R u21 Z1133 21)⟩,⟨Z1562,(R Z2829 u53 53),Z1562,Z1562⟩⟩,⟨⟨Z141,(R u101 Z1987 101),(R u121 Z3144 121),Z141⟩,⟨(R u12 Z796 12),(R u100 Z2266 100),Z3547,(R u12 Z796 12)⟩,⟨Z1196,Z2488,Z4129,Z1196⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z459,(R u100 Z2048 100),Z3259,Z459⟩,⟨Z936,(R Z2350 u62 62),Z3670,Z936⟩,⟨(R u121 Z1268 121),(R (R Z2615 u59 59) u179 179),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1754 100),(R u57 Z2927 57),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u121 Z2106 121),(R u126 Z3305 126),(R (R Z506 u76 76) u78 78)⟩,⟨(R u21 Z1077 21),Z2399,Z3908,(R u21 Z1077 21)⟩,⟨Z1500,Z2766,Z1500,Z1500⟩,⟨(R Z1817 u97 97),(R u121 Z2944 121),(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1934 101),(R (R Z3100 u92 92) u116 116),(R u65 Z69 65)⟩,⟨(R (R u14 Z695 14) u142 142),Z2219,Z3427,(R (R u14 Z695 14) u142 142)⟩,⟨(R u85 Z1156 85),Z2437,Z4068,(R u85 Z1156 85)⟩,⟨Z1583,Z2841,Z1583,Z1583⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u101 Z2000 101),(R u126 Z3205 126),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u79 Z813 79),(R u37 Z2284 37),Z3613,(R u79 Z813 79)⟩,⟨(R u84 Z1213 84),Z2560,Z4138,(R u84 Z1213 84)⟩,⟨(R Z1657 u92 92),Z2889,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z469,(R u100 Z2054 100),Z3263,Z469⟩,⟨(R u84 Z972 84),Z2366,Z3752,(R u84 Z972 84)⟩,⟨Z1293,(R Z2641 u116 116),Z1293,Z1293⟩,⟨Z1765,(R u121 Z2932 121),Z1765,Z1765⟩⟩,⟨⟨(R u12 Z521 12),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3309,(R u12 Z521 12)⟩,⟨(R u21 Z1082 21),Z2411,Z4039,(R u21 Z1082 21)⟩,⟨Z1511,(R u126 Z2794 126),Z1511,Z1511⟩,⟨(R (R u100 Z1865 100) u116 116),(R u121 Z2975 121),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2712893 ok2712893)
