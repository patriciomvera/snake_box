import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2513485 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17047683198) (lf 155655) (lf 155655)) (lf 106114751783057) (lf 14967087323) (lf 3326211)) (node (lf 86321394720901) (lf 106115557073053) (lf 1585320401457348640) (lf 3260747)) (node (lf 117657945956486) (lf 1646665) (lf 1007723) (lf 3473791)) (node (lf 55528894275589) (lf 16040714383) (lf 811091) (lf 16107503728))) (node (node (lf 4630585349) (lf 12148170899) (lf 139103322218715) (lf 3244315)) (node (lf 7674638256168252850312) (lf 12953575613) (lf 1603336999258325028) (lf 3211615)) (node (lf 102265051635858) (lf 8560226109437932765320) (lf 139104396091565) (lf 126454038577176)) (node (lf 97318121808009) (lf 132506252353743) (lf 16712130775) (lf 13423345736))) (node (node (lf 2617434119) (lf 170428463366166) (lf 53332690034775) (lf 3211569)) (node (lf 29138736029701) (lf 55530236715013) (lf 1612349146650951718) (lf 3408231)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 69826438291535) (lf 1376286)) (node (lf 4094009381) (lf 12470404365078690807826) (lf 2072701) (lf 123158724870216))) (node (node (lf 40133852274697) (lf 8254873627) (lf 123710025195735) (lf 3277119)) (node (lf 47830433718291) (lf 56630687948871) (lf 136904835915977) (lf 3424627)) (node (lf 53328528744465) (lf 7449747535) (lf 9372022478413690945710) (lf 1597603)) (node (lf 3154436111) (lf 1540282755446358038) (lf 1720444884832075838) (lf 131956428636256)))) (node (node (node (lf 1335429) (lf 132503030833321) (lf 9224371956933029675162) (lf 3514795)) (node (lf 1171471) (lf 139100905906333) (lf 123709958095056) (lf 3359055)) (node (lf 10330320810210796666888) (lf 12101424440460528091144) (lf 2056427) (lf 12886081552)) (node (lf 125906229436549) (lf 62127843434569) (lf 2056439) (lf 12886376500))) (node (node (lf 10000343173) (lf 1387141674136125476) (lf 15101305037) (lf 3522847)) (node (lf 10403094675) (lf 106115557105825) (lf 130307497435301) (lf 3408225)) (node (lf 15944730714125) (lf 745551) (lf 130307497500845) (lf 139648178307096)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 16712122600) (lf 15436611686))) (node (node (lf 10134560903) (lf 16711590057) (lf 69825498701911) (lf 3424565)) (node (lf 10537312403) (lf 125907840344261) (lf 9076870068535266394278) (lf 3539303)) (node (lf 86441664234464075638292494) (lf 100344827939109294114897932) (lf 140203907735783) (lf 14362001438)) (node (lf 15906250925) (lf 14698602707) (lf 1711436586065690716) (lf 131954818023496))) (node (node (lf 110510650499207) (lf 1548349) (lf 140202833862863) (lf 3293509)) (node (lf 1677910023) (lf 118211393167559) (lf 132506789388489) (lf 3219847)) (node (lf 106113677861009) (lf 7449862223) (lf 1657386792661942320) (lf 2031779)) (node (lf 11879702695) (lf 1108007568553951430) (lf 1148555360443678942) (lf 131956831289446)))) (node (node (node (lf 1597575) (lf 132504104607913) (lf 68725718605853) (lf 3457297)) (node (lf 113809185431687) (lf 8523341883) (lf 123709823778976) (lf 3424599)) (node (lf 1261025489527668744) (lf 114912455614661) (lf 62129722662957) (lf 10939990040)) (node (lf 6912532487) (lf 53331750395921) (lf 2056419) (lf 123157382692916))) (node (node (lf 11074183301) (lf 12148170901) (lf 123709890863261) (lf 3309863)) (node (lf 12013723795) (lf 680003) (lf 1062975421309026468) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 1794253) (lf 9298240007368015970476) (lf 12886179868)) (node (lf 1433773) (lf 123709085524113) (lf 8389615675) (lf 2031808))) (node (node (lf 13355835527) (lf 16711688345) (lf 69825498701855) (lf 3359031)) (node (lf 12147957909) (lf 15369609413) (lf 9076870067985174806694) (lf 3375473)) (node (lf 1318945) (lf 14027432077) (lf 140203907735727) (lf 16107044894)) (node (lf 15906349229) (lf 14832672917) (lf 1711436585126035516) (lf 123159664394326))) (node (node (lf 110510650499205) (lf 68723570810925) (lf 1144037465621479630) (lf 3375433)) (node (lf 5838659603) (lf 118210990497927) (lf 128108474212521) (lf 3441021)) (node (lf 303139) (lf 14966989007) (lf 1085498367919587504) (lf 1597608)) (node (lf 16040583343) (lf 1108007568553853078) (lf 1148553160883421374) (lf 16107044971)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 68725718491165) (lf 3424537)) (node (lf 82209907429036952849072136) (lf 11732696719070832476190) (lf 1876069) (lf 3391835)) (node (lf 50029859676187) (lf 128107132035269) (lf 68726792429613) (lf 13087473688)) (node (lf 127004935774343) (lf 62127843385361) (lf 1728691) (lf 16644472884))) (node (node (lf 1105927) (lf 4228177943) (lf 16980353181) (lf 3260715)) (node (lf 15944596496403) (lf 1728707) (lf 61029808136231) (lf 3424613)) (node (lf 121506572181645) (lf 1794243) (lf 62129856897103) (lf 126454307012636)) (node (lf 1053944579064430754) (lf 8855378520966094717072) (lf 16980599003) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 136352328220824) (lf 69825364418639) (lf 3506487)) (node (lf 6641530511650192507012) (lf 47834058006599) (lf 128108608659625) (lf 3482023)) (node (lf 18144022437905) (lf 14832738445) (lf 131407143362735) (lf 1376419)) (node (lf 3288719399) (lf 120960373522580) (lf 1139548160517701820) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 139101174472891) (lf 53332690051105) (lf 3490121)) (node (lf 118207768879251) (lf 127008023044231) (lf 136904835670185) (lf 3359103)) (node (lf 1466531) (lf 16040714439) (lf 1085497268139327664) (lf 15302197348)) (node (lf 1369155862660497452) (lf 8255152219) (lf 3227907) (lf 16644964464))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607919) (lf 16846135515) (lf 3350935)) (node (lf 95118293082253) (lf 139101174472877) (lf 12986944728738600452128) (lf 3293515)) (node (lf 1253401) (lf 40136939708425) (lf 1941739) (lf 3506559)) (node (lf 10773348923200854310916) (lf 8781650092566125265038) (lf 811059) (lf 2031784))) (node (node (lf 2483200005) (lf 837768498751226002) (lf 123709890977949) (lf 3277083)) (node (lf 7674638256168252833928) (lf 106115691421857) (lf 13134568224772871192612) (lf 3244383)) (node (lf 119859250954395) (lf 1044945627757707400) (lf 132507057627309) (lf 15771828248)) (node (lf 11342749833) (lf 123709085573265) (lf 17114783975) (lf 14362869846))) (node (node (lf 4764917767) (lf 12953493673) (lf 69825498701915) (lf 3309873)) (node (lf 29139004465157) (lf 11953832472922519257092) (lf 131407277777095) (lf 3424615)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 69826438291503) (lf 12080021534)) (node (lf 7315234853) (lf 1761491) (lf 68727732019293) (lf 125357748158536))) (node (node (lf 9740205138888510980100) (lf 12819341499) (lf 140202833862875) (lf 3547567)) (node (lf 17044108140551) (lf 56630687883271) (lf 136904835915945) (lf 3252619)) (node (lf 106113677893777) (lf 6375989319) (lf 1974385) (lf 15436374118)) (node (lf 7449468967) (lf 1540278906820018198) (lf 1720444884831944766) (lf 16644833376)))) (node (node (node (lf 1597573) (lf 106114751766673) (lf 1810525) (lf 3547567)) (node (lf 17043571204103) (lf 7084401006900703232156) (lf 123709958095008) (lf 3277139)) (node (lf 1261025489527685140) (lf 1477220814650114056) (lf 1941613) (lf 16644177936)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 2023651) (lf 12080144436))) (node (node (lf 11074084997) (lf 1387141674136125460) (lf 16980386013) (lf 3309861)) (node (lf 12013707411) (lf 869299194305052832) (lf 1062977070778040516) (lf 3440993)) (node (lf 51131384569883) (lf 12175328519692063703106) (lf 139104127393965) (lf 10469228572)) (node (lf 483373) (lf 123709085556881) (lf 2056315) (lf 1572971))) (node (node (lf 11208302727) (lf 16711590041) (lf 53332690001951) (lf 3473717)) (node (lf 12147925139) (lf 15369576645) (lf 8781695141208057757862) (lf 3244399)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 132507192058063) (lf 15033171998)) (node (lf 12684992677) (lf 14430134419) (lf 1711436586065690684) (lf 16644636744))) (node (node (lf 110511187370119) (lf 33539064504349) (lf 140202699612375) (lf 3342661)) (node (lf 47830433718279) (lf 127007486189767) (lf 132506789388457) (lf 3375485)) (node (lf 123708011454617) (lf 7449731087) (lf 1657386792527724592) (lf 12080971828)) (node (lf 16040468655) (lf 999917328870719638) (lf 1148555360443678910) (lf 16644882534)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 68725987057741) (lf 3277077)) (node (lf 113811198713999) (lf 4228243487) (lf 6913040483) (lf 3473751)) (node (lf 1269787) (lf 128106595147973) (lf 68727060930637) (lf 11275534360)) (node (lf 10847144907794593103878) (lf 62127843418129) (lf 2056403) (lf 125356405981236))) (node (node (lf 13221666949) (lf 12685058213) (lf 139103322218653) (lf 3162411)) (node (lf 12013756563) (lf 811075) (lf 1062977070777794724) (lf 3539297)) (node (lf 88521223397525) (lf 1925325) (lf 9298226494919463764140) (lf 109961632350236)) (node (lf 1532077) (lf 132505178546321) (lf 8523833435) (lf 16913006716))) (node (node (lf 11208417415) (lf 16711491737) (lf 69825364451415) (lf 3408183)) (node (lf 10537312389) (lf 15369543813) (lf 132506789404901) (lf 3408241)) (node (lf 18144022470681) (lf 14832738501) (lf 132507191861423) (lf 2031646)) (node (lf 15906218125) (lf 14765670596) (lf 139105000063196) (lf 125358687682646))) (node (node (lf 110511187370117) (lf 68723570810909) (lf 1144036915530088654) (lf 3408201)) (node (lf 47830836371463) (lf 127007083520135) (lf 136905372803273) (lf 3473789)) (node (lf 319523) (lf 16040730831) (lf 8892402629997261095088) (lf 13423149128)) (node (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3162371) (lf 2031723)))) (node (node (node (lf 872488965) (lf 483379) (lf 12839366271999406604316) (lf 3473689)) (node (lf 6493974569610265067656) (lf 140200686117051) (lf 59930162274341) (lf 3178845)) (node (lf 10404369013426366930962) (lf 128106595131529) (lf 139104396091621) (lf 109961363914776)) (node (lf 783718705347707014) (lf 62128917192721) (lf 1126035161941164210) (lf 139650057355316))) (node (node (lf 1006706695) (lf 170428463464486) (lf 139103053652125) (lf 3309867)) (node (lf 29138736029715) (lf 1859779) (lf 1612349146651181126) (lf 3457381)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 62129856897071) (lf 131951865233436)) (node (lf 1417261) (lf 1728595) (lf 16980598971) (lf 2031683))) (node (node (lf 1122313) (lf 1531963) (lf 52232641437727) (lf 3522871)) (node (lf 1237015) (lf 56630151028807) (lf 136905372803303) (lf 3539313)) (node (lf 53328528793625) (lf 15906480269) (lf 140203773255855) (lf 12080930868)) (node (lf 4228259887) (lf 14765555860) (lf 139104060407996) (lf 139652339056726))) (node (node (lf 6198790635083801870468) (lf 139100906021045) (lf 53332555735073) (lf 3162443)) (node (lf 118207768879239) (lf 7896134315035445444742) (lf 8855486620552901755048) (lf 3383707)) (node (lf 1859747) (lf 13893165199) (lf 1007715) (lf 15436415078)) (node (lf 106114751783081) (lf 6376087635) (lf 3252619) (lf 138554572243056))))) (node (node (node (node (lf 1106053) (lf 132503030849681) (lf 14832853147) (lf 3416479)) (node (lf 112710479126669) (lf 139101174472861) (lf 1585320401457250336) (lf 3342667)) (node (lf 13745439023113) (lf 44535120437257) (lf 1958123) (lf 3539327)) (node (lf 125905692598437) (lf 1712209) (lf 679987) (lf 16912810108))) (node (node (lf 4630683653) (lf 1482805) (lf 16980353243) (lf 3490077)) (node (lf 5570207763) (lf 12953575585) (lf 1603340847750348836) (lf 3318163)) (node (lf 119859250946194) (lf 1044949476249747592) (lf 139104127590605) (lf 131951596797976)) (node (lf 11879653513) (lf 123709085556937) (lf 17114783959) (lf 15033958496))) (node (node (lf 4765048839) (lf 12953493657) (lf 53332690034719) (lf 3375413)) (node (lf 10182836931262867980292) (lf 11953940561512599404548) (lf 128108608413863) (lf 3457383)) (node (lf 52231030431759) (lf 7315497029) (lf 110620845065368920025317422) (lf 1572894)) (node (lf 11879686309) (lf 1794259) (lf 68727731888189) (lf 126457259802696))) (node (node (lf 84122371432583) (lf 12685107355) (lf 123710025162959) (lf 3178821)) (node (lf 2080579607) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3449251)) (node (lf 123705863938193) (lf 7449731143) (lf 1657386792662171728) (lf 1925283)) (node (lf 7449600047) (lf 1540282755446259734) (lf 1720444884026638398) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 132504104607917) (lf 68725987057755) (lf 3383707)) (node (lf 25840603766799) (lf 1564735) (lf 1013431976714698912) (lf 3359063)) (node (lf 1261021641035644936) (lf 1477224663142154248) (lf 68727060930661) (lf 85772107743256)) (node (lf 1368103) (lf 62127843418185) (lf 2023635) (lf 13087703092))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 15101304989) (lf 3211559)) (node (lf 14161191059) (lf 565315) (lf 1062977070778040484) (lf 3473761)) (node (lf 51129505521685) (lf 1695949) (lf 9298240007368016167116) (lf 11275567132)) (node (lf 483375) (lf 132505178579089) (lf 8523849851) (lf 1925312))) (node (node (lf 13355786375) (lf 12953395353) (lf 69825498701903) (lf 3506485)) (node (lf 10537345173) (lf 13490495621) (lf 9076843046387410583718) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 132507192058031) (lf 15301640222)) (node (lf 15906218149) (lf 14698569875) (lf 1711436586065559612) (lf 138551887888456))) (node (node (lf 110512261111943) (lf 68723570860085) (lf 140202699579599) (lf 3211591)) (node (lf 5838675991) (lf 113812943986823) (lf 136904835899593) (lf 3391869)) (node (lf 123708011454609) (lf 100949364644900102929432590) (lf 132507192107217) (lf 1573032)) (node (lf 16040452263) (lf 1108007568553951382) (lf 1148555360443547838) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 132504104607889) (lf 53332555702301) (lf 3375385)) (node (lf 113261375774854) (lf 8523341871) (lf 15504023779) (lf 3490135)) (node (lf 17044376608787) (lf 110514274869385) (lf 68727060930605) (lf 98966247473176)) (node (lf 96218610196615) (lf 62128917192777) (lf 2056371) (lf 12080472116))) (node (node (lf 13221798021) (lf 12148056213) (lf 16980353229) (lf 3195179)) (node (lf 7748434236364146507923) (lf 1614019) (lf 1892455) (lf 3375461)) (node (lf 103914654638229) (lf 1695939) (lf 1957999) (lf 117658213859356)) (node (lf 1532079) (lf 132506252353681) (lf 8523833403) (lf 17047224446))) (node (node (lf 13355901063) (lf 105565197238424) (lf 52232909938719) (lf 3424567)) (node (lf 12147990677) (lf 8412634141899923931268) (lf 136904835916005) (lf 3441009)) (node (lf 18144022470673) (lf 15906480325) (lf 140203773452495) (lf 17046683678)) (node (lf 8707709976289488437388) (lf 14765670548) (lf 139105000063164) (lf 131955757547606))) (node (node (lf 110512261111941) (lf 11658900734477227884572) (lf 1843297) (lf 3424585)) (node (lf 5838725143) (lf 127008023109831) (lf 136905372803241) (lf 3506557)) (node (lf 1351843) (lf 14027448463) (lf 1085498367919390896) (lf 14362673238)) (node (lf 1450033) (lf 6376104027) (lf 3187075) (lf 2031851)))) (node (node (node (lf 1409359877) (lf 417811) (lf 12839492372788972978204) (lf 3490073)) (node (lf 7674566190327676371080) (lf 140200686117039) (lf 1603340847750594628) (lf 3277149)) (node (lf 10404369013426501148690) (lf 1044949476249747652) (lf 132507057823949) (lf 117657945423896)) (node (lf 1035923583082487970) (lf 123709085573321) (lf 17114800375) (lf 1572931))) (node (node (lf 2617319431) (lf 170428463464470) (lf 9298167940976811278492) (lf 3326251)) (node (lf 15944596496389) (lf 1613893) (lf 1612349146651181094) (lf 3539301)) (node (lf 8117414157133615939732) (lf 1679437) (lf 69826572574799) (lf 16644276252)) (node (lf 3288703013) (lf 6107619411) (lf 17114816731) (lf 2031811))) (node (node (lf 40133852209159) (lf 4228358203) (lf 69825364418591) (lf 3277117)) (node (lf 17044108140563) (lf 56630687899719) (lf 132506789404873) (lf 3359091)) (node (lf 53328528777241) (lf 1695823) (lf 8855513644349823500462) (lf 1572899)) (node (lf 7449485359) (lf 1761367) (lf 2089087) (lf 125359358771296))) (node (node (lf 24740957921293) (lf 139100906021021) (lf 1585320401457348688) (lf 3195211)) (node (lf 83573018345606) (lf 8486430125394151096454) (lf 893035) (lf 3408255)) (node (lf 1351717) (lf 16040845519) (lf 1007699) (lf 1376363)) (node (lf 97318524493969) (lf 8255135771) (lf 3260675) (lf 139654083887216))))) (node (node (node (node (lf 1204357) (lf 106114751766697) (lf 14967070875) (lf 3449251)) (node (lf 918828892453707908) (lf 139100905971885) (lf 1585320401323032608) (lf 3391821)) (node (lf 18143619751945) (lf 1477224663142154308) (lf 1925347) (lf 11275468816)) (node (lf 125905424130181) (lf 53331750412361) (lf 1666398938913718322) (lf 17047027838))) (node (node (lf 4630814725) (lf 33538661720085) (lf 14832853149) (lf 3490079)) (node (lf 10134659219) (lf 12953559201) (lf 130307766132933) (lf 3375457)) (node (lf 1286173) (lf 1044949476249731208) (lf 139104127590573) (lf 16644243480)) (node (lf 15637749897) (lf 132505178579145) (lf 16577781975) (lf 15302393956))) (node (node (lf 9597689991) (lf 16711688373) (lf 53332690001999) (lf 3391797)) (node (lf 10268876947) (lf 13758963909) (lf 9076870068535266394310) (lf 3506535)) (node (lf 86440483642843358226989070) (lf 7315628109) (lf 110621361574202983892762670) (lf 13422362654)) (node (lf 11879686285) (lf 1728659) (lf 68726792364093) (lf 13422649416))) (node (node (lf 92918464454791) (lf 12550824091) (lf 140202833862871) (lf 3227973)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 136905372803301) (lf 3187075)) (node (lf 123708011454621) (lf 5302181903) (lf 1657386792662171696) (lf 2031651)) (node (lf 7449468943) (lf 135804653068439) (lf 14093884496544365527102) (lf 16644866148)))) (node (node (node (lf 1335431) (lf 106114751733905) (lf 53332555816989) (lf 3178761)) (node (lf 96216999387271) (lf 4228341791) (lf 123709957996704) (lf 3408215)) (node (lf 1261025489527685128) (lf 1477224663142137864) (lf 62129722662989) (lf 10200793112)) (node (lf 6912598055) (lf 62128917192781) (lf 2023603) (lf 109963242962996))) (node (node (lf 10000375941) (lf 1387141674136010772) (lf 139103322218701) (lf 3227943)) (node (lf 10403111059) (lf 581699) (lf 1044961022799544484) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 1679555) (lf 8855504637150434525356) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 132506252353737) (lf 8389615707) (lf 16107700336))) (node (node (lf 10134610055) (lf 16711688361) (lf 53332689936415) (lf 3522869)) (node (lf 10268876933) (lf 125907571875973) (lf 9076870068535266164902) (lf 3342703)) (node (lf 86441664369572064459407374) (lf 15906513101) (lf 140203907735759) (lf 15435874334)) (node (lf 12684992653) (lf 14832787653) (lf 14020088513050138345532) (lf 139651399532616))) (node (node (lf 92918464454789) (lf 33538661785629) (lf 1008928926708973774) (lf 3227975)) (node (lf 47830836371475) (lf 127008023060679) (lf 136904835899561) (lf 3416479)) (node (lf 864779649611399312) (lf 14027448519) (lf 1085498367919587536) (lf 1376323)) (node (lf 12819226767) (lf 1108003719927611542) (lf 1148555359906676926) (lf 139653412798566)))) (node (node (node (lf 873787397950718084) (lf 434227) (lf 68725987057693) (lf 3408153)) (node (lf 1187857) (lf 8523341855) (lf 8634112179769926238370) (lf 3539287)) (node (lf 32437673631771) (lf 114912455614601) (lf 68726792429645) (lf 12886147096)) (node (lf 127005338443943) (lf 53331750363153) (lf 1859795) (lf 131953475846196))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 14832738461) (lf 3244331)) (node (lf 1220629) (lf 1630403) (lf 61029808365607) (lf 3391845)) (node (lf 121506840682645) (lf 1794255) (lf 69826572574823) (lf 123155772080156)) (node (lf 1532067) (lf 8855446076609906966728) (lf 17114833147) (lf 13422362691))) (node (node (lf 13356032135) (lf 136352328220840) (lf 69825364451359) (lf 3473719)) (node (lf 12147925125) (lf 1630279) (lf 128108608659657) (lf 3457393)) (node (lf 53328528793629) (lf 15906611405) (lf 140203773452463) (lf 1376291)) (node (lf 1433647) (lf 14094467220) (lf 139104999932092) (lf 16644751446))) (node (node (lf 110512261177481) (lf 106115557187741) (lf 53332690051153) (lf 3457353)) (node (lf 5838659591) (lf 118211393151111) (lf 132506789159081) (lf 3539325)) (node (lf 1368227) (lf 14966972615) (lf 1085498367650955440) (lf 15033761888)) (node (lf 1369121227842879504) (lf 6241869907) (lf 3195139) (lf 17046683755)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 15101305051) (lf 3522841)) (node (lf 7674638256168252850316) (lf 105565935583406) (lf 1603340847750594596) (lf 3342685)) (node (lf 120407060603027) (lf 936859236700815496) (lf 139104396091597) (lf 123155503644696)) (node (lf 15637749927) (lf 132505178595529) (lf 16712130791) (lf 1597632))) (node (node (lf 4764803079) (lf 170427658059798) (lf 1826911) (lf 3178801)) (node (lf 29139004497941) (lf 55530505183301) (lf 1612345298024710182) (lf 3359079)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 69826572574767) (lf 139648446742556)) (node (lf 4094042157) (lf 5839151123) (lf 17114816699) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 4094124083) (lf 105785658228184424664121374) (lf 3211583)) (node (lf 1677910035) (lf 47833655336967) (lf 132506789404841) (lf 3391859)) (node (lf 53328528777233) (lf 5436465223) (lf 9372026984762365821102) (lf 1573027)) (node (lf 4228243495) (lf 1540282755446358086) (lf 1720444884832075870) (lf 126458870415456))) (node (node (lf 42333143965709) (lf 139101174472885) (lf 12986944728738600452128) (lf 3244363)) (node (lf 117657945956498) (lf 8486466157489704943750) (lf 909419) (lf 3441023)) (node (lf 55528894341157) (lf 14966972559) (lf 1007667) (lf 1925288)) (node (lf 132503030849705) (lf 104576584825608357357961242) (lf 3293443) (lf 16913465468))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aaa402c2dd07bd 0x178a30cc6190dca 0x202614b88078b5a 0x202e14d829d0371) (w 0x1ada406c57d0bc5 0x203e36986b78dde 0x1854306868d07c9 0x112c409c10f1023)) (q (w 0x205e22583e4902b 0x20662d2846d07d1 0x19c440dc6fb0d19 0x194240fc3e5103b) (w 0x208e30a88218df6 0x209610b810b047a 0x1bb2413c4511011 0x20ae35488298dde))) (q (q (w 0x20be240882d8b92 0x17a2418c5370bc1 0xb52419c58d0b26 0xf4c1ea851b0066) (w 0x20d61e285b90ba6 0x4ce09980a90241 0x20de1f0881b0c29 0x8f241cc061021e)) (q (w 0x196441dc5e30afe 0x1a5430386090dfe 0x16141f046078d22 0x174c2c983d4907b) (w 0x210610b823c907f 0x16dc2e9484381ea 0x211e2d283ec908b 0x8da424c6fb0df1)))) (q (q (q (w 0x16341f8484b8346 0x119417483eb87d6 0x213616683d687e3 0x20a436940d781ae) (w 0x8aa427c5650b92 0x39c40b4851817e 0x1ec4129876c902f 0x21562c485d290a7)) (q (w 0x214a42bc5b70bad 0x9343c1485984a2 0x214e429885b90b2 0x1a9a42ec27f10ad) (w 0x218637c885f8df6 0x1b7630686dd0b0d 0x1a4a324c6e50c91 0x1912431c6c50db2))) (q (q (w 0x13c425548659042 0x1a3642f868c90cf 0x1ac4357486987be 0x472435c4830d5f) (w 0x120a08ec3fd04c2 0x191c11642618d52 0xbbc1f743fd8c0a 0x1c5c127872690db)) (q (w 0x177a437c8530e26 0x21ce1ef88718afa 0x175243ac2c707a5 0x81c0dc48778b6e) (w 0x21ee16383da90f3 0x1b4243ec3af0921 0x220635f887f8df6 0x1892441c51b0bb5))))) (q (q (q (q (w 0x1a9c24246098c12 0x18ec35286828c4b 0x21ca442c1af0656 0x5a1b3c36706d6) (w 0x9fc2eb436b85e2 0x6bc301863c90e7 0x221e1e183d48c7b 0x6e2444c5830941)) (q (w 0x10e41ea488b8b76 0x223e3778646911b 0x1ef63b487bd002d 0x224621d851f0bb5) (w 0xf6a449c6b10c99 0xb1c21b88958192 0xdae15b836a912f 0x6ba35fc6fb0d7d))) (q (q (w 0x10ac42b463b8c76 0x21fe43f86f89133 0x102244dc3550add 0xf8208fc3cd023e) (w 0x105c09843cd901a 0x1834328823e901b 0x227611586450c1b 0x8ac324c6490de1)) (q (w 0x2fc20b82730b9a 0x228637286f0913f 0x1732451c6490b99 0x10dc43d48a5882e) (w 0x22a60af8482914f 0x12ba455c3c307d9 0x112c38748ad8596 0x1a463728690915f)))) (q (q (q (w 0x19d2458c3df0dfe 0x22d635588b38dca 0x17a245bc485061a 0x1b9432a48b98b6e) (w 0x1b8c2fc46558dfe 0x14c245dc0030c6e 0x22f625584af039a 0x9ee13d82870371)) (q (w 0x1732143c82d08f9 0x173245fc6050dda 0x230e24388c19056 0x8a2328c85f0ca1) (w 0x1b8c33f485f842e 0x231e2bd849e918b 0x8ea464c5250955 0xa240dc423b842e))) (q (q (w 0x180c300428984fa 0x180e11080b48c03 0x196434ac6b10d29 0x233641584869197) (w 0xaaa434c8690901 0xe5424348cf84d2 0x2306460848091a3 0x234e2bb81c90add)) (q (w 0xf9246ac68d0901 0x16f423748d79196 0x236e2cf85a891b3 0x234c29944c5898a) (w 0x16fc0dc48dd8ade 0x238607683e491bf 0xf94465c8cb047d 0x1d12471c0ed042e)))))) (q (q (q (q (q (w 0x39c40a48e582b6 0x19e63588678902b 0x187a0a0c0b70281 0x17e4001461f8c16) (w 0xd3c29945f98bf6 0x17222fdc5710aee 0x182c32d4345868a 0x65e0cb81b88cb7)) (q (w 0x6ba305c60b0c9d 0xe54183464f9176 0x18de31b81ae9177 0x1272473c57d0b91) (w 0x19fc19548e98af6 0x1b5e36c86d68cff 0x22d418348eb8d5a 0x191c3778616916b))) (q (q (w 0x19de36c867691db 0x2cc11148ef8c36 0x23c603087068167 0x1cc2479c0e50481) (w 0x17cc00148f582ba 0xa5c47945f38bea 0x23ce0ae84808beb 0x237a47bc8cb07c5)) (q (w 0x10fc24045098a12 0x20560ad881491bf 0x43a47cc5b70bd5 0xaf418448fb80b6) (w 0x205c3a0430987b2 0xe5445a848491fb 0x23fe16984ae916b 0x442480c58507c5)))) (q (q (q (w 0x93c3d949038182 0x241e041809e920b 0x2426115857f0b99 0x181630286470dda) (w 0x191e30e88930455 0x1bb61f2868d0909 0x1d1a449c8ef021d 0xb4c1ed474781ce)) (q (w 0x1dd4224878691df 0x24360ad87429217 0x242637a864d1211 0x28404d8351076d) (w 0x243e1e3888c876f 0x172a488c50d0b91 0x11f2489c51504e2 0x219411549158d1a))) (q (q (w 0x246615e83da922f 0x127a48dc6fb0d69 0xd3c2b8491d8b06 0x11741f2491f8aee) (w 0x160425d492185ba 0xe64186492387c6 0x249e29b85de924b 0x24a608b81191109)) (q (w 0x1bfa37cc91b0df1 0x1254266491b8dca 0x1ae2495c59f09aa 0x11941f448a19142) (w 0xf2423083e8925b 0x24c61e183ee925f 0x9de13b82810371 0x2212499c3790abd))))) (q (q (q (q (w 0x12fa49ac5410a86 0x1b9436a49378b02 0x12f436185670dab 0x24ee1d284909273) (w 0x1b9435c493d885e 0x246e48d86c28d73 0x123a362c6d90d89 0x122a49fc3a108ca)) (q (w 0x193a211c4610846 0x45c08a808b011a 0x22e0aa814b029a 0x1292046c50d0b95) (w 0x1b6435d4117860a 0x193e36a8674894b 0x176a33ac93707c5 0xb743e446bb8856))) (q (q (w 0x13426646d58faa 0x250606883d6926f 0xa4a1c34f0921 0x1f449446018c02) (w 0x1f60aa812f0262 0x12f24a2c46107d5 0x14242f549478926 0x40400680fe9293)) (q (w 0x40637286c281ff 0x6e2361c42b07a9 0xc324a5c28304f2 0x724256494d903a) (w 0x18a63318628929f 0x1782331c4a70ba5 0x154428449518b5a 0x17b24a9c5f10bda)))) (q (q (q (w 0x15fc2d5823d051a 0xcac462866692ab 0x17bc2c485f08ccf 0x6760bb819c8bdf) (w 0x1582111c1790445 0xadc17f45618a0a 0x1576282855c85ff 0x125a17ec2b705f9)) (q (w 0xadc17d44978576 0xb5615a82d485f7 0x157a0cdc1770335 0x140c296455f8a0a) (w 0x14be281852e8a5b 0x14ca298c5030a61 0x5d40c545038a06 0x14ce2d085a88317))) (q (q (w 0x24ca059c2670165 0x5cc0c942678a0a 0x64e15883c082e7 0xb92162c2ad0589) (w 0xabc17342e5855e 0xb0e15682c285cf 0x15121e0c4ff0a8d 0x5c40c1450589fe)) (q (w 0x60e073892082e3 0xd9a2a2c3391069 0x13fc49a436788b2 0x17c62ff80028a8f) (w 0xa2fbc5f70005 0x18cc0d740038bfa 0x17fe31a81ae8bfb 0xcaa0d7c639035d))))))) (q (q (q (q (q (q (w 0x19f419546338cf6 0x18e6340832a8c6b 0xcaa33dc6830655 0x1a1c1a4432b8d0a) (w 0xdb6344836c8693 0xffa0c9c68b0325 0x1b7c2c343ff8d32 0x161e37085868cfb)) (q (w 0xd221b6c6fb06d9 0x1bbc1ff43498dde 0x19f6377867c87ff 0x161a308c6d90c21) (w 0x1ac430e45878dca 0x189e35886268c3b 0x18ca2fec6e70bf9 0x1ba42fb46338dce))) (q (q (w 0x17fe37485fe8bef 0x18ba31ac6e90c69 0x1b8c337462f8dc6 0xe36680028cdf) (w 0x18e20d7c6cd035d 0x1a9433446398d9a 0x17c635285f08cd3 0x5a33dc6a50cf5)) (q (w 0xae400b4335866a 0xad615a80168573 0x5a15bc2b7002d 0xcbc00b42bb8576) (w 0xce619c8016865f 0x5a340c771002d 0x1ee400b46838f3e 0x1a1e38c80168d0b)))) (q (q (q (w 0xcea00bc78d002d 0x1d8419d4015802a 0x2e005833a8d13 0x1a22008c0110675) (w 0x5ec24b433b8eca 0x2ce0bc80b2892f 0x1a020bcc17b0575 0x1d7c341417b8eb2)) (q (w 0x1a063b186848577 0x5a341c7110d0d 0xcc42a240178eb6 0x13a416583268a8b) (w 0x543de4685875e 0x1a1e3fa800b0022 0x1a26382865b0479 0x14bc345c1d10bad))) (q (q (w 0xf6c1aa85930d33 0x1a96215883f07aa 0x1ac61d784f70649 0x22e42f681f1053d) (w 0xb7c2fc46cd8b6e 0x1b661f083e5077e 0x1b7e22d84550cf5 0x122234cc6990ba5)) (q (w 0x1b8e23486e18742 0x1b961e983550d31 0x175a373c0e50ea5 0xe5418746e98872) (w 0x175c0e4888a8ddf 0x16dc2f641c98bb6 0x82c10081b88df7 0x1c6606f85f88417))))) (q (q (q (q (w 0x1d861c5838f0655 0xfba3b2c50f0ac9 0x10fc2f447718b26 0x82c385478d8a6a) (w 0x8f23cfc7690fea 0x169437d47b9843a 0x222e2358686906b 0x169447c883506fa)) (q (w 0x184e0018612918b 0x1792490c0d507a9 0xc7a499c29708a2 0xba440c493585da) (w 0xd5c212868692af 0x25662db88770bae 0xaea4adc43510e9 0x25760058011002a))) (q (q (w 0x1c624afc0830135 0x39411e471981d2 0x258e228875292c3 0x1a9c32d88491075) (w 0x143424e483b8d66 0x259e0ad872a92cb 0x19824b4c5ad0119 0x198612e8299035e)) (q (w 0x1732490c3c31241 0x56c3a9496b8b62 0x169c17783e892db 0xb0c300866a92df) (w 0x9024b8c2ad004a 0x3124b9c1db03b2 0x10c25f40c58c26 0xd8c1b484ba8087)))) (q (q (q (w 0x106020804286d3 0x1272021c5490aed 0x13fc2ef46138926 0xf0c1ec45018a02) (w 0x14640df85ca92eb 0x25de47485ca837f 0x6fa4bcc3870619 0x21b20dfc519118e)) (q (w 0x1874085497b8786 0x25fe072874492fb 0x17824aec7ad12b9 0x39411f49818b6a) (w 0x261600a82b69307 0x43a4c3c66f0cfd 0xb1c18f49898c32 0x11ac0248687074e))) (q (q (w 0x16944ab83e907de 0xfca4c5c2f10786 0x202c4a9498d8786 0x186c33b830e92a7) (w 0x80c4058948931f 0x164c1e94949841a 0xc2e160830a9323 0x247a4c9c4350d0d)) (q (w 0x15244a484dd0a92 0x25be1e1896e89bb 0x26561cf83a70d0d 0xb52413c655104d) (w 0x265e1ea83d706a6 0x23024ccc5bb0ba9 0x2c16a499b8b5a 0xf541eb8353133b)))))) (q (q (q (q (q (w 0x268632d86c8933f 0x110e22684430cfd 0x19644d1c61d0211 0x269e286856a934b) (w 0x26a610682030371 0xa1a4d5c6190909 0xbc44c242878b5a 0xf0c06b498585d2)) (q (w 0x26be2d785c8935b 0x133426381ed0335 0x7b628384968337 0x157224bc0cb07ad) (w 0x20d445c850783e2 0x26c61e582b8906b 0x218624088610bbd 0x50a4d9c5ad0bbd))) (q (q (w 0x10d442249b5810a 0x16742d449b78a3e 0x26ee07287489373 0x12722afc3730abd) (w 0xb524dec2bf0a2e 0xda424249bf86aa 0xb9602282e486d3 0x1c644e0c191047d)) (q (w 0x270e31d86370be2 0xd861b0835f0975 0xc1c3db436986d2 0x1212156c2af055a) (w 0x11ac1f449c5889e 0x131c26284c8938f 0xbf24e4c59d098b 0xada261c4c306f2)))) (q (q (q (w 0x10a420f80a70016 0x272e02a83d307ae 0x123a4e6c3910905 0x16b442749cf873a) (w 0x4e404349d18a6e 0x2840e3802f06b2 0xddc17f402f813a 0x4e621583da813b)) (q (w 0x1a620e3c51b0ba5 0x15244a44359894e 0x12c49b49498b46 0x24de28e85788097) (w 0xf82241c82b0905 0x1a341f049d38afa 0x1ac15c468d8902 0xfb41bb82fc93ab))) (q (q (w 0xf2e2d083cb07de 0x275e29c82db0975 0x121a2f2c5370bc9 0x1a324ecc56911d6) (w 0x277646089db8afa 0xf92466c8cd0ba1 0x10e442b49df85ba 0x7d42b349e1850a)) (q (w 0x135424a84c483eb 0x3ac30049e38b3e 0x19fc19586d901c2 0xb641b3836c93cb) (w 0xd9e424881b0a7a 0xf941b6c8630975 0x259624989648a7b 0x1592431c863097d))))) (q (q (q (q (w 0x14dc493887f90fe 0x27a615e83d293cf 0x1bea4f5c3c307a5 0x11443a049ed8b3a) (w 0x27c616583d293df 0x248e40d86bf1245 0x17824f9c3af0af1 0x124c24f491b9236)) (q (w 0x27de1de868c93eb 0x17424fcc40d0882 0x104c28988d11056 0x27f61ce848893f7) (w 0xebc24749ff88ca 0x280e07683e29403 0xf52502c4950b35 0x42a503c3d30066))) (q (q (w 0x15442f74a09817e 0x28361d784889417 0x283e06982cd07b5 0x28462d185490bd1) (w 0xfba509c4690bdd 0x7340c54a158b4e 0x286614285da942f 0x175a436c5a710d9)) (q (w 0xb2c1eb4a1b850a 0x16dc14185d4943b 0xddc1f745d58a4e 0x16841f64a1f87da) (w 0x288e27989b89443 0x221a4b0c21712c1 0x138446d4a258872 0xf541a983d6944f)))) (q (q (q (w 0x192c25284a09453 0x1dbc127879c8943 0x167c26d85a89457 0x28be26a88da945b) (w 0x1232518c29712c1 0x10a41ed4a3382ce 0x28de1e183e8946b 0x1561f4805507d9)) (q (w 0xfaa51cc3550a5d 0xf0c02a42f785ee 0x189c32c4a3b8b42 0x12744078564947b) (w 0x14a6294818a901f 0x16a2119c2330959 0x20fc09c858d094e 0x146c28f82d4947f))) (q (q (w 0x290e030810e9483 0x141e2f485070bd9 0x85c1154a458b3a 0x29260ce8058948f) (w 0xc9a525c3c312b5 0x164c02a4a4d873e 0x28f411e4a4f8b12 0x250c2ed4a3d8296)) (q (w 0x2946216848c9287 0x1222529c2cb07b5 0xf1c1ea4a5588ce 0x266628d899894af) (w 0x14c217bc0fb05ed 0xf1c50e4a5983a6 0xdc41b985ee94b7 0x297e2c985d294bb)))))))) (q (q (q (q (q (q (q (w 0x29861a5834f07a6 0x1242515ca2b0f75 0xf2402a4a63885a 0x1b1c33c82ac94cb) (w 0xd3453042ad8976 0xabc29b82ac8cf3 0x13cc29942ad8566 0x1b1e04280a28567)) (q (w 0x2142530c39f0aed 0x10fc2424a67842e 0x29ae165831c94d3 0x29b6174839f09d2) (w 0x1ac537c371063d 0x1202538c0fb07d6 0xbf41f44a738896 0x29de16589ea94eb))) (q (q (w 0x12aa53cc3c907d9 0x285c2554a7b8b2e 0x29f62cb8a17895e 0x296a53fc3af064d) (w 0x16dc0e34a81818e 0x2a1621583d29507 0xc7a543c33108e1 0x3b44374a8980e2)) (q (w 0x2a3641e823e9517 0xfac1f682f91361 0x7ec43c49b18b4e 0xde402682fe90f3) (w 0x131a547c31d064e 0x169c4bd4a918b46 0xa4414a888492f7 0x72c01a818a9527)))) (q (q (q (w 0x174c2c884ad0956 0x218201ac51b1106 0x543414a958b5a 0x1a0e391800b0022) (w 0x180e1e380cb0c05 0x1c8e1ce83a50021 0x2084076883d0479 0x98c0dc4a979036)) (q (w 0x7462eb85d303a2 0x8c605582310445 0x271a54cc1531411 0x22924e3c5a50792) (w 0x21d2452c5ad04e6 0x70c2e848758852 0x20a444782710452 0x21c643883e09537))) (q (q (w 0x23e254ec3c31439 0x2a862a48a9f8b46 0x17ba0c9c6390325 0x1782551c535087e) (w 0x11242ef4aa58caa 0xe5c45b4aa78b5a 0x2aa62a485fa916f 0x1324555c37905f5)) (q (w 0x2abe16583d8955b 0x2982539c15b14e5 0xd3c2554a618a9e 0xd6c0e9852e9563) (w 0x246605b89189567 0x124255ac5511295 0xcfc20e4ab786e2 0x2aee27a85329573))))) (q (q (q (q (w 0x1d5e3ab824f0eb9 0x1d7628f83a90af1 0x123a4a1c42f1285 0xa144484abd876a) (w 0x1d5e3ab87669123 0x28821adc35b14b1 0x167c26247678786 0x28862ce85ec898b)) (q (w 0xf2a2a2c4250a89 0x168c26e43cb801a 0x20d62d2883489bb 0xd9a0dfc1bd037d) (w 0x162c267436788b2 0xccc26e44cb8996 0xd627380348667 0x1c2a1b3c38906cd))) (q (q (w 0x1ef2267c78300ee 0x50a26ec78300da 0x8b252cc5db1566 0xd542ed4ab38302) (w 0x208440d8a8c957f 0x2b06124876c951b 0xb741df80e107c5 0x1286250822c9587)) (q (w 0x2b161ca850d1199 0xf82563c2dd0975 0x59c2484ac981c2 0x117a565c3af085a) (w 0xf8a350c6350d42 0x143c24e4acd85ba 0xfca567c581057e 0x8fa568c5a50792)))) (q (q (q (w 0x1f6a10ec0f1043a 0x1d52569c4510896 0x1d2656987490892 0xf32569c4170e79) (w 0x2b5607a845d052e 0x122a463c8c70119 0x10c42464ab7956e 0x78c2b444318752)) (q (w 0x1341f541d983b2 0xbbc49741e38092 0xb34544492f8b4e 0x16cc22985de9513) (w 0x39c22a83e095af 0x114c22c888495b3 0xe8c0054adb8eae 0x165c1ec4add8756))) (q (q (w 0x121419f848095bf 0x22e3ab808a95c3 0x1f2494c7571251 0x1d5c2a3407d8eae) (w 0x17ce3ab85f28a8f 0x17da001c7570005 0x1d5c30045f78eae 0x17e63ab85f88c03)) (q (w 0x18ea2f8c7570be1 0x1d5c31e463b8eae 0x18de3ab86368c7b 0x17fa2fec7570bf9) (w 0x1d5c0d745ff8eae 0x1b663ab86d8835f 0x25c2442c7571109 0x1d5c06249718eae)))))) (q (q (q (q (q (w 0x19863ab8660818b 0x270a38cc7570e31 0x1d5c4f249c38eae 0x1d5e3ab8a9293cb) (w 0x1dd2549c3871109 0x18c40b94ae38a66 0x18e434e4ae58be2 0x11c234ecab90c73)) (q (w 0x7142b944718802 0x17cc30741c5839a 0x17c4315406380c6 0x167445c45f382e2) (w 0x2ae6300832a8c1f 0x12f2573c1630555 0x196c35f823f0b06 0xa34421870e95d3))) (q (q (w 0xa54552823a95d7 0x2afa2a1c18f0a86 0x2ad447c435386a6 0x2ad60b58490954b) (w 0x106a0cbc177032d 0xfaa55fc6330d36 0x17ca576c9b105fa 0x17ce114822b0046)) (q (w 0x6d60d881b50515 0x2bbe22384410cfd 0x2bc616680cf07b5 0xb341ed8029063d) (w 0x85c076823c95e7 0x2bde136888495eb 0xb9a57cc4d30991 0x20c2173c67f0cde)))) (q (q (q (w 0x115c2a348318b5a 0x43a2a3c5e1100e 0xf0c53a45e182b2 0x2212403c5a11476) (w 0x16742f54afb8a2a 0x2bfe30e8a9895fb 0x1dfe3bf824f0fe9 0x12423fac2dd060d)) (q (w 0x168c2f54b0182da 0x2c160768a8c9607 0xf82583c3bf0cf9 0x2a415b4b0981e2) (w 0xf0c54240338066 0x10ac1e18a068153 0x1dfe3bf87ac9617 0x19d617180f70ce9))) (q (q (w 0x2212367c63d0d9d 0x112423e47ad8a76 0x248c30a4b0d872a 0x1a2641e8688961f) (w 0x15aa41ec8b1124d 0x40456348b1871a 0x249c41e86ff0b02 0x20c241ec2dd0a6e)) (q (w 0x26842604ac78caa 0x2c4607682dd047e 0x1c62589c05105f9 0x2ec4e1471980be) (w 0x2c5e018818a962b 0x177a470c44911c1 0x1722226c44d0a82 0x1d822a0c5af07ea))))) (q (q (q (q (w 0x177e2408485081a 0x2c662d8826d0b95 0x16b44934b1b910a 0x23ce20b88f2963b) (w 0x2c7e0b985ff0c59 0x12f2590c0d311dd 0x7942b44b238af6 0x19d60c88674964b)) (q (w 0x7960ef81e50979 0x11f2593c385063d 0x197c14c4b29872a 0x197e2d885ca8533) (w 0x1972595c5650fe1 0x15920d7c275035e 0x2a4213ac35f06ca 0xd7e2698549092a))) (q (q (w 0x197628d84e90965 0x2be2581c5491605 0x2be62d184950a92 0x15ba596c1db0475) (w 0x134c2554b2f86f2 0x3c607887b89663 0x202a3dcc4951661 0x1dfc0dc480b8efe)) (q (w 0x17ee3bf85fa8373 0x22f2144c77f0511 0x1dfc13b48bd8efe 0x23763bf88dc84ef) (w 0x9ea4a5c77f1295 0x1dfc005427b8efe 0x7263bf81c88017 0x42105c77f0415)))) (q (q (q (w 0x1dfc00a40118efe 0x267e3bf899e802b 0x26724a9c77f12a5 0x1dfc4d4499d8efe) (w 0x272e3bf89ca9353 0x26124a4c77f1291 0x1dfc0e849858efe 0x21e63bf887883a3)) (q (w 0x2b72391c77f0e45 0x1dfc5544add8efe 0x65e3bf81969553 0x5a3bfc77f1549) (w 0xa3c35040178016 0x1a02350c757110a 0x1a0600580150022 0x5e00a8011002d))) (q (q (w 0x2a96005801502f5 0xf8a598c57f0451 0x14d42f74b3385be 0x2cce07b8b32966b) (w 0x2a6259bc4f713e5 0x59c3a24b3981ce 0xddc1bc85e89677 0xdf42374b3d85fe)) (q (w 0x1caa59fc6fb11f2 0xd3c1904b4181ce 0xffe2d783fe9687 0x2d161d784f70aed) (w 0x5ca552c0111549 0x874078817383be 0x13dc5478b4481e3 0x70c114421d8422))))))) (q (q (q (q (q (q (w 0x2a3e1d0848c8387 0x13325a3c33f060d 0x1322556c4e3155a 0xd6c01b4b4984ce) (w 0xd6e2258752806f 0x9600e80250ddd 0x2d2e1d183ab0d0d 0x280a5a6c9230da1)) (q (w 0x3b4085486390c6 0x2d4629381b8969f 0x14c2474c8e91221 0x1222256c4ad06aa) (w 0x161c3784b5388e6 0x2d5616e8a028b0f 0x1bb25abc1bd0acd 0x2d66223838b05c2))) (q (q (w 0x12f25adc15b0d19 0x2bea5aec53b031e 0x112c5ad4afb8a26 0x263e4c7810e96b7) (w 0x12ca4a6c05d1299 0x1a1a5afc51d0592 0x17ea5b0c46308d2 0x17ee13b82810aa2)) (q (w 0xc8c193836f05fd 0x2d9629a84ca96c7 0x13c40c382cf0965 0x6144a781a896cf) (w 0x2da616f8ab8929f 0x61c167803716cd 0x2d9e2c584ae806f 0x251a5b5c8ed0215)))) (q (q (q (w 0x77c330491b9236 0x2db657a823f128f 0x24561ca89151009 0xb74402857b06d9) (w 0xe6c243436d907a 0xea4248480582c2 0x2dc60ac870a96df 0x251a5b9c3a70af1)) (q (w 0x18bc577494784e2 0x2ab62cf8aac8c5f 0x2ae617182e11571 0x15925b2c2d716c9) (w 0x10bc3434b758c9e 0xa34467442f8842 0x6be0e081ae919f 0x11f20a7c11b029d))) (q (q (w 0x14dc1b641c18ca2 0x194630a810a86db 0x12125bbc2890bad 0xf82475c56511d6) (w 0x13842d448cb9196 0x17562ea880a96f3 0xdf437d4b7b8bda 0x66a5bec5b70bd6)) (q (w 0x13b42d4419b9556 0x2dfe290880a9557 0x21da5c0c8ed0219 0x2a86550887796fe) (w 0x6261678189095d 0x1f2167c557153d 0x133203ec13100fe 0x39c3a9407f9692))))) (q (q (q (q (w 0xa0c40582ce8263 0x26644d442cf9296 0x232616488c89333 0x15342a5833b0371) (w 0x16442dc85bb098a 0x6e22a5c51f0a42 0x8142bb454d8a42 0x2a7e0c68b64840b)) (q (w 0x23e25a4c5b91549 0x2d2434c455d8aba 0x2d262dd8b5091f3 0x10ee292843b0ba5) (w 0x14d429b89e30e41 0x14d44f1879296a3 0x2dfe1a7869896cb 0xa242eb8b490bb5))) (q (q (w 0x15765be855c9693 0x174a131c2630515 0x72c258428b96fe 0x2dfe2198b488397) (w 0x2b423d6c5390f59 0x13a45af4ad188d6 0x2e0e1a1897096bf 0xda56cc3bd15b1)) (q (w 0x136c2a5403780ea 0xb9e15782e68a97 0x2ae257dc4fd15f5 0x13fc3d64ab9855e) (w 0x3c600080f08f5b 0x17ea5adc0e716b5 0x16ec2a645fb850a 0xa242a6c5d70bb6)))) (q (q (q (w 0xe7c2a985768513 0x2e16128876c8aa7 0x185225fc9a1097d 0x1b3c1e04b878c1a) (w 0x1b3e23489ce8783 0x3b4431858311ed 0x13542aa89c88b07 0x2c0bc4863892a)) (q (w 0x42a4e4c011002a 0x20de1df80e1106e 0x1e0a408c8110215 0x16e434c4b898b52) (w 0x2e3651387729717 0x10d45524b8f8f06 0x3244874b91884a 0x2e4e20588d0921f))) (q (q (w 0x12145cac6190215 0x2e6622580e7172f 0x1d125cdc15b0e81 0x28625cec8e51732) (w 0xb3c42b4b9f8872 0x23fc01883da9743 0x8040e44ba385a6 0xec438541c98556)) (q (w 0x10ac3a9849102b2 0x2112100c1510fc6 0x1d82345c5b70d16 0x55c3874ba58c02) (w 0x109421a8682974f 0x20406981428d07 0x125426b88ac9753 0x264e21289929757)))))) (q (q (q (q (q (w 0x16a22a5c54b0bad 0x23fa5d6c59f09c6 0x18ea47fc495030e 0x22225d7c26b04de) (w 0xb060c08ab30582 0x1b641de8acf0cfd 0x11241b3888987c2 0xd2c16a4bb19036)) (q (w 0x2ed61df8ae49767 0x23845468a9f10e1 0x2ede06487bc953f 0x2ed25dccbad0f61) (w 0x2a5c54683e1052a 0x2ed60768a2b1036 0x3b440d8849153d 0x1c142f14a9f8892))) (q (q (w 0x2bd422e8bbb8cb6 0x175c14685ab0ea6 0x2ef621587690392 0xa1439e8b390ea5) (w 0x42c0a8870b177a 0x3b4086806101da 0x2b543a94b39849e 0x2ce430a881b1092)) (q (w 0xa5c54b4b39849e 0x42c3a9861508ba 0x93c59c87cb0402 0x42a100c0ed08ea) (w 0x8043f180ed12da 0x1f9c5598bb49673 0x2a3447084d9008a 0x1854447881b153e)))) (q (q (q (w 0x1f8c2248b390c2e 0x80410b80ed096a 0x42c4118af48403 0x1f8c5be815d051a) (w 0x2e8439e842b1326 0x80440085a313c2 0x3b45dc824f0ed2 0x1e6412787888403)) (q (w 0x2ce612a82018402 0x23e25dcc2010f05 0x136c2488ab70756 0x2e24383842b09aa) (w 0x434085806102a2 0x1d0247cc59f01da 0x1854424881b15aa 0x10ac5d04b898402))) (q (q (w 0x8045c487590f0e 0x23e45c74b899672 0x23e65dc82011712 0x16ac1468bbb15e9) (w 0xa1421c85d70392 0x5440ae87070e5a 0x3b4086810b00c2 0x2ed20e4c4490eb2)) (q (w 0x135402287790582 0x206c54f8a8d11c2 0x185c30a888f0d6e 0x3b425a84490392) (w 0x42c30c88d08393 0x102c550815d0f02 0x27845d082cf0e5a 0x1d643bb81c90f0e))))) (q (q (q (q (w 0x2ee459c820101da 0x2ee41008b8d11f2 0x1a0a0e4c2010ed6 0x8065758ba116fa) (w 0x1c5a160c1c90e4d 0x93c38942cf8392 0x7260e482c1059e 0x1cc2160c43916ed)) (q (w 0x5415a42cf9676 0xb4c168833b0022 0x5415c83d88c33 0xcec008800b133a) (w 0xc3415f8b688d07 0xac41ef430f861e 0xb7c40942af855e 0x164c44642b180ba))) (q (q (w 0x1cf414284390bae 0xac607582b087bf 0x2a345da804511c1 0x23e622480ed1036) (w 0x72405b80bf07bd 0x2a863cc83df8f62 0x1cc2575ca2f0d49 0xcec15b4b39911a)) (q (w 0xb3416383c7078a 0xc9c1ea82eb05e6 0xae259dc4e1064a 0xf1c266804b02ee) (w 0xf6c01683150b2e 0x167c2708b3b07aa 0x5de2a58a18805b 0x1ddc18ac24f0f49)))) (q (q (q (w 0x2a845758aa1099b 0x12122a5c1c9016e 0x1a9c127839511ca 0x1ebc22484b511f2) (w 0x157a50cc24f0182 0xb1c263895d0ab2 0xf6c1888597078a 0x1e8421c802d111a)) (q (w 0x93c50c859f0e62 0x2fc2ee80b709c6 0x23e22acc76d0623 0x41c377455f896a) (w 0x157c33886a7090a 0x175c2c983d9057a 0xe543968439050a 0x112406080bf016e))) (q (q (w 0xc443c085590622 0x2a842a58311171a 0xa140bb43118392 0x28b418841778872) (w 0x28b457543119542 0xefc01280c48a97 0x1e2c37683e105be 0x1aac45986a71036)) (q (w 0x962248395090a 0xb1c2628373002d 0x13840168597078a 0x10e43c7888d07b6) (w 0x2ec45b28870805b 0x206c224878b0f2a 0x243401240c59092 0x152c3c8872f005a))))))))) (q (q (q (q (q (q (q (q (w 0x312012c0ed016e 0x121435486a70d6e 0x1e3a016c449072a 0x2f40ae802d16f2) (w 0x1e442cf80ed004a 0x1e5a012c0b70a96 0x2a84012802d945a 0x1a92012c3110392)) (q (w 0x29ca062c42b14a6 0x93c3c343118816 0xf7c01284c58f6a 0x15664d5810e89c3) (w 0x157e396824f0e61 0x11be196833108dd 0xb040cb800f1559 0x12544f1855704aa))) (q (q (w 0x9f434589e1144e 0x65e2db84390bae 0x11bc0cb8a2d0d31 0x27842eb827d0d9a) (w 0x13842db855f0872 0x2fc05b83dd0a96 0x65e1ef859f0392 0xf7e3ad8ba10f11)) (q (w 0x19fc181850f0691 0x1e4c0948119061e 0xa3443185f90296 0x2cfc00b80b9017a) (w 0x10e421284350e5e 0x18a445983df0816 0xb6435986a90d56 0xe54376848505be)))) (q (q (q (w 0x168c3c5879507ba 0x39c3cd8a270f1e 0x943a1844b02b6 0x2dc550854b0f22) (w 0x2a8401681970392 0x67c2634017832e 0x962c4859109a2 0x1b62016c3bd07c1)) (q (w 0x2c2205cc5f901e6 0x5c39340bd877e 0x212456a870e81e7 0x2d442b241299036) (w 0xa145cf8a590a16 0x102c0a8812d0e1a 0x1a9c3688b0d090a 0x1ca422487170252))) (q (q (w 0x2dc2a5871f072a 0x3cc00b81c90e4a 0x4a4513871a8253 0x3cc516801701e6) (w 0x168c38882008253 0x4b420581c0825b 0x1c941ca87171742 0x1c7c45787110e2a)) (q (w 0x1c6c0e480b70a96 0x5c0798129144e 0x26a00bc0f3145a 0xdcc008408f811e) (w 0xad454240f38696 0x5419d82b90253 0xea4096c0110016 0x21f42488ab70a8a))))) (q (q (q (q (w 0xb54542419f8856 0x7261e283d48383 0xb2c2748a7b1439 0x30c55942018a36) (w 0xb561e283d28187 0x9bc3304303884a 0x1afc1158af516ba 0x185c30a888f1042)) (q (w 0x2fc07682170216 0x23b452343498926 0xaf4309434b8216 0x11be323810a87bf) (w 0x85c076815d017e 0x2bd457f8658898f 0x235c42144d181ea 0x1f2a270c29701ea))) (q (q (w 0x1dfa287c70b00c2 0x166a2a5c2831016 0x152c43b4647878a 0x1c4df46618b3a) (w 0x8c6118822307b2 0x1a2e39684c70e25 0x1b3607a80ed0e1d 0xa7e0d881b3053d)) (q (w 0x1bbe30a881b102d 0x4415c80d907b1 0x186419d80150016 0x2ac11147158a4a) (w 0xf4a397c59b07b2 0x1d0e2e98a07137e 0x1d043b982dd09c1 0x1d644d4475b8f0e)))) (q (q (q (w 0x9a4142868a8eff 0x134614b84d08d17 0x1e1c3a0872d0e26 0x1d6c27985528f17) (w 0x1d643bd8aa50512 0x175c2dd85b90efe 0x1e2c21c81771122 0x5de1ee87490d16)) (q (w 0x5da144c4f30b51 0x10e450d417784a2 0x194654686508d17 0x1d0e2c4858d0e85) (w 0x12fa3adc8930619 0x12fe47b823f0b02 0x57408586ef0691 0x12fa1a4c0ed017e))) (q (q (w 0x2b0225fc5830b0a 0x5406c4583848e 0x1dfe0b5819e8ddf 0xea4341800b0ddd) (w 0x21f42488ab70a8a 0x1dfc2158285054e 0x12c458b83d88d07 0x12c62318a1087b3)) (q (w 0xd2a2a6c94b0a99 0xa7450946ef81da 0x138622e84e0853b 0x7062158a070381) (w 0x23a25fc0ed097d 0x2ada032c33900ca 0x156c14e408f82d6 0x1dfe05380d8853b)))))) (q (q (q (q (q (w 0x2bd23c5c3a50911 0x1644119478f922e 0x146c0e38883006a 0x164c0e0403589ce) (w 0x1aec2eb851f0467 0x1242341c42b0d06 0x175c1458791854e 0x19e43c883528f27)) (q (w 0x1e4c2c981c107a6 0x2a12341c42b0d06 0x175c4df87938b26 0x19e411947958d76) (w 0x16a2145c42b0516 0x28fc36147978b12 0x198c181479b8856 0x129c3c946638b72))) (q (q (w 0x129e21586bb0bae 0x186438a8a5f1509 0xcec15c47158856 0x164c21d80110f27) (w 0x1c54542890f1642 0x1e5a38ac42b0c32 0x129e21585d7094e 0x8123cbc5851599)) (q (w 0xa3455142058aa2 0x1ce40ae872090c7 0x105620a848690ef 0xf32446c45d0e95) (w 0xa5c07a86070d12 0x181e0ae8b4e879b 0xdb641e857d06d9 0xf32344c9910bad)))) (q (q (q (w 0xe3c20a43cd88ba 0x1b6407780b8882b 0x3be31c841c8173 0x2e9a20ec5010fed) (w 0x103c3b0450182ba 0x2b5a31cc4850902 0xb6444446d98a6e 0x1e427883268fef)) (q (w 0x13fc595483d8596 0x8416244fd89fa 0x2822444c30d060e 0x2ec300489381da) (w 0xb2c19048af8182 0x13c4456432189e2 0x23de00b872091af 0xf6247cc00b0571))) (q (q (w 0x22341b641cb8396 0x22360678a7c87b3 0x2436193804d0639 0x2a48bc0bb106d) (w 0xc2a4c8c39f074e 0xb8c1f2430b80be 0xefc56449a981d6 0x246648c8612877f)) (q (w 0x1afc49182390981 0x27c42cb88d68473 0x26ae0d183268983 0x1e0a3fbc7f707c9) (w 0xdb43d74a09970a 0x286622487a90f42 0x242c3c0836d0f0d 0x242e1ee87770ef6))))) (q (q (q (q (w 0x288250dc2510f49 0x20443308a3f887e 0xd240ae80bf0f02 0x17742db89e10e5a) (w 0x1db43ac877d0f06 0x5dc485434981da 0x1c4c3b682dd0692 0x1e0c3bd87790ee6)) (q (w 0x5de3b58a090eee 0x1c941a4c44906d9 0x1d0e3a185a88cc3 0x5de0bb86830ed9) (w 0x5de0bb85830f05 0x1e0c00b82470ed9 0x5de3c18b8502ee 0x1d4c485c3cd1001))) (q (q (w 0x16d414885e29413 0x178e0ad886e8b6b 0x123252cc40b14ed 0x119c4554a5f82ca) (w 0x1fc41ca84fc94f7 0x1fc626d89b889fb 0x2302550c1670915 0x712460c41704e6)) (q (w 0x6c419683a70ac2 0xf6c44683d29547 0x2b0641485d0911b 0xa5614a818f1235) (w 0x48248dc6490b9d 0x99409941b7836e 0x16e41e286c30812 0x122c2dc85d70842)))) (q (q (q (w 0x56438441338842 0x4c0db44218e8a 0x148414185da836f 0x148623081328507) (w 0xfa22edc2a70bad 0x1adc3094ac985d2 0x2bae1bc857495ab 0x273a564c4651591)) (q (w 0x4417e49cf88ca 0xad40544aff86de 0x2b7400880150676 0x19e41dc4add8756) (w 0x2adc2308add033e 0x5ac2158ab50916 0x148449e812c956b 0x4b60b58ab5139e))) (q (q (w 0x4a4008842b13fd 0x3f41f841298a42 0x4a24e7c00f0676 0x148409689cf0786) (w 0x174c2c487708253 0x4a652581288ee3 0x12ca4e7c00501f9 0x131a55ac2cb09e2)) (q (w 0x131c4374add84e6 0x155417a8a909613 0x299e1398a669523 0x2c3628a850d0be5) (w 0x2c5e087801d0215 0x2cae0c882e3097d 0x15e1af805715f1 0x2be630c842907a5))))))) (q (q (q (q (q (q (w 0x163e2c7859907d1 0x12ba3b2c38f0ec9 0x16bc57d4b3b89aa 0x1eb42b24b3f8b62) (w 0x248c3c683e4969f 0x9c457b478d9036 0x1e3e10b878e95ef 0x18da50bc4e7142d)) (q (w 0x4c15d4b518cde 0x1bb25b2c00f0012 0x2d1a5b4c2dd072a 0x102c2e84b478686) (w 0x126e15e849b07b6 0xc1e1b082db060d 0x1c421b0c6491149 0x243de8b6504a2))) (q (q (w 0xbf2004c00f0026 0x10a449d400f86de 0x24ee14b88308e23 0x1d625b2c2d907c9) (w 0x1d7e3b4875f049e 0x12ea148c2911301 0x26ba172c4bd05ca 0x247455944bd881a)) (q (w 0x24760c0888f0d6e 0x24ac26489b904cd 0x28da133c59f09aa 0x4d43ca498188ca) (w 0x1a9414580d90922 0x107c24547958856 0x10b449049af88c2 0x2dde4eb88849243)))) (q (q (q (w 0xf4a5bcc4ed1179 0x5fc5984b89885a 0xaea598c91304e2 0x1ef40bdc17b049e) (w 0x2e3623280548577 0xf8a5c7c46100a9 0x16f432343e38afa 0x2ac655888bc8c8f)) (q (w 0xed45804ba7863a 0x2ec606783d69603 0x5ea2fbc0bb0bed 0xe9439180150016) (w 0x122c55b849108c6 0x3c431780bc82f7 0x18be3cd86a481e3 0x164c1aa83590b51))) (q (q (w 0xf541ed883f0b1a 0x1e6e209848686b3 0x26a41fc2cb14f9 0x28725dac0a306ea) (w 0xf8c2e4483f907e 0x111c1c386ec9773 0x2efe5c3810e977b 0x2320c8c05d0322)) (q (w 0x182c37982290afe 0x14344fa86bd094a 0x1af612787b48aff 0x20024fac29315c9) (w 0x29bc1f54bc1898a 0x10dc213800a94df 0x169c17a892c9787 0x2dbe2148b6e925b))))) (q (q (q (q (w 0x2be05380af0275 0x8be05f8273045d 0x4960a184050249 0x1a0a202c3c7092d) (w 0x4a42908ab70e2a 0x2c2c3bf842b02ce 0x125e1e186c3014e 0x13d427183cb0f29)) (q (w 0x2c2c12c82550a66 0x118453c42598d06 0x2cee24a8b3a8797 0xf525d8c2cd1761) (w 0x32c1ea4bc5884e 0x2ac15b4bc7878e 0x148c5b940ab8062 0xcb419b843c8a47))) (q (q (w 0x29ae2768a6a96e7 0x21824cdc4491335 0xba400549db93b6 0xb4451a4985930a) (w 0x1be637c8830946b 0x1daa5e4c5a1146d 0x249a3b5c789049e 0x19bc31a84430b66)) (q (w 0x1406c44438cda 0x18d63bf89968b67 0xf4c50389bf173d 0x1dfa336c3c30872) (w 0x96431787950192 0x125c12a42599616 0x14841e18715143e 0x19be2168aa0892f)))) (q (q (q (w 0x1e261cc8159131d 0x1baa3b5c76b0f31 0xb923cac6f715d2 0x1afc42484438886) (w 0x24de1d389368f33 0x2666101894b1331 0x121a3dcc51d0f71 0x299417e49bf972a)) (q (w 0x1742fc4a65938e 0x15c17d4ae980be 0x20cc40c405786be 0x2e561b9836f05f7) (w 0x2874165859716f1 0xcdc230880696f3 0x22a61cd88a8973f 0x2df2020c0411381))) (q (q (w 0x27062d285d58baa 0x12125bdc5a516f5 0x27525e5c45102b6 0xcb4543407380e6) (w 0x2a1e2d288b893ab 0x2a1a573c21515cd 0x21a543c54f08da 0x2940c94087839e)) (q (w 0x16944a940a587f6 0x73e17c8a148327 0xbe603682ed0641 0x22121fdc2cb1129) (w 0x22042b24895888a 0x1d9c05382b69103 0x44250acbc91476 0x342d94bcd8c3a)))))) (q (q (q (q (q (w 0xf4c01984088b67 0x290e0b08a428067 0x141a5e7c0610eb5 0xb4c4ba45078b7a) (w 0x7440f888b897a3 0x221a0e8c5b70bda 0x7c61e18a07142a 0x2525e9c3871389)) (q (w 0x16b4460409583de 0x1adc414897683df 0x17de06085f69183 0x17e2010c0210585) (w 0x4206ec0dd01c6 0x12aa071c5550c8e 0x109c2d942c38c32 0x191e1e283d707a6))) (q (q (w 0x186416185291675 0xcd2294c4d5092a 0x2a925eac0c7019e 0x297a5ebc41f0852) (w 0x169453d43b5876a 0x12142068a9294bf 0x8fa53dcae10902 0x1a1a0b9c23d02e6)) (q (w 0x23fa549c41f0852 0x118c09944d989b2 0x2ae0ba80aa91ff 0x2e3a0bac4290f15) (w 0x13a449b43c98792 0x24de2368b948f17 0xbea331c4250cc5 0x125413342fb88da)))) (q (q (q (w 0x2e3e16c8bbc84cf 0x2e25cac15b1731 0x3b432840b9855e 0x1a7619f869c8ca3) (w 0x6423c4c0610f11 0x55403e419181d2 0x55615787f680fb 0x12c2157c2c90f71)) (q (w 0x226c46e44b18b7a 0x14240f484c88f73 0xaea0f4c5a30b22 0x16b448845098016) (w 0x214613988508fef 0x97612f825d0479 0x15209fc083027d 0x295a12fc5a508ce))) (q (q (w 0x77c350489b8192 0x2bd411f83e106c6 0x85c410881b1406 0xe9417e46a181da) (w 0xcb42448a4f07d2 0x12ba17ec5930b12 0x61e0c382d315be 0xdf428181b10ac1)) (q (w 0x29ac0d288dd166e 0x21d41d78a2d0d62 0xb4e27a85a90b1a 0x123a257c9a30c99) (w 0x2cac30049a3926e 0x24143c24a038656 0x293e2168a0e920b 0x295e1e2841f13e1))))) (q (q (q (q (w 0x1f363f683490f99 0x2b7e1648b430955 0x110419587610f35 0x1d822efc5df088e) (w 0x25e23cdc50d097a 0x240411e497985b2 0x1242480c8211036 0x1c07e4b378756)) (q (w 0xf0c50a89969687 0x29f401588ac9733 0x15f445f4bbd8b2e 0xd5c45e48bf8d52) (w 0x2c5c55c4bd98956 0x11f41a085c897b7 0xefc5ed43418826 0x112c0ad881701ce))) (q (q (w 0x2f7607383e497b7 0x2c4a283c3370a0d 0xcec4c2437b86f6 0x2a3e2348a8e9627) (w 0x1daa10ec3af0439 0xd0c1a2427f84fe 0xf245c68010868b 0x168c2de85ec8793)) (q (w 0x222e236888a971b 0x1daa5efc4b911c1 0x93c3c04be1848e 0x2f96235850697c7) (w 0x2f9e06980c90575 0x1e1c5f4c3cd0e81 0x2f8c12784f31372 0x13cc299824f0eea)))) (q (q (q (w 0x2f8e127877317c6 0x28c25f5c9b90f0d 0x2dac4284827904e 0x1e3a5b5c217017e) (w 0xd841174bed852e 0x11ac08f836a845f 0x1954404411f8b7a 0x77c0d743619462)) (q (w 0x57411f823d04ba 0x2f8c3fc41af8216 0x2026214887a84bb 0x2c1a43dc2ed0639) (w 0xd5c28142198432 0x2c1e1e1887486af 0x148a4c0c2e91301 0x1184506420d841a))) (q (q (w 0xa04092813a8a47 0x4ee0148334824b 0x135424a84ad1675 0x2ec2f944ad8316) (w 0x118c5c645f38456 0x235646a83e49677 0x2e36507889b0575 0xbd62aa82f505f5)) (q (w 0x19fa17dc87f154d 0x2ec0828ae9171e 0x2fbe30085de90ff 0x231a0afc15f03dd) (w 0x231e28686b71052 0xb25f8cbc3140d 0x20a4474402d8882 0x1daa474c50d0d6e)))))))) (q (q (q (q (q (q (q (w 0x3c41874245848a 0xafc410881b0cee 0x43c4c786150c36 0x3b45158b8f13f2) (w 0xc3e5b289e481e3 0x18c4085882302e5 0x85c515867b10fe 0x18c602e80ed171e)) (q (w 0x208e26284e31371 0x2bd411f89470455 0x85c07686590c9a 0x279616f875a928f) (w 0xf925b2c2490ed5 0xc9207bc0f705be 0x3ce19184cb01e6 0x1fda58dc9131635))) (q (q (w 0x155450948a19142 0x10ac14584908aab 0x2fce1e687449427 0x14a2143c449050d) (w 0x952071c0e30662 0xf145e24529844a 0x230424d88c6978b 0x1daa24dc8290a1a)) (q (w 0x3443b546038c06 0x231e07e8a1e81a3 0x2fd61d2839d12b9 0x23e24ddc0ed1375) (w 0x23e61d2839d0e46 0x3ca3c9c00b0f25 0x1dd2079c04900a6 0x160c3b54bf782ee)))) (q (q (q (w 0x2fe62338b988b07 0x123c1c1809102dd 0x5400885088707 0x2cde0b28b368a13) (w 0x111c16c881f12f1 0x25e606a876a903f 0x27da3c9c0110f25 0x1312207c441081e)) (q (w 0x96c14881b90aae 0x23b4559425b8a6a 0x23b6060805f1206 0x40c46d84e304a9) (w 0x9562c1822510de 0x240e21284350a11 0x27de3af82f51742 0x114414b883b1795))) (q (q (w 0x1dcc1ca874101ca 0x21bc3c089f7098a 0x1dd4513824f145a 0x160c1128197049e) (w 0x2ace12a886f0206 0x1dda5d0ca310e95 0x8941278a270d06 0x28c25e5c4990b06)) (q (w 0x9525fdc7050cb6 0x1de2559cab31796 0x9541278bcb945e 0xe9428442559566) (w 0x188c08e889e9567 0x37c074801b0006 0x42c406812f01ca 0x193430e86090222))))) (q (q (q (q (w 0x28ac4288273082e 0x5742c180bf042e 0x18644ce411d90de 0x7c44e5841f0852) (w 0x289c2cf8a371156 0x4be1e1892d0ebe 0x1d4416889690e99 0x13142148a3107a6)) (q (w 0x4bc23084670a12 0x160c43783c3125a 0x138c3ba474d945a 0x28bc3e9499d9372) (w 0x1bdc3a687d512d2 0x214432288210c16 0x160c139886f042e 0x267426247d3945a))) (q (q (w 0x2084139874d0fa6 0x214430586f70c8a 0x1d364378583042e 0x25dc15e840b13d5) (w 0x1294139850d0ba2 0x214430586f70c96 0x160c10b8255120a 0x28bc3ee47d390de)) (q (w 0x1f4e3f887e10fa6 0x20843e98ba10989 0x95448288510c8a 0x1f444378583042e) (w 0x1d3612a89050e9a 0x1d3412a811d1209 0x144638bf0823b 0x21bc081859f000e)))) (q (q (q (w 0x2eb43c2474d8786 0x1db427185328fa7 0x93c51687808fbb 0x1d040ad8b968fe3) (w 0x73c06d8773072a 0xaec064872c839f 0x265c21f80b7039e 0xf0c513886f1732)) (q (w 0x1d3439641cf8ebe 0x28bc12787f1039e 0x1dda0e7c11d0fba 0x2ecc24847dd849e) (w 0xf0c2168b890e9a 0x13123a6c167144e 0x10fc233872b06c2 0x28bc3ee874d025e))) (q (q (w 0x954482858310de 0x13141b087448e57 0x160c097843f08ce 0x1cac12a890510de) (w 0x4740e7872b0f4a 0x4be1278774823b 0x47608e87a3023a 0x291a0e7c12f0f45)) (q (w 0x1832324c5cb0c92 0x43c3ad8615008a 0x18ea074c0e900ba 0x2c642b2856b03ba) (w 0x223c41486d71662 0x183628686530cae 0x3c2395cae9021d 0x27e410b88ed0c62)))))) (q (q (q (q (q (w 0xbec41140f181da 0xbee08e84ff0efa 0xafc46888e90d51 0xbec07846318826) (w 0x143408e8583096a 0x3c64378631072a 0xbee3be824f0f55 0x194c30683051181)) (q (w 0x17dc2f8862d02e6 0x28ac087810b00ba 0xc1610b88ed0a1a 0xafc2be85af0d41) (w 0x20a44608b31011a 0x28ac30b8615111e 0x2ec18242bf8a1a 0xafe07682bf0216))) (q (q (w 0x208411f81df163d 0x2ec412810b0c2a 0x2c6a000c2170002 0x3a41f18acf0712) (w 0x150457282df1666 0x2bd411f815503be 0x1adc41488211036 0x3b451586170c2a)) (q (w 0x3a610b88ed0a1a 0x194c30686b7022d 0x17dc2f8862d02e6 0x43c085805d044e) (w 0x9c4136800101d2 0x23b407882fb057e 0x3b410b8a2b096a 0x14342c1886f023a)))) (q (q (q (w 0x3c612787a081d3 0x3a43b980e9144e 0xde407140e9944e 0x88c0d8892b00fe) (w 0x95400284ad0366 0x66c0068583044a 0x4741ee8a2709aa 0x1f0a03fc59f092a)) (q (w 0x38e0748a27145e 0x208c54f84490c49 0x45e08e886f09c6 0x42c468841310fd) (w 0x196430e86af021e 0x278c03f818d047e 0x27e408b87790efa 0x160c10b8a2b072a))) (q (q (w 0x38c074856301da 0x17fa03fc86f023a 0x2124523825b04e2 0x42c30b8615111e) (w 0x5cc4a7862d0bee 0x2ab426480390096 0x2bd411f818d03be 0x85c515859f096a)) (q (w 0x3b41ee8a270b06 0x1254271886f023a 0x18dc0eb82668097 0xb5c12d83e31226) (w 0x125449584c9129e 0x194c414859f09c6 0x16c32d87050d2a 0x17408580bb0bf2))))) (q (q (q (q (w 0x187458b8a2b021e 0x3a45e5804b0cb2 0x3b42c185630ebe 0x38e437811d01c6) (w 0x93c1ea842d0e61 0x45c1e382ba822f 0x38c0cc831509b2 0x1874428810b016e)) (q (w 0x12c3298659111e 0x4743af80ed042e 0x3a403f8bcb10de 0x93c3d3404b8b06) (w 0x3a45e582fb0096 0x2fc5c088508097 0x38e139864880ff 0x2adc074c4630a11))) (q (q (w 0x10b408bcb370916 0x21bc3a081590e0e 0x12c0a888db09c6 0x1cb40a987408333) (w 0x138c025886f0332 0x2fc071419991b6 0x6645f484c481c7 0x47646d84e3023a)) (q (w 0x138c08e8b9b0eed 0x12e437804b11b6 0x1f4a08ec1530695 0x1e02025c2550096) (w 0x12e02584db09c6 0x66613881c30b95 0x12e2cf804b0b51 0x3c20cdc28d0f1d)))) (q (q (q (w 0x26aa0e1c9b909f2 0x295c16584c117ea 0x25a42e687a70816 0x2c7413986fd1052) (w 0x12c3b587a90e62 0x24142d6824f09f2 0x9565f187ae83af 0x196c4378a310e89)) (q (w 0x70c3da8b1d0e0a 0x2414127804b0f52 0x9565b28255087e 0x182c35c89190455) (w 0x1a6212dc6f70de2 0x10ac133c9f112b6 0x13e42d485890b1a 0x5ba12ac25501e2))) (q (q (w 0x16cc04e86b100ee 0xf542eb887d026a 0x16a42c4858d0856 0x13d4129804b0a66) (w 0x140c4f940778492 0x29fa0d8c1eb0362 0xebc2bb87b9034a 0x6940d88560834b)) (q (w 0xddc43a806d0d0a 0x14cc169858d013a 0x70c02580770b52 0x9542b18be309ea) (w 0x9542b18be30f42 0x93c129871680ef 0x6c620f82d4834b 0x1e9a0e1c1c30d79))))))) (q (q (q (q (q (q (w 0x2b1a0f5c0e30a1a 0x1d5a12aca31052e 0x114c3c785150a26 0x75c13980bf01c6) (w 0x1eac3d187af0e62 0x14cc51581a50ed6 0x70c2d685c109f2 0xd7421680f1049e)) (q (w 0x924214841f0a12 0x1ebc0f5873083af 0xf1c3b589f103d7 0x1d403682bb178e) (w 0xf1c47c42bf8b5a 0xb2c52b89f1064e 0xb4c0f58b6485a7 0x1d7c2d684f9057e))) (q (q (w 0xaf40d841eb849e 0x29441c28bf5101e 0x14342498255059e 0x1ea43d787a70a6e) (w 0x9243b581270096 0x226c15d806d05a6 0x1d7c0eb81eb149e 0x13e40e181a5049e)) (q (w 0x1ac20ebc07701e2 0x173c02d850b165e 0x182c30e86f70212 0x9cc05f88510c9a) (w 0x1cc4545895d042e 0x10b420f876b0f46 0x9240ba81510816 0x75c50083af141a)))) (q (q (q (w 0x70c0d2824f0b5a 0x1dc07884f90a66 0x5d44fe85088387 0x70c482842b0266) (w 0x2d7a03bc0f100ee 0x3c61d382c91356 0x213c375838f0f31 0x124c29b850d1222)) (q (w 0x220422141338b5a 0x1134099841308ee 0x14342d68493163a 0xf7c19341338a6e) (w 0x279c37e83850d6e 0x70e28685ad163a 0x5ee0bd86cf17ad 0x92c5b18005107d))) (q (q (w 0x13b402583d700e6 0x1daa0ebca810596 0x2f8c437877b04aa 0x2d0a0f5c04b048e) (w 0x1d643b38b991476 0x92627984e70206 0x187c13886b314f5 0x42c149828f0696)) (q (w 0x26dc05b88250f0a 0x2a944cf876b02b6 0x11b412387410eee 0x1dbc1e1846708d6) (w 0x2f8c27984e70efa 0xf4a125c43f0ac6 0xc1c55282bd086e 0xef4300832b06ba))))) (q (q (q (q (w 0x16ac2de867d0432 0xa343968afd0b26 0x1dac10b8af510a2 0x2cac3be876f048e) (w 0x26f4185804b0ef6 0x182c35b86770d8a 0x1a5c34786930cb6 0x1e1429e83e50a6a)) (q (w 0x92c3ba817705ba 0x124c2b18be309e6 0x12c3bd84e70ef2 0xf74571424b887e) (w 0xafc072824a857f 0xb3e3a082510e26 0x7cc57e809311b1 0xa0413b89530aa2))) (q (q (w 0x8fc146818d15ce 0x3b42ce821715ea 0x290c3838be1042a 0x23f434b865b0c3e) (w 0x12c3bd82dd0eb2 0x1dd4076856317c6 0x251c3c240938eee 0x10fc225828d13da)) (q (w 0x224c40888250c3a 0x574123876b017e 0x1df43bb80930e5a 0x12c3bd82dd0bba) (w 0x1dd4076856317c6 0x23c40a88abc8127 0x1e14139807f0696 0x16a4273824b0d06)))) (q (q (q (w 0xc041128217017e 0x3b42b18be30b3a 0xb565f080930eea 0x1cb42d4824b0cdd) (w 0x1674076809305aa 0x1c4a049c86f0eea 0x94416782bf0492 0x275440340938126)) (q (w 0x5dc3ba804b154a 0x1e00389ce8493 0x15141248a1f0c6a 0x94433683c3048e) (w 0xc040bb87750b42 0x2f8c24c87850126 0xdcc5c842498ac6 0x146c4cc85790ae2))) (q (q (w 0x9243bc84e7006a 0x1d02124c7590f0a 0x91c125c76b104e 0x1ddc049878710de) (w 0xd434142498492 0x158c5f183010856 0xafe1248035848e 0x108c49f8b6f1549)) (q (w 0x60c396877502ce 0x1964447869510a2 0x1e143a08a310ca6 0x91c3b58217057e) (w 0x2f8c025877b10de 0x92404987870ac6 0x2f5c30c83d28127 0x16cc59e8af28307)))))) (q (q (q (q (q (w 0x5ac0b3824701b2 0x164c1e180ad08e6 0x5d438888090b1a 0x2f5c55283a510ea) (w 0x2fec2f240ad8096 0x1e1c14b82470ed6 0x12c3bd843f08d2 0x1c4c3a080930f02)) (q (w 0x7ac3a0424982d6 0x246c42841eb8602 0x143410b82730b56 0xa943bc876b1442) (w 0x1e1c5f584ed048e 0x102c215878503d6 0x24c3c082490912 0x1cb40b58713073a))) (q (q (w 0x16844c0424982ce 0x10ac0f58784857f 0x9240bd84910f0e 0xcc45c5417b873a) (w 0x1674231850683d7 0x24ec3c342498096 0x184c35a88490492 0x1de40f587850a1a)) (q (w 0x2b40d88a57057a 0x12c3bd817b17ae 0x2b63a080930f02 0x21bc24b82550f09) (w 0x91c12884fb0ed6 0xf343ba8ae30b42 0x1e04025877b0f0e 0x5ee05687410126)))) (q (q (q (w 0x2daa0d8c5d50e29 0xb5607282cf82a6 0x1dd40ac83bb1071 0x10fc23387070306) (w 0x10b43378117156e 0x1e1416a872d02ce 0x13ec072876b0362 0x924128886f048e)) (q (w 0x1dcc0bd859d1372 0x24c0258759015a 0x144c44440ad8e82 0x26143b9417b8a1a) (w 0x2f24357843711a2 0x172421f86f503e2 0x27aa0c1c759105e 0x206430c8aa5086e))) (q (q (w 0x1aac459817b05ae 0x13b43b9839511a2 0x2f940c1850d0ef2 0x16a43c0804b0786) (w 0x2bec41641b18b3a 0x3b45ac89f90bbe 0x18f433581b10eea 0x1dec3c0877d0ede)) (q (w 0x2aac3bc41b18096 0x2c443ca87731222 0xb56025877b01da 0x1acc0ed865b0475) (w 0x1dcc1ca88d113b2 0x60c286877909da 0x63c16a877517ca 0x16a43c081b10a76))))) (q (q (q (q (w 0x85c025877b0b3a 0x9cc396826d04e2 0x2d744d089828307 0x2c5c58a41b1831e) (w 0x1acc32d861f0216 0x6c431e8761090e 0x1d040d8c21701ca 0x9b40c1857b0b5e)) (q (w 0x1ddc3be876f04e2 0x21bc0498781015a 0x12c3bd82470ed6 0x1aa446f8a208307) (w 0x6c40dd8a9b1016 0x15ec2d785b10e82 0x1d643be876f0b56 0x2b43bb804b0ef6))) (q (q (w 0x85c43780930f02 0x25c20d8c2470ed6 0x124c286849d0082 0x2aac11587790176) (w 0x196c30586bf0d72 0x1bdc37586f10ee6 0x230c2e68395071e 0x12c3bd81830362)) (q (w 0x24c3c080ad0eee 0x1dac10b859d10de 0x2d645014183848e 0x2ec443877501da) (w 0x8a41158023016e 0x12c3bd877d0ede 0x1c643b94023842e 0x2dc276834b0222)))) (q (q (q (w 0x2341ea867f0ef2 0x1abc37b83bb06d2 0x182c35f86dd0c3a 0x1dbc01186450c9a) (w 0x85c025877b0efa 0xda45ae8b1a8363 0x76e35986c90dee 0x8a60c78b2d1271)) (q (w 0x10fc22381f10ee9 0x8a4442838b11d6 0x9b43d681db0cb6 0x1dbc0d885c704e2) (w 0x12c3bd87590efa 0x6c6209840d0816 0x76e0f88b550ee9 0x23ac368843f1036))) (q (q (w 0x9c413687ad0aca 0x1dec3ac876f0b8e 0x104c206840b0096 0x10fc0ed4229872a) (w 0x193440d86af090a 0xe5411480230c8a 0x124c3bc84ed0ee6 0x12c3bd87590b02)) (q (w 0x76e209840d0816 0xb5c3b98a6b0ef1 0x12ec1c28395037e 0x10fc29a84850ace) (w 0x6ec4058a210bd6 0x1bdc5ae8369110a 0x1afc25286d70d5e 0x1914325864d0c16)))))))))) (q (q (q (q (q (q (w 0x16c42e185c50046 0x104c0ed81b10b56 0x1dbc0c1840b081a 0x2b43bb87590efa) (w 0x16a443780930f02 0x1dac025877b0b3a 0x1ddc4378b9b048e 0x178c3a04023815a)) (q (w 0x1de20c1c0ad0eee 0x229c5bc86b712ca 0xd2455387730dfa 0x221c1ed8775057a) (w 0x12c3bd85370b82 0x27bc43041b18f02 0x1ddc396841703b7 0x16b4025877b0a6e))) (q (q (w 0x102c0ed42298f0e 0x12c3bd85370eee 0x8c0c187870b5a 0x76e0498781015a) (w 0x33406a824b0e25 0x60c11481db0362 0x2b43bb80230f0e 0x7aa011c0930f02)) (q (w 0x2fec49940d5884a 0x6c629b87410307 0x35455289570f0e 0x1dec27d83c31496) (w 0x1ddc04987810096 0x16a4123876b015a 0x1e1412887130b42 0x18644f541db8046)))) (q (q (q (w 0x2f944e089030453 0x1e14049804b0eb2 0x76e0ed85a10046 0x1e1c02581b10ef5) (w 0x944389878103b6 0x2b43bb82470ed6 0xd243c341b18126 0xb2c33187731372)) (q (w 0x12c3bd830303d6 0x9a426341db8f02 0x215c437872d03d7 0x1dac056877713c2) (w 0x1e140d88775048e 0x2c24396423b8046 0xb1c3448269050a 0x8ec3c383490ee6))) (q (q (w 0x1dec48181db154a 0x1ddc04987810096 0x1dd4123876b015a 0x76e01187850362) (w 0x187c30581af0455 0xaf438284a10cb6 0x164c2d583d3124e 0x1de434c80ed0926)) (q (w 0x85c3be8aab10de 0x1dec1a487730892 0xd6405b87810096 0x27c434c41af8f0a) (w 0x1e140d785890b1a 0x12c3bd83490ee6 0x5744ed41af8f02 0x22a211dc44901da))))) (q (q (q (q (w 0x8ec437424b9076 0x6bc20584390e5a 0x1ddc04987810a6e 0x1dec123876b015a) (w 0x1e140d887750096 0x24e0ed832d0046 0x3b405f815d1049 0x2df4437872d051a)) (q (w 0x24c3c3859d13c2 0x1dac0d8877503b6 0x1ddc0118785048e 0xde445c4023815a) (w 0x24e2d2846d1032 0x1b1a056c0230f05 0x2c920d7c163042a 0x164c1eb41b192e6))) (q (q (w 0x17c060810c83b7 0x25844328a66842b 0x91e1748a708477 0xb562888b57093d) (w 0x241c04d804d001d 0x2232007c37b0106 0x24843b5404d8596 0xc16056876c8137)) (q (w 0x17e2183c4650dc1 0x3ac0708aef0036 0x42c08888f3101a 0x242430b86a90c12) (w 0x6e20b80bf0c0a 0x3861c785131199 0x3ae19b846b14c9 0x88a088c2210ed5)))) (q (q (q (w 0x8dc3b54221844a 0x36611280d88447 0x1daa065c0cb0ed5 0x90c3b54235846a) (w 0x90e425876a846f 0x95a10fc21f0ed5 0x8940c54257844a 0x2ce11280b28317)) (q (w 0x1daa185c9410ed5 0x35c3b5427b84f6 0xc5642e876a81af 0x29f219bc8730ed5) (w 0x26b43b54359844a 0x6d611281b486d3 0x65a0c4c1890ed5 0x8943974197844a))) (q (q (w 0x98e112826286f7 0x1a0a118c2250461 0x89447b43a5844a 0x72e11281ca879b) (w 0x285a1efc2250e29 0x89400b4423844a 0x110e112877e802f 0x1daa226cbc70ed5)) (q (w 0x89431a4405880a 0x966112825888ef 0x16ca243c2250c8d 0x8945de4497844a) (w 0x1286112883e893b 0xb92026c2250099 0x1422112c4930a6e 0x12b621382e5886e)))))) (q (q (q (w 0x1422260c5ad113d 0x1c4a264c943156e 0x1356393830100ee 0x1ffa26cc62f1209) (w 0x1ef2062c4d9018a 0x1e3a26cc0691512 0xa940b744db817e 0x17b41bc831f09b2)) (q (w 0x1634284848f0bd2 0x1d7c52d88f90b26 0x294c2168b6114ae 0x17045bc82cb143a) (w 0x1a1a271c809018a 0x7264048a930392 0xa4c326860900f9 0x9cc05f878f148e))) (w 0xfb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150187975286471219974401771618323),(1,1805979735667294212),(3,10201784453),(4,1335320),(5,119860593524869),(7,569512871704852527901645709457),(8,119860593524871),(10,119860593524883),(11,1139537709519003701),(13,170158797699022537960076779590949470969881),(16,1459208065542299657),(17,16711688360),(18,1130534363857469609),(22,1540284404982276118),(23,66800826099900788803485832),(25,5071152112789361013403091452731526),(26,9335174030110500593832),(27,76171182104311845520310405),(32,13209264929291949719559),(33,9408924972660920287408),(37,2040039),(38,70126147137336681323241525),(42,1108007568553951367),(43,77077913371533560258347208),(49,21763099804354644795244548),(50,36391186522030295863961056291794813060),(57,7785431311701242953865),(59,136904298537032),(62,170158797597610490546281305741235581034513),(63,37780887443024900887068680),(67,918838238302544004),(69,389300641935207681905832873525591345864708),(70,14020088513050473963580),(71,1013430876330533017),(73,1148557007630516431),(74,113262516625542),(77,123709487816756),(78,1035950524204638342),(82,262472003489930288054682533909),(84,139103322169540),(85,896314743211597958),(86,1581224),(87,6936696433976968110220),(89,12013756469),(92,119998505593084561550729220),(94,188022797295635),(97,11363649242107862032389),(98,1080987619117138044),(101,10000425012),(104,10268876852),(106,139104328909019),(107,115462210887732),(108,5756068780064155664437),(110,14647012049144898576388),(112,37783101264017566625923104),(113,4612235516959112011801),(116,1148541615004565708),(117,9408947489558740263112),(119,307041169708493860410606764060),(120,8892375604549394178217),(121,70126220915305778919956615),(123,1540282755446284295),(127,14362542231),(128,3449191),(136,12013690932),(139,9408852908465047445649),(142,18135842788718783878053908),(143,5172559208745083154613084496306308),(146,477901076598062978133166014604),(148,76472860093842898354847876),(150,1139534415212847257),(151,136903560536150),(152,136345280520215),(153,519972560685208064657190751012109138067522),(156,139103322013844),(157,7637681711578803675270),(159,66497856833787026402918545),(160,8117414155484147056661),(167,389329884951174371177438964367626783047694),(170,59157582676319694354885823030704128004),(175,38388006895683748143276049),(184,1315106069726666756),(185,11438305440068817567750),(186,123709957972169),(187,1139536063473451095),(188,124804368744580),(189,812186593374793230411010482246),(193,4685968444011107835929),(195,8560320695473521459333),(196,8560320698774203703348),(197,774711505958502453),(200,3800358069446904061959),(201,77077913330993465621053602),(203,9335092916379678318617),(204,114859316620756203868667949),(205,7047048082313535758356),(206,126455515512999),(207,139104395993248),(210,16711491608),(215,72845455400660107969831048),(216,111232612894822326581190678),(218,864795044049289269),(219,10940022939),(220,102266259734690),(223,14021128846212858257453),(224,9335079445721226248392),(225,4706016721051144164130468653736030),(226,8892402627796626940069),(227,1139548160853319900),(228,1117016416472080532),(229,4787215711312213245700122248282165),(231,16711860310),(232,9408979023552426246306),(235,616563358463404093862654976148),(236,1657386790648406055),(237,16845930644),(241,122060220211335),(242,1612345298024652847),(244,631425288912419899384035377314),(245,6973306156858378264601),(246,15436906723),(247,38388006895683748143300637),(248,1121518367771648162),(250,1657421977235603564),(256,1139543212245459092),(258,9408924972659376513169),(261,869296994543485073),(262,8892375591354986143917),(266,10330505473188882989061),(268,15385134050510213914643),(270,596756620472179847682552504489),(271,12550823988),(272,102266595065909),(273,846774597487591476),(274,7261909813400476280563777573339208),(276,1031445275578392782),(279,38388006895661207014055961),(280,586852495510501542482740142133),(281,9335183030162929844424),(282,11074183220),(283,12953395252),(284,15237506057473788264511),(285,4611965270743423623193),(289,6936777505367129137204),(290,12953264180),(291,7933032307332046069895),(292,1148554810285105371),(293,2576145823432560167689295522611217),(298,38388006967746289983545369),(299,136352328122421),(300,5132066196407398642239043458498613),(301,943376804840499220289987977266),(302,131954348261448),(303,1148541614467727495),(304,15348127970173423058976),(305,7084410015748688412725),(307,9335178533160036745417),(314,1657386792527716423),(315,869298643609600157),(317,1139514621251829812),(319,139101174472756),(321,1139543211641413805),(323,38388006945224995929514064),(324,136905708413129),(325,9335133490567028809928),(328,210015244632123),(330,4686022494356817879087),(332,14462814841979846115358),(334,1148541613930717359),(335,12886466733),(342,7379269648765816537155),(343,1085494519158907081),(344,3468379739159299039239),(345,136905372655817),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,9798992004),(351,1121520016703480009),(352,1139548156356477085),(353,8707908163813708087502),(354,1459221259950268420),(359,4611924726252015132694),(361,70126147159865127035224200),(362,111234309995293603084910637),(370,121510666289309),(371,262474119257666047147497807878),(378,140203236450511),(379,999917328669024391),(380,8449545648294411444359),(381,2039915),(382,75868581696523863821312205),(383,1035945575865442438),(385,16980336836),(386,168),(387,1085491220020125903),(388,812155164439587352626661474312),(389,115461875507252),(391,465523892125557326400481637227177852452868),(392,12987503176741325889561),(394,1148557007965921332),(400,8449545644995675234440),(405,15053020595190753755202),(407,923326993851793540),(409,77077913371520365246292130),(410,932334193106534532),(411,1139548159443738676),(412,986377388634980484),(413,119860593524899),(416,114860939934234693262360653),(418,1711436586065436741),(420,4685981958111478079561),(421,2213847997219260776468),(425,139101979844796),(427,1135037413527888044),(428,70126147096801535897665589),(429,136345952182359),(431,1148550411634647238),(432,4686035996356250951705),(435,15237582624165011775561),(436,118210989957172),(437,7933005284632488460420),(438,4685981958111276752969),(445,619044376919515665840421158965),(449,39549096966470318067906315752735703175),(466,9335079445720555069493),(474,8892344075504718160017),(475,4868332964281059952614886513688712),(479,1540282755445891091),(480,311994441502579288907440308268),(484,9076811512392852275335),(485,1108009218089869462),(486,9334737104521325355032),(492,67704531880377345194516553),(495,76473007712840831026266165),(497,1540298698364862486),(501,122060220711062),(504,1013428127551529110),(509,1031445274437066899),(510,1878030185027371028),(511,126035128804232467466305562),(514,13154541620),(519,3579078225696647258134),(522,12987016787980898795549),(526,210023767433310),(528,105562780213273),(529,616566985794377865345715175477),(535,1139547060267884750),(536,8892344075503711551645),(541,1139548160047816861),(545,5756068781163868618805),(550,14765154356),(567,18135842874288826065534996),(568,1144037465621504206),(571,564564133899063447984381394997),(577,14056855885013754445856),(579,986396080735313973),(587,702645114753835061),(589,15385251158945677746236),(590,574473397017020715467392753717),(592,70126147051750145118994485),(594,3481957),(595,1139547610292166844),(598,14832746653),(599,11400231966485950660616),(600,1148550411634614491),(606,1711436585126076507),(607,463918595072901145),(608,38388006895661207953580057),(609,1076488417469587590),(610,17047691390),(611,3579060196456140087321),(612,9335065932174101807264),(613,1071984270166769830),(614,16711942240),(615,136352931848208),(616,4685864837028946092057),(618,123708548251672),(620,74961075566974058556956809),(621,3210012724991264792601),(622,1117003218305491076),(624,572004986129915935),(625,77077876469036013688389780),(638,1657456611449118793),(640,83569393541149),(642,13503521126143398363182),(644,14631420108),(647,1117002668414541833),(656,139103322202327),(657,8892344074405139898569),(660,105564391800885),(662,1135039063399366860),(663,1080994217999302828),(664,1135039063399170220),(665,16712007895),(673,572024229797994543),(675,519972560685230346670207241320874834755615),(677,77078356160951919358484642),(678,9335137989766461898914),(681,8892375592454497632431),(682,1148544913673674942),(684,29319919473846178935914504),(686,77078356160951372085706926),(687,16711385116),(703,37783101291044111051563044),(705,2039860),(707,1715938534814793778),(711,122060220711091),(730,210015244501051),(749,1139548159443738785),(752,10330316306611169271816),(754,14093884491596093440062),(759,140203706269886),(761,6247229765882061438279230744109062),(762,1396185706023608345),(763,14499438108649850052614),(764,1787965337157812228),(765,5172611206156221633643797888123037),(766,1751958533056086060),(767,1769972931565568044),(769,84672462872628),(770,15385147558008749203476),(771,10330613578271906013204),(773,3547445),(774,1000349550337257283003001471029),(775,1148557009912447198),(776,3481873),(777,1603340847884836932),(780,125908712800453),(782,3514649),(783,3547417),(787,3514655),(788,3547423),(791,1139547611030364308),(793,14352044320389790793794),(795,1783483730447679532),(796,8276094662233603991441753449431069),(797,1819512527466643500),(798,1842030525603495980),(804,4612235516959581970452),(807,3023177),(808,3468379719917845553172),(810,3137847),(813,3547447),(814,9335137994714801275044),(815,1711436585125773371),(816,594257162724064806676216750104),(819,11990861078954968186946),(820,3318085),(823,123709957873821),(826,1612476689999912967),(827,3481929),(828,16980254925),(829,14942340130748496445506),(830,1878068121400131634),(831,14610298737421724516418),(832,1035947774888738918),(834,1085493419378811016),(835,136354073264332),(836,139102986469564),(837,139104999710877),(838,29319919527919614859411478),(840,3449175),(842,3514711),(844,9335178533160573698252),(846,307041169708493862060008423452),(850,1139542662422732948),(855,3514721),(856,8892344063958369771656),(859,3416421),(860,3449189),(861,139104060448956),(863,3383655),(865,139103322128532),(870,10201260055),(874,8855401035659521876039),(875,3481969),(876,14093884491596093415511),(879,122407650373614628820762655),(880,1085491220154384591),(881,1148550411231920335),(882,76473782543656368075407570),(883,16643203095),(884,139104999669917),(886,29319919505397767626555414),(887,3210003713942310035476),(892,13171547294508356788286),(893,1148557009710989502),(904,123708817088672),(913,1013429776953188487),(917,983009018693486852242999001106),(929,9335174025162899816648),(931,900767759061950487),(932,139652338819167),(939,314468809833471633322033012780),(941,24181209932196912868540424),(942,9335137996365679403184),(943,163),(946,13577312605488041173069),(952,9335115471769801638038),(964,34154847935009854549311505),(965,1085493418036633776),(966,1022615550695204518670360952854),(967,3210012724991264759828),(968,1013430876397641917),(969,981900731069595794),(971,12618036865012607639574),(973,8276163990502839726534314276036674),(975,1116998822943662096),(982,279808000370424893023302664236),(990,136349240836228),(998,623991300413729154540505931863),(1018,12101528030949210136644),(1019,14020097521898996146268),(1026,12987016787981905371153),(1028,123708817088660),(1029,1148524020670759074),(1031,34156213174253781957345348),(1032,28412966809682178847457300),(1033,28412966809682178847457288),(1034,3579060201952221798408),(1035,12618009843414641926169),(1037,3383639),(1038,2810185),(1039,3579060206902842671112),(1040,3383607),(1042,2287634973514098982932),(1043,4686035998005518393369),(1044,3416445),(1045,3121505),(1047,37783433354953239219109920),(1048,14093884498193834369086),(1049,140203706269907),(1050,77078356133924276226678990),(1051,3468379716618840866835),(1052,232759024547822918320613670929),(1054,1031438677367398553),(1056,170428463489046),(1057,1396163717401845791),(1058,140204713017564),(1059,1148539965200285846),(1060,3383679),(1062,115462211010693),(1064,11363757328498918924313),(1065,153),(1066,139104798736604),(1067,140204712886460),(1068,2039961),(1069,1581209),(1071,169328817643556),(1073,140195182403647),(1075,8707894651363880632489),(1076,29319919527919614859722784),(1077,15827743316089871400992),(1078,1040449725517078678),(1079,24),(1080,115465033918161135642271766),(1082,123709152665801),(1083,8486204919017993150497),(1084,869296994543542434),(1085,8560226112736668975239),(1086,1085491220020011168),(1089,1139543212245614780),(1090,262470492037476332793191841836),(1091,14765711508),(1093,1148554259388358860),(1095,3416373),(1096,1139543210634780829),(1097,10330568523584135995417),(1098,17614238573113873849913672600012554271),(1099,112713432014995),(1100,140204712927420),(1101,14765236371),(1102,2213848007115737841684),(1104,13171547294508356771932),(1105,1391681012522254396),(1106,14020097521897922011165),(1107,112713432014996),(1109,135254830145686),(1110,1044961022799585444),(1111,15089733919008555704326),(1112,13577312604386918735920),(1113,3449161),(1114,34155733495842075683880992),(1115,29319919442341872734969864),(1116,1148557009711120606),(1117,12101573072442572193860),(1118,76171182117838041390874820),(1119,1589839394113216572),(1121,37783433305410893599178784),(1122,9408979024651467980990),(1124,9335097462319832735945),(1125,3468379744108309430294),(1126,37782916796576829731733536),(1127,869291495843684413),(1128,12987016787981905764384),(1129,1085498367650955437),(1130,29319919527919614054105110),(1131,1031448572972048548),(1134,76171219038349435975893196),(1136,12618144956902162350105),(1137,3468379737511440990233),(1138,105559626096665),(1139,1711436585126035539),(1141,34156213174251582665654304),(1142,30528070408622418444886021),(1143,125908846542981),(1146,864776896871931929),(1148,68010121084113462272213138),(1149,1261083214357930006),(1151,140204712927451),(1152,1860034479557951510),(1153,16980353230),(1154,16913473660),(1156,15790975927630359339028),(1157,139654620438559),(1158,1044949476249731207),(1159,16979828883),(1161,14020088513050473570349),(1162,279805582297442758076450619465),(1163,3468379728164182761491),(1166,15385071001762416197637),(1167,1085498367650930864),(1169,15237506057473788264470),(1170,12101573059248230899720),(1172,2150128559605231334346751075393563),(1174,1040455223410835663),(1175,1040455223679312073),(1176,135254360244374),(1178,7674777890300112208007),(1179,140202162659535),(1182,1139534414541824160),(1183,1085491219684516000),(1186,1013430327111630998),(1187,8681183309035657821821792917069844),(1188,9408924972108614082722),(1189,1139516821281816738),(1190,12654826762671814287367),(1192,1720444885033402430),(1194,11438129878859730870294),(1195,1148536116574019785),(1196,1148557009845076156),(1199,53199119357155448965939336),(1200,1396149972902338585),(1201,136347965464671),(1202,13134644792563942072388),(1203,702614870398566425),(1205,1711436584052031547),(1206,136345951674393),(1207,127008492937417),(1210,120960709066900),(1212,10537312308),(1213,127008023060630),(1214,1932061834005889044),(1215,12885106711),(1216,1108009217821368521),(1217,1396143374825938969),(1218,8043748802220925706402),(1219,12064648055249806393410),(1220,1589788262325731336),(1221,9408956502805040406663),(1222,1108007568553853078),(1223,24181209923189713613799432),(1224,1085487370991116421),(1225,139104865722574),(1226,1117025213370474697),(1229,38388006895682650913603616),(1233,9408852909568250470560),(1234,11474018942780788867080),(1235,13577366650332836921392),(1236,12618036868861837647879),(1239,123709756727456),(1240,8523395679379461947524),(1241,1720444885033402462),(1242,66498484090639526938181777),(1243,140204713058509),(1244,17114800360),(1245,14361501719),(1246,13134644785966536564809),(1247,29319845686869884097708052),(1248,77078356084376432981581986),(1249,421967749342159459622477478531062644752388),(1250,12986944721041146249247),(1251,140202431144134),(1252,124809201172684),(1254,106389051217826614702506001),(1256,38388006967749042118557776),(1257,1540298698834763798),(1258,139653010940109),(1259,13208377720165357969481),(1262,309514329740872988338164072470),(1263,12618036868861838041110),(1264,140204712665245),(1266,215425748045417224110983938055),(1267,38387896287284599861264464),(1268,14765670469),(1269,14765711556),(1272,125908847050953),(1274,252559717614706628177313185796),(1275,1148557008704299201),(1276,4612122917624860639254),(1277,37783101264009320020279328),(1278,1013431976714690761),(1279,1013430876867518665),(1282,9224480049372071608498),(1283,14765670533),(1284,17047683159),(1285,1148550411030347951),(1286,1085491220154384585),(1287,120959769223301),(1288,1148555360108077278),(1289,9335133490567028736160),(1290,9187478466033005797508),(1292,72544035579977143990100055),(1293,136904231297120),(1294,125908175888532),(1295,1108003719927685270),(1296,1148555360644874430),(1297,140204444623049),(1298,139102650605716),(1300,14094540948),(1301,67),(1304,1396185707030241305),(1305,8302034753246813757597),(1306,125909182554260),(1307,135254830145734),(1308,1080994217999245484),(1310,28412044382406501225152534),(1311,1148555360644612191),(1312,9335137999112780685444),(1313,10330613570575056158737),(1314,77078245493997728710770894),(1315,169328817643540),(1316,569512266319569475458969960583),(1317,139102650998985),(1318,8892375592454497796232),(1320,1013431975908999325),(1321,125908846977172),(1322,1148541614803312848),(1323,125909182669001),(1324,125908511432797),(1325,125907571474579),(1326,140201759989950),(1327,140202833797270),(1328,9408924972659309617328),(1329,123709018079389),(1332,1585389670891126816),(1334,1085493418707771593),(1335,64987400661665223802011784),(1337,12986944727638752878617),(1338,609136020754357694537387278470),(1339,125908847091913),(1340,1108007568822427798),(1341,479138343962291102634094280808997119688736),(1344,125907571515539),(1345,1148557009375502556),(1346,139103322128580),(1347,1148557009375387855),(1348,936859236700397701),(1349,712727),(1350,1860038328989302806),(1351,9408924968811891384480),(1352,9408884439714182652111),(1353,136354543149262),(1354,38388006954232195318513696),(1355,1860038328989499417),(1356,10330415389101976133654),(1357,15385147558008279416877),(1358,125908511432852),(1360,1013431976714576029),(1361,628946386297930151885490462885),(1363,14093884498193632993367),(1364,631425591254555267487008948396),(1367,1031445275041407124),(1368,76171182117838041390915780),(1369,1013429776953229513),(1370,1062975419631083684),(1371,123709823770784),(1372,262474421489161483201370275844),(1373,136905372655785),(1375,262472305979671133941301526556),(1376,1878069771338743868),(1377,12618036865012607426579),(1378,309519165702428384634585186336),(1380,9076811512392852299977),(1381,1085491218744877213),(1382,12618036865013211799574),(1384,1148538315932745878),(1385,1116978477884252253),(1386,1878060425154437188),(1387,1720444884026613847),(1388,1540281106178498585),(1389,2576128491667288936085707345477676),(1390,4612122915423555657753),(1391,70126147164360480325681288),(1392,1585320401457225760),(1394,30830043577577798159613956),(1395,8892199942722308776081),(1396,14647043593583743614985),(1397,8892393607403165769904),(1398,549710364806472495737670254724),(1399,119687567288493311217205314),(1400,120959769190533),(1402,1396163717401845785),(1403,2535563670948496279326199803977774),(1404,8449622215535994978509),(1405,309519165997544756919495245870),(1407,8486484173537817460935),(1408,1085491220019945617),(1409,1148555360108077246),(1410,1860038328989302809),(1411,123709488210121),(1413,139103322169477),(1414,51177813418727112107920468847133605894),(1415,10367565622014466637846),(1417,8043748803320638677191),(1419,1261025489527685125),(1420,1711436585125765173),(1422,14093884498193834369118),(1423,32040297616812779986280454),(1424,125908846616709),(1425,1612356293946564646),(1427,905332389907071057),(1428,12987016787982040137801),(1429,56630687506439),(1432,114859316620751259287593005),(1434,140202632265839),(1436,1139526167331766300),(1437,1148544913673773246),(1439,37783470270965980770877486),(1440,702609372504858647),(1442,8892402623947866505385),(1443,1477231810236194886),(1444,9335083946569658286237),(1445,1117016417277452433),(1446,13614192578987347722262),(1447,61146779985817524438604509915531132972),(1448,1472735356159115308),(1449,76775091571273901044007118),(1452,34155954870289456265691158),(1453,3579082729299630088217),(1454,1612350795918622767),(1455,1085493418036633764),(1456,1148554259522642124),(1457,70126184003803232857030790),(1459,1112516666678870180),(1460,279805582297442755326731616278),(1462,421971072473048145111569798481913846112278),(1463,132506252320928),(1464,1116971874639929369),(1465,1135030266232430748),(1466,1481746407194722384),(1467,3991987215781190081523141789265487285484634156),(1469,631425893818038048723517841570),(1471,9335083949318437355677),(1473,3431418694817707868166),(1474,16711483545),(1475,154484739457046),(1476,123709152592029),(1478,120959769223302),(1479,3579060206902842753046),(1481,12987503185538090344480),(1482,3579060207449779937300),(1483,29319919473846178935914516),(1486,7083986621302447480852),(1487,9187514500331408646344),(1489,1044961022799741061),(1490,2292174757820739162940198124306436),(1491,623994323909329235073845215428),(1492,8117414157133615865989),(1493,127008962584740),(1495,14905446626656480772125),(1496,115462211051653),(1498,7637744768020833730696),(1499,1116979029250982020),(1500,940937797626638517488289628182),(1501,1400689311288639550),(1503,1844845561750659186696),(1504,2080894),(1505,121509860581509),(1506,14698127508),(1510,1932061834005872648),(1511,24181209932196912868540433),(1512,1031445275376517253),(1513,12986944720490987782175),(1514,932334193576419462),(1516,76171182117838041391014084),(1517,56830176156968597781785874137180528665),(1518,12617996332615759814681),(1519,846789374361613980964590247961),(1521,136902150586440),(1523,10537312390),(1526,38386604776478418539847700),(1527,479138344104290253687573984152316280881156),(1529,12885942359),(1531,1139536064413237416),(1532,631424684080543676603315798148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513485,get4 s2513485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f603e82370f05 0x1c2c1ae87bb0fe6 0x27f4205873d02da 0x26043eb839d091e) (w 0x20245b0866f0392 0x1f43eb44e78ea6 0x5b438584e70b4a 0xe744fe848f0816)) (q (w 0x1cf43a981c906ba 0x1eec5b087b10cde 0x202406284d50fe6 0x2d402c82ba80fb) (w 0xe0409182cd0636 0x16542df81db06f2 0x67451085ef0b26 0x1dc025829d054a))) (q (q (w 0x123c2ce85a90602 0x11a44fe842d073a 0x16640482490a12 0x2d62df821f0b35) (w 0xe0c048855b1491 0x2d409186030576 0xb341e783130636 0x123c4fe842d02de)) (q (w 0xaea05ac469073a 0xde4544831f00d2 0x2d41eb84051066 0x3fc02c852902de) (w 0x16a418080770096 0xe7424782bf0b3a 0x142423489fd085a 0x12c0f688090492)))) (q (q (q (w 0x2aca02cc4e300fa 0x9a4111407d873a 0x263205ac5cf02fa 0x1bcc25e40c58b4a) (w 0x184c40784a50f5a 0x143431d86690042 0x5fc2bf40218926 0x201403140ff84e2)) (q (w 0x1abc02086131706 0x2ec32d86bf0d72 0x1bdc37586f10dea 0x15fc04686490302) (w 0x9b410b84930a1a 0x104c07040418b62 0x2cac5ac85f90cfe 0x41454e87d713f2))) (q (q (w 0x2dc06080bb020e 0x7da082c7bb0fe6 0x12e433d85690c86 0x11ec23c83e505c2) (w 0x3b41a5823f02c2 0x102c2068a770fae 0x206c36b86f70b9a 0x192c30585131042)) (q (w 0x41452386490c8a 0x1f9c10b87bb0fe6 0x6b413685b10082 0x1063e587bb0356) (w 0x18f41a1879b0041 0x143407f86130ba2 0x12ec1b1847c8043 0x15ec59f838b0a72))))) (q (q (q (q (w 0x1f9c52c85cd0ba2 0x1eec3f980410042 0x8fc0c7810d0f96 0x129430e86af0dee) (w 0x193430588210d7e 0x85c52386450c96 0x255c256825a8043 0x4cc4e188010cbe)) (q (w 0x194c36086fd16ba 0x124c28680ff0936 0x1cf41e18a9d0fce 0x2dc06080bb017e) (w 0x85c3dd87f30042 0x154a010c7cb0fae 0x444121827b03fe 0x1da427b832509ba))) (q (q (w 0x92c26740418f06 0x1d9408c8986820b 0x40436b814b044a 0x1c1437f87010c52) (w 0x13943f585e50a6e 0x1043fc8105064a 0x1f2c3dd87f30f06 0xa5c3f3815d0816)) (q (w 0x18a020c35d01ca 0x534137803b0116 0x189c061822b0212 0x196408a888f0c3a) (w 0x2fc5188a3d0ca6 0xf5c1668041042e 0x39421e898506e2 0x1d4c4ea8471052e)))) (q (q (q (w 0xf0c3b487bb0fe6 0x11d42ee8401087e 0x2a743f3873d02ba 0x130201dc7d70f96) (w 0x13dc3c14041842e 0xbbc3f580210ff2 0x42402d8327063e 0x193430e875301ca)) (q (w 0x1f2c10b827310a2 0xc7a010c15d0fae 0xda43de82f109ba 0xd343ff80210196) (w 0x2dc3eb87cb1496 0x2694518402187a2 0x16c01484dd0196 0x1d4c1b8831f01ca))) (q (q (w 0x222c34389851002 0x1da405b83d10042 0x57420087d70f96 0x2004514888a8043) (w 0x1f5c1e180210076 0xd34343403b8e7a 0x120c452408b8802 0x283c5db40c3882e)) (q (w 0xf0c04583d28197 0x255a045c32305d2 0x33c47741018786 0x41640b8752819f) (w 0xc7424b8029056d 0xb4c52983c711f2 0x42652b89f10596 0x44650780c9065d)))))) (q (q (q (q (q (w 0x11843b181f10fd5 0x24b43f54115925e 0x142208cc3c3057e 0xf0c43a8119022a) (w 0x4665188752822b 0x48e45580a701f9 0xfac00980330029 0x281c22180d907e2)) (q (w 0xce58383c30b12 0x2592099c43f1419 0x1ec409487ff0df2 0x1fe44008753052e) (w 0xaec0f8825f0fce 0x113415e81330ebe 0x29dc1e1836907a6 0x48a099c43f022a))) (q (q (w 0x10fc09984970066 0xf2c58983ee8267 0x52e56483c901fa 0x6dc19d84610811) (w 0x162407e82b507e2 0x251400841618296 0x5ba0c0c2f107e2 0x5be244848b0762)) (q (w 0x1f9c40081c30ffd 0x1224180825d0632 0x99451c85d902de 0x1422090c1210366) (w 0x2834090840913fe 0x5840c083e70092 0x16842d28a0707a6 0x29dc1e1814b0b12)))) (q (q (q (w 0x4860998b07022a 0x54230803314f1 0x3422680a707e2 0x602006c121160e) (w 0x241e982b501f6 0xf0c0818af1018e 0x4a43d84033960e 0x20043a982550ffe)) (q (w 0x1c9c0648a0f0ff2 0x3404d85a10b4a 0xf9c50681150066 0x16843de8b070302) (w 0xcc00680c9141e 0xcc00680c90296 0xf0c1ea8b070786 0x1ffc14b823a801b))) (q (q (w 0x1cf440080338ea6 0x25f432c409b8e4e 0x179c0f38928822b 0x145c0528a3d029a) (w 0x29614b85ad0a32 0x20a435b80b50945 0x16b4052867c816b 0x86c2d68546814b)) (q (w 0x189c3828115014a 0xd741ee86590cb6 0x124c3f983f101b6 0x145c28c829702a6) (w 0x221422b83fe814b 0x161410d818f1252 0x145c052823d0bea 0xd7451580b50a32))))) (q (q (q (q (w 0xf5c15e809b0b1e 0x261423283c301b6 0x3e439387f30816 0x1f9c249842d0e7a) (w 0x1ffc2d680a7153a 0xfc43a982970856 0x5415f81011002 0x4c0068429083e)) (q (w 0x1e0c47d86b08137 0x36c4c2809b0c2e 0x1c9c216873d02a6 0xafc1f8875301f2) (w 0x34214841f002a 0x24b415f87eb0026 0x34214841f002a 0x22844b240138786))) (q (q (w 0x1f9c3fc88010ffe 0xf5c15e80130fd6 0xfc449680a7153a 0xf0c00a82bf0202) (w 0x10a420f842b0816 0xb545a84013801a 0x1ae436b82250522 0x1bc437986bf1092)) (q (w 0x124c3fb82950dd6 0x1ea00ac5ad0a6e 0x78c01484d917aa 0x28745d3831f09e2) (w 0x1ffc00a87e70596 0xf743f987f91002 0xd743af83c30602 0x78c09d40158202)))) (q (q (q (w 0x1eba04dc3d1063e 0x543f540a584ba 0x11944968ac90b16 0x142403e8985057e) (w 0x10ac20583c30ebe 0x4c0068429083e 0x1243588782802b 0x54159801301fa)) (q (w 0xcd2024c2e907e2 0xba41e1809b109a 0x12408182f70012 0xebc009800d08ca) (w 0x541598a93002a 0x11ac2f44009801a 0x2a2006c5a50b7a 0x2435d8b0b1482))) (q (q (w 0x5602587b08027 0x257a024c4671345 0x26e0d9870b0f3e 0x12aa05ac1b30249) (w 0x3e6164851d09d2 0xf5c01881cd0315 0x162c2c68b670956 0x13a44c8832681fb)) (q (w 0x4860e787d6822b 0x2872092c12f0fad 0x9143d84129819a 0xb2c19384ed025f) (w 0x4ce540875f00e6 0xc9c27680ad04ad 0x4cc3af80730596 0x10f2099c83d1502))))))) (q (q (q (q (q (q (w 0x21ac484413b869a 0x9cc3a981570896 0x1f8c39e84170297 0xe1402684ed0ffe) (w 0x294c05b83c30242 0xf1409988f90276 0x14c2026c75f1502 0x219c0c28995069e)) (q (w 0x165c16588d704a6 0x1e0a0abc133078a 0x1d7c02680cd03ae 0x2a026c1570786) (w 0x105c302400b86de 0xdbc3c940cd84e6 0x13c44338323069e 0x1cc1e285970596))) (q (q (w 0x55e0998a810ebe 0xc8c1ac88c90015 0x13b43c1400b8b2e 0xb2c026800b02c3) (w 0xf143af813300e6 0x4ba005c1571502 0x55c00580d103ae 0x1422005c75f0786)) (q (w 0x295c2148723126a 0xaec03589f10596 0x1360058bb11502 0xbe18f8051005d) (w 0xc7c48184010275 0x3ec178824707d6 0x94c3d8405180d6 0x52c3ff4073849a)))) (q (q (q (w 0x2e14068c7e30e7a 0xdbc4818121016e 0x1442058a1d0616 0x2ec454082bb009a) (w 0xe1403982cb0252 0xc8a07dc00b13e2 0xaec03580fb02c2 0xb2c0058bb11502)) (q (w 0x5a4017407380e6 0x1ec4068839b0e16 0xbb43f187f91206 0x1cc193831f09da) (w 0x1ac02680510242 0xb2c1858a810576 0x287405b8bb10252 0xbe00589f10816))) (q (q (w 0xc9c18e806b056d 0xc8c03c8422809b 0x1d7c15b87bd02f2 0x2ec4165830b1502) (w 0x14601784e90016 0xc2c12980fd0b51 0xb2c01784e90016 0x48405b80d080e7)) (q (w 0xc8c21282f100e6 0xc2c028806b0022 0xe142058a1d0252 0xe7c1d789f1069a) (w 0x2c5d884e9009a 0xbc3af82cb1502 0x272428d82c28017 0x68c456402f887a))))) (q (q (q (q (w 0x11240af404d89d2 0x20043ff873d0e16 0xecc2b685e90512 0x1440d18ab480a3) (w 0x1f8c5f187a480a3 0x158c180812100a2 0xfac026858b075e 0x2874014807b0886)) (q (w 0xf1420084250806 0xebc1d9839f005e 0xb2c191831d069a 0xba026c4e90016) (w 0x13a41658a4b0606 0x8440c5405194da 0x2d7c3c5820d0062 0xa403d406b89d2))) (q (q (w 0x123c24e816d143a 0x2c165809d043a 0x1ce34283af09d2 0x1d4014849d1439) (w 0x6840c540798596 0x5744b180c2813b 0x1ffc3f1873d1002 0x15b4299800d0e4e)) (q (w 0x45419384b3070a 0x2c16580290062 0x30e0048a9d09d2 0x1f8c39e80411001) (w 0x285442387270ffe 0x2c3af80c30886 0x1061e18009153a 0x30e5af817d045d)))) (q (q (q (w 0x2f04511806b0f61 0x100421e8a9d0186 0x62a035c00900a2 0x13a45118aa301e2) (w 0x1ac3f140c396be 0x30c39387ff0e7a 0x4ec5af83270056 0x1440208401087a)) (q (w 0x2c165800905de 0xbfa015c04d09d2 0x1ec2020c32d055e 0x14617f8b7300e6) (w 0x2812035c02b009a 0x266c0558bc10b46 0xf14201815d143a 0xbac549802f0fc6))) (q (q (w 0x13a43ff827300d6 0x1c9c02680410816 0xac3eb873d0016 0x71404e85728083) (w 0x2654018837916c6 0x80428d8993032e 0x13a416580410606 0x1f5c0058727009a)) (q (w 0x197402840318056 0x13416580311756 0x3f414440318056 0x13a4165830100ee) (w 0x2dcc28d856e8083 0xbfc18b83790082 0xac018804b16c6 0xae27482cb009a)))))) (q (q (q (q (q (w 0x1b407c86850879 0x287410084a10b2e 0xac0028497090e 0x16274800b0596) (w 0x165c1e38ba301b1 0xb2c00283d307b6 0x42002c4e90016 0xae407c806d149a)) (q (w 0x226c2cb83c506b2 0xb2c3af83d31642 0xbe2015c00509d2 0x1e4c1ac82b9073e) (w 0x13a4165875f078e 0x441cf887a8063 0xecc0d1807a8023 0x5e4191831d115a))) (q (q (w 0xc450e80c9056e 0x109c008800b0ebe 0x13a4002802b086e 0x1e408a40318596) (w 0x1401584270062 0xcd2002c4e90596 0x165c3c980110312 0x25e44538a1d178a)) (q (w 0x1420284e90ebe 0xebc017402b8596 0xcd415c831d07a6 0x13a43af82b7065e) (w 0xac1658005080a 0x441d3890c8057 0x6242cb80d68023 0xb2c008802a805f)))) (q (q (q (w 0x462748005005e 0x13a450e82350965 0x441e282cb000a 0x1f8c14388008057) (w 0x15b42f481210ffe 0xc0c52b802b0a16 0x24341c284030816 0xbc19c858b00aa)) (q (w 0x1004202875f09d2 0xf14165800507a6 0x13a42c585a90022 0xac11a88ac8057) (w 0x1400883c5143a 0xf143c9400589d2 0x2d6c3a94011878e 0xbe1ad87d68057))) (q (q (w 0x2e1a018ca730ea5 0x298a020c10b031a 0x1f8c52b807d02a2 0x1460a98752809b) (w 0x2c393804d0e7a 0x1ae0648a5a809b 0x1ce40d884910e1 0x2c393896d0099)) (q (w 0x1a403582ba809b 0x2624539406980e2 0x1c9c54e87d701ce 0x1f8c205804d0016) (w 0x34c26e4071885a 0x16c035807100f3 0x1ee1cd8b9480e3 0x2dc03d8ab70fc5))))) (q (q (q (q (w 0x1f5c38580050ff2 0x1c9c034807114ee 0xb2c03883db0016 0x1ec3eb40698ea6) (w 0x1a42568a5280e3 0x12b41fd8078813b 0x1562034c09d00d2 0x2a743eb80e70896)) (q (w 0x16c026800b0e4e 0x143fc839b0ea6 0x59c3f181630e16 0x1c203cc7b100d2) (w 0x1e405b813714ee 0x58c3f187530e16 0x1fe43d8806902ce 0x1a60058727000a))) (q (q (w 0x2fc3a9807b099d 0x143fc80690e7a 0x2b2038c00b0e4e 0x1ee3d88079846e) (w 0x13043ff407180e2 0x211c17488011326 0xc0410b802107d6 0x101405387d70786)) (q (w 0x1cf400587270596 0x1f5c54e8a7700d2 0xec0f1402180e2 0x29dc01480210576) (w 0xc0403887d7153a 0x86034800b0e4e 0x1e0a014c02909b9 0x165c45e803b89e2)))) (q (q (q (w 0xa451a8139143a 0x843f180050596 0x1345e689088053 0x2c39380bf00b6) (w 0x1ffc13983d30816 0x1a439e83c7150a 0x1f8c1658029080a 0x135c5ec40218042)) (q (w 0x2a52014c7eb092a 0x1f8a034c4490a6e 0xec193407186b6 0xb2c3f18a5700fa) (w 0x271c09d409d8042 0x22c09140a7863e 0x2a742d282f1064e 0x13c4010800b0596))) (q (q (w 0x6e070801a8117 0x6c3eb808b014d 0x143fc82cb0f06 0x1fcc00587270f76) (w 0x11d403d8021009a 0x49c20587ff013a 0x3b41ad89dc8037 0x27400587270ffe)) (q (w 0x12b408087d7009a 0x6e205801b0e7a 0x1d4c045cad917b5 0x13c445e84950fd6) (w 0x187c3f982cb0f06 0xc4353881b0d66 0x1c9c04e81010fae 0xaa053c0050016)))))))) (q (q (q (q (q (q (q (w 0x29c28985c90afa 0x1f5c01886a91052 0x1cf425684370202 0x2c393801b04e6) (w 0x1ffc04e80050ff2 0xc8a00dc40b00f6 0x1fac03487d705d2 0x1fe416588bd092a)) (q (w 0x1ffc04e8021009a 0x12b400d88010816 0xae01d8437000a 0x212401489631639) (w 0xac39e88a50dd6 0x1fe4165801b1002 0x1ffc04e807b000a 0x20bc2be88688037))) (q (q (w 0xa616b87ff06b6 0xaec06981870f05 0xa420b873d07f6 0x12ac56f850b05e6) (w 0xb2c24a84d7117a 0x1ffc0028021009a 0x27400d8a770fae 0x1abc58b8bee8053)) (q (w 0xdc3c1402b8c3a 0x1401c87bd01a6 0x2e9201bc01b07f6 0x205440886ed003a) (w 0x2d6a00ec44b01ce 0xe6209851311ce 0xae34a89a90055 0xb8c01b8ad311a9)))) (q (q (q (w 0xa43f587ff009a 0x112c005872701ce 0x29dc3eb809d0ea6 0xe1419040378036) (w 0xb5c0608b950f06 0x19fc01b801d0bf2 0x1eec01586f50072 0x112c03d80210fe6)) (q (w 0x1d4c0738b5913f2 0x143fc87ff009a 0x27400d8a770fae 0xa43f5800b0e4e) (w 0x1c9c03d804d122e 0x2743a9844b0016 0x6e00d8a770fae 0x112c570882b0071))) (q (q (w 0xa60608810803b 0xb5c1908385172d 0x304010804d0052 0x2c393807b013a) (w 0x1e0c00587270262 0xae31e86388053 0xa604e835b0051 0x10e4174844314dd)) (q (w 0x1f5c54e8a771326 0x2c16580190052 0xa600d807b0042 0x264c174803b0645) (w 0x6c01082cb14ee 0x187c35980308043 0x10e439e80bf0216 0x6c01087d70816))))) (q (q (q (q (w 0x1c9c026807b013a 0x112443840318016 0x3ba01bc8491036 0x1a54570870315ae) (w 0x1cc1f0868d0d4e 0xe65ac84490a6e 0x1c9c03d804d1125 0x185401087d70016)) (q (w 0xef409880388077 0x1204242838b0d3a 0x1cf44f088010892 0x1eec35387b10076) (w 0x2742e0804d0fe6 0x65c3f580050ff2 0x2c393801b00f6 0x1ca01cc0210fae))) (q (q (w 0x2e5201dc4490a6e 0xeec1c78aaf016e 0x205c1df83e11572 0xc401687530896) (w 0x1fe404e80290fe6 0x6c0cb87eb000a 0xe440d80210fae 0x4c4005872700f6)) (q (w 0x2c39380210fae 0xa621b89b48043 0x2042018c59d03a1 0x764591403981ce) (w 0x122417e8afe809b 0x2e7a034c59307d2 0x7945bb40738096 0x8e03b802280f7)))) (q (q (q (w 0x226204ec3011002 0x23fc03e842b0f22 0x354284409d813a 0x10ac005808f033e) (w 0x1c9a005c16b127a 0x2e180800b0046 0x24a2011c2111689 0x28f42a189e70726)) (q (w 0x1cf438587eb052e 0x6ec01287f30ea6 0x28ac35d850b0a5e 0x1dc03c8217013a) (w 0x5441bb843f06ba 0x26ec55b816d02ce 0xc04052800b0012 0xdf401186990b56))) (q (q (w 0x96215832d13fa 0x252c0f9818d1139 0x21e401282690546 0x1a9434c80b70b76) (w 0x2adc1968079042e 0x2c00489bb06fe 0x27f41be80230ebe 0x13c408440238856)) (q (w 0x2adc0b3875f0046 0x1e4215800b0206 0x9652b83de8047 0x10ac06a807d16a5) (w 0x11cc2dc85da80ef 0x9403b8a0d10fa 0x40c04e85dd0046 0x1e421580090016)))))) (q (q (q (q (q (w 0x9a41a5400b860a 0x964dd81510047 0x6340f981fb0609 0x18541468821047e) (w 0x1de0dc810b104a 0x175c29385bb0ebe 0xdf44dd80250d76 0x54410b846506fe)) (q (w 0x1da04ec42b156e 0x1aec2eb85270b76 0x1de3af842b042e 0xaa44a5804103e5) (w 0x85c4dd80770546 0xfaa020c75f02a2 0xdbc0208b0b0886 0x274244837506e6))) (q (q (w 0x10ac55b8167011e 0x942eb4041816e 0x1040e085930786 0x2adc196800b016e) (w 0x164c2ed40258856 0x10ac55b802507aa 0x10650487d6804b 0x1de3e589df0fad)) (q (w 0xe9455b82a7094d 0x23c01287270856 0x1a02012c00b0856 0x72a047c6870096) (w 0x16442c985b90c32 0x5dc28d8883038e 0x9400581250856 0x26dc5b08a0a813b)))) (q (q (q (w 0x153450487691016 0xa0c04e824f0ed2 0x1dc204ec1250856 0x147c3ae85750986) (w 0x1a1c24b84430cf2 0x148436182850406 0x2c2c1e180130a9a 0x940058769085e)) (q (w 0xd2009c09d025a 0x4e04e80131576 0xd621583530d11 0xd415383df1425) (w 0x2c01280130662 0x14d45a68564806b 0x2d8424685ef070a 0x20042688752813b))) (q (q (w 0x1fe415382a1013a 0x1fac3e582dd01da 0x5c00587270e7a 0x174c285868b024a) (w 0xd428485b90bae 0xd6009842b004a 0xd404ec24f0609 0x14841ef83a4806b)) (q (w 0xd6012800b006a 0x5ac2eb85b90991 0x192053c0350856 0x4410586c3018e) (w 0x19e41dc80870a12 0x252c5098491019e 0x10ac0538279050a 0x4c3af803502d6))))) (q (q (q (q (w 0x8dc009c00b004a 0x5dc2538a08804b 0x22640058025024a 0xad2005c01304fe) (w 0x2c2c1a9844d0792 0x164c3af800b0152 0x9fc21583370b12 0x1494284400b8026)) (q (w 0x54421f88108027 0xa2c50980b70912 0x2a2c27a82dd0d4a 0x12c3a187a910de) (w 0xc043d887a30856 0xd60768810804b 0x8ca012c00b0049 0x10ac34485d706a6))) (q (q (w 0x941808bf680cb 0x15740da85d6804b 0xa3c42140878b6e 0x39414b8824814f) (w 0x2f4c44a40a982b6 0x843f340ab94f6 0x2b637285d28043 0x23a061c1a50609)) (q (w 0x105c2e8408f95f2 0xdbc2bb40c784e6 0xd7c2a480571292 0x1644508405789a6) (w 0x2a32067c46d1522 0x1ec41840d181ea 0x1afc4248b191226 0x103436986d11052)))) (q (q (q (w 0x124c4e885650826 0x14dc1ca85ad0a1a 0x3565dd884080f7 0x35e235846d0a11) (w 0x25206cc4f70609 0x1694075404f809e 0x3861d681ae812b 0x2dea075c04b1489)) (q (w 0x13fc1e040ef8b6e 0x3d60b2811681e3 0x8c200ec15b0039 0x2412c40f98b32) (w 0x3f60048bf881f7 0xc12034c58900d1 0x81c182410389ea 0x45610483048213))) (q (q (w 0xc1208bc20f0609 0x13bc18241238422 0x4a627c8304824b 0xc12096c4eb0609) (w 0x1394182412f89be 0x4de10983048267 0xc1209cc1ff0609 0x1bc182413b83fa)) (q (w 0x19e033830480df 0xc12036c06d0609 0x654182414b834e 0x1d603a830482af) (w 0x20afc1a90609 0x40c299400181be 0xb7410a8ae481bf 0x7c1164161808a))))))) (q (q (q (q (q (q (w 0x1ea200fc0c1021a 0x5a6025872104a2 0x45608a81390371 0x1f2c3eb82dd17b9) (w 0x1c2c287892482d7 0x4c4409416d8f96 0x11c04f4131887e 0x144c45840478146)) (q (w 0x1a7c31f841b03ee 0x1c6a04fc63d0bfa 0x543d4416f8e8e 0x5de5e18a0e802b) (w 0x5dc4e38427023d 0x1b415d411f8202 0x13343f1406d80ea 0x10dc16883da82f3))) (q (q (w 0x61650384428303 0x57a0c3c2550e95 0x286c3f1418982fa 0x6562ff82988317) (w 0x65e2868b311632 0x127a0cecac315d1 0x173a0cfc51902fe 0x1adc414849f044e)) (q (w 0x2baa0d0c5810afa 0x24dc2bb41a386de 0x4c42241a58a9e 0x2704077890308d6) (w 0xd5413c837a8027 0xc5434c88450bae 0x97c53a40ef8b6e 0x7a20d3c5a508ce)))) (q (q (q (w 0x6a62a4804311a6 0x16fc2ab81090371 0x6ae2f685ef0556 0x28dc2f78379034d) (w 0xf920d7c4670786 0x14220b0c3bf02c2 0x10c20d9c5551676 0xe8428441b582ce)) (q (w 0x4bc0918043123e 0x14220dbc5490962 0x6e649f89af16de 0x123c245841f00f9) (w 0x70423480e88383 0x24428440e98e22 0x11e02380a1010a 0x2461d583a30a11))) (q (q (w 0x147c2844047808e 0x104c2e38b4e8143 0xe2c4e241c1881a 0x51c222811a8387) (w 0x62c38f4147829a 0x7161d48508829b 0x28442c881a91522 0x14220d4c4b108ce)) (q (w 0x247c2a4800d019e 0x360918549025e 0xa4c07b80bd15c9 0x33e136896a817b) (w 0x19e033806f0575 0x1422037c6d70381 0x26dc54381d1084a 0x58c1db41c18b4a))))) (q (q (q (q (w 0xfcc0588220838f 0x7b414d83790b36 0x16dc4e086fb1172 0x2c63af83c30b4a) (w 0x47c1b588971309 0x7263af810102ee 0x11da069c0d317a1 0xd5c14f885b000e)) (q (w 0x4540d281a3025a 0x1b8c2f4842d0b7e 0xf0c0d381af0a9e 0x28dc52f80090382) (w 0x6a208ac75f0b4a 0x45608a875f025e 0x3ba058c0b11069 0x10d44fb801303da))) (q (q (w 0x1d7c1e185a5136e 0xf54088844281df 0xc740798075069a 0xf0c177897b0646) (w 0x4cc03ac75f058e 0x44609687e681e7 0x16940e889b71115 0x11ac050412d8ebe)) (q (w 0x1d7c54388450062 0x21c29582628143 0x2114018885701ae 0x2843af85a10096) (w 0x32c4538686810f 0xf0c4c58957023e 0x4a42d440cb8ebe 0x35a0d2c5a10347)))) (q (q (q (w 0x1d7c2db80310876 0x35e1e185b7015a 0x1ce0e2852300e5 0x1f449b806901d5) (w 0x12c12484670912 0x1224370807280d3 0xaea034c46700d2 0x5945da80470102)) (q (w 0x214284404780ce 0x5945a580470146 0x6141ea404780ce 0x2061e18a5f00e7) (w 0xea428484b10129 0x21652a86e3075e 0x1d1204ac8270e89 0x1ea4051c5370306))) (q (q (w 0x12c3d287170f5e 0x1d3a075c0df013a 0x35c0434165904e 0x28426240878f6a) (w 0x21e205809d010e 0x42c2e38ad50c2d 0x18643d380e50696 0x11ac23682bd016e)) (q (w 0x27ac44388e50e8a 0x1ed43d987a903e2 0x2863af804b0816 0x42c136806f0c35) (w 0x274050406f8696 0x35e04e87168143 0x5e407580870142 0x39414b80d4810f)))))) (q (q (q (q (q (w 0x1a2c2d5875308a2 0x2fc05487528143 0x462075c73d01ab 0x2843d841198cb6) (w 0x9c16240a18fc6 0x223c095822a804f 0x39414b8653147a 0x4ae05f82171462)) (q (w 0x1f8c0ae875308a2 0x21c39380a10e7a 0x4c07786988143 0x20042db812d0027) (w 0x21c3d8840b0142 0x209c3a940a18ebe 0x1c9c05080ef8ffe 0x22da096c0870fc6))) (q (q (w 0x5e63e5870b0a1e 0x4fe1408163027d 0x22bc0b180231751 0xb5c3ad805d0a1e) (w 0x1c9c3dd8007018a 0xcac33f80dd0602 0x1eec3f9843f089e 0x283c3e583950032)) (q (w 0x1c9c3a9815b0ff2 0x7dc04b81788033 0x17f4442863f04ea 0x2c644d381dd037e) (w 0x1ab435b88290dae 0x6447584850d52 0x1fcc3d8875302b6 0x103420987270f76)))) (q (q (q (w 0x1f9c286812d1002 0x283c3e587f9072a 0x1ffc20b873d01a6 0x102c04387e30142) (w 0x9c060822c8033 0x185c4c7888f058a 0xff2011c21500be 0x42c138861702e2)) (q (w 0x263c02e88af0696 0x39410b8023058a 0x1d4c0ad87ff0f76 0x18ac33284990fc6) (w 0x113c33d832b0c66 0xe543a987bb0fe6 0x522011c7e30ff2 0x16f420480890226))) (q (q (w 0xd744458687038e 0x22bc4ba832b05a2 0x16c02e80b7022e 0x290c087810b0e16) (w 0x1214359861f0c52 0x1cf43dd87f30046 0x1d4c072815b0786 0x1f8c3fc83950602)) (q (w 0x15940ee80aa8047 0x1acc5988b19134e 0x187c44788290dae 0x14341ca86170c36) (w 0x52458c811a804f 0x1aa404486291052 0x113c0e181c70d66 0xc195862306ba))))) (q (q (q (q (w 0x17405d8117115e 0x43c085870b00b6 0x143447680271486 0x1fcc18080230fce) (w 0x1ffc3fc873d0f76 0x39410b87e302b6 0xe1403740038ea6 0x137405b80ff063e)) (q (w 0x225c45382c70fd6 0x47c3f3868701e6 0x1f2c00d81c90202 0x104c3dd840b0006) (w 0x3940ad87f9081a 0x200400c87530e4e 0x1ffc20b873d025a 0x21c3d887e30142))) (q (q (w 0xa4c44240038ebe 0x22bc1a5882504da 0x2b4200cc0e50656 0x2b9c04d8687009e) (w 0x143c0b180e1001e 0xb6c3ad805b00c2 0x64400c835d070e 0x6ec140821701ca)) (q (w 0x1f2c09187bb0fe6 0x1d4c0ad800d0fd6 0x22bc138834a8047 0x66072832b0032) (w 0x9e02d80e10a1d 0x6416d83870eb5 0x56c10b80e50322 0x8c0c9888b004e)))) (q (q (q (w 0x103420987bb0fe6 0x32c3e587530e4e 0x2843ff84170e7a 0x343f5840b0fc6) (w 0x1ec409688010006 0x1d4a001c75f010e 0x26c4011c7eb04aa 0x1c9c2058a0700e6)) (q (w 0x1ec400587ff0786 0x8a2027c75f0006 0x4aa02ec46108ca 0x13c21f875302a6) (w 0x13e3fc873d0e4e 0x2f9c02a85a70045 0x8e1e187f907aa 0x1ec400587ff0816))) (q (q (w 0x10fc1b0875280ab 0x1ec400587ff00aa 0xc4008727009e 0xc2058080809f) (w 0x102c02784671542 0x2bb2027c0030f62 0x281c1ea8073092e 0x6e202ac75f0786)) (q (w 0x119c08a405f82ce 0x15421f812a80df 0xc1c3a981511002 0x102c39e81b9010a) (w 0x1c9c001804f0012 0xc3d8804f00be 0x3ea02ac09d009f 0x168448285a9024a))))))))) (q (q (q (q (q (q (q (q (w 0x1d12040c003009e 0x1ebc040808584aa 0x1543da87170f52 0xc02780690096) (w 0xe02780df0816 0xc42c87b110b6 0xb5c45a87ca8007 0xfbc15e886d087e)) (q (w 0xf0c1e9807307da 0x169c393873d02ba 0x1f9a027c7e30ff2 0x31c3e5850d14ee) (w 0x182c35486f711a2 0x60c3a94055819a 0x16dc00940698a6e 0x1fac3fc80691002))) (q (q (w 0x13c3f187270ebe 0xc02a8a468027 0x13e13980bf02ba 0x275c3d6804d1109) (w 0x16c428a86bf0dae 0x1a9c356857b0b5e 0x23444fd88c3119a 0x1eec3f987cb072a)) (q (w 0x1ffc02787f8809b 0x1c9c39e87e30026 0x13e23680b08027 0x1fac02780691001) (w 0x1f8c39389030ff2 0x35440040138026 0x1cf43f1801313ee 0x143401040138e4e)))) (q (q (q (w 0x1bdc46880c70f96 0x291c302860b0d52 0x1ffc13980bf02ba 0x1c9c001873d0026) (w 0x1faa009c7f90fc6 0x278440087f900d2 0x46435940218fc6 0x20043fc800311a2)) (q (w 0x60a027c7cb13c2 0x1d4c02984cb0a6a 0x25ec09982ef171a 0x10e4010896d009e) (w 0x1c9c3f189e11002 0x1f8c07780218026 0x63c4c1404f8e4e 0x30405d865b1386))) (q (q (w 0x9b413889bf0d66 0x1f2c026839511a2 0x39410b87bb0fe6 0x137459389be80a7) (w 0x229c1638897016e 0x72408f81770d0e 0x1d4c072805312ae 0x1d7c1e187f90006)) (q (w 0x15625e8b4e80a7 0x4c3f5896d00a5 0x1c9c3f180210ffe 0x51a029c04f1002) (w 0x18dc149824103c2 0x43c0678ae90c42 0x187c31488291536 0x1acc35480bb0cb6))))) (q (q (q (q (w 0x85c1ca88d1137e 0x1d4445406981ca 0x1f2c4b78133023e 0x1fcc001875300d2) (w 0x1c9c09387f90f76 0x14c4b688010ebe 0x1ffc0098727009e 0x2562009c7e30042)) (q (w 0x20042d2854b150e 0x11ba010c75f01d6 0x843ff82730dce 0x85c39e80bf02ba) (w 0x8600987270fc6 0x2094400828d1189 0x13e072815b0152 0x1d4a029c0b71449))) (q (q (w 0x840298891009e 0x13e39387e30026 0x247a029c8a3148d 0x18da034c0e10296) (w 0x11fa03ac26d04e2 0x143c1cb8099028a 0x206385815b0f96 0x32c080811f05c9)) (q (w 0x7e404080878ebe 0x1acc57385fd0c7e 0x187c14682930c22 0x9a413682710c36) (w 0xc1a5810b104a 0x3940ad85630fe6 0x217a044c8271002 0xa4c0fc81bd00ea)))) (q (q (q (w 0x184435989610102 0x186c30f888f1042 0x1c2c52186170c2a 0x2063e580e50fe6) (w 0x282c2a880691115 0x1d7c0918ae704ee 0x222c05780c480d3 0x20c0078029016a)) (q (w 0x58c034880b0502 0x17dc2fc86410102 0x2ec04387cb0322 0xc04480b70182) (w 0x85c09185630f76 0x200400687eb02b6 0x1c9c3af8753104e 0x1ffc01080130fc6))) (q (q (w 0x14a006c7b1009e 0x2fc00188010b5a 0x2c3ff82730e4e 0xa940d7400f801a) (w 0x1cc54982f50092 0x1cf400785a514be 0x291a007c00d0786 0x4e13980bf095e)) (q (w 0x1bda010c05d0045 0x843f387f70232 0x1fe4006842d0e4e 0x3400587ff0006) (w 0x119c3374021801e 0x3c00680211002 0x1d7c405400f8f62 0x8e3af82768043)))))) (q (q (q (q (q (w 0x17ea024c75f0665 0x1d7c5bf404f8ebe 0x1a63af8b4880bb 0x742039c75f0581) (w 0x1d7c07e40818ebe 0xc63af8030810f 0x6aa02bc75f00ad 0x2400740898ebe)) (q (w 0x1bc4004009801a 0x1ec40058032801f 0x340078727001a 0x17c39e400f8012) (w 0x343d88009001e 0x24c481400990a6 0x274004400d815a 0xce09285a8801f))) (q (q (w 0x22ea02fc04b0f51 0x287c16b890313d2 0x1aac06d88b31262 0xf0c1ca88d1137e) (w 0x242d0800311ca 0x2fc512873080df 0x1ebc007806f016e 0x1ec3d3406f801e)) (q (w 0xe543d582ad0f66 0x1bc01987af0f6a 0x3c00485a100be 0x17c007871680bf) (w 0x16dc1e1800c80bf 0x17c00485a10066 0x17cc0ec8074801b 0x2a6c36b85f9047e)))) (q (q (q (w 0x2ec060865b0c16 0x26fc35986a90d5a 0x25fc47288d10322 0xe543d587b3042e) (w 0x12c24c87a91456 0x340048003013a 0x1b5c4de805480bf 0x9b413886b71052)) (q (w 0x234456286a90d5a 0x23942868493072a 0x1e743d487b30f4e 0xc02f800f0096) (w 0x1eba001c00d0012 0x24001800d813a 0x2743d0400390de 0xca001c0030012))) (q (q (w 0x3ec3d2400f8b42 0xc004809d001e 0x15604287b4801f 0x35c482809d002a) (w 0x1c0434015801a 0x1e9452f89b9024a 0x3c00a8009013a 0x22001c0090006)) (q (w 0x240d2800310b2 0x21bc04a87b48007 0x37c0014007813a 0x2743d440038012) (w 0xd9c3ab40098096 0x38c3c786450a2a 0x2fc208841910a2 0x3e13982170b5a))))) (q (q (q (q (w 0x2d1a00ac0030081 0x1061a3833f16ea 0x14fc57a865512a1 0x9b422c8adb0eae) (w 0x7ac42b405f84e2 0x278439e87d70816 0x1be00587e30006 0x2344353881b0209)) (q (w 0x1f8c16e815d00de 0x278400587eb0e7a 0x1fe43eb87ff002e 0xc3e587b1002a) (w 0x2ba44f2406f8e4e 0x1bbc19580bb115e 0xe5423c8b8f15de 0x155c011407b81da))) (q (q (w 0x168c0b380890bde 0x1fcc3dd807a8047 0xc3eb87cb0ff2 0x38c011873c810b) (w 0x164c04787e70a1a 0x155459d85ed12aa 0x2bd414680850fc6 0x3b43f585a30ff2)) (q (w 0x21621f80030fae 0x1eec55f845b0ea5 0x1cac57740878fe6 0x2ec043808f88f2) (w 0x223c30e8a4710a2 0x1eec04286530cb2 0x3b410b87cb0fe6 0x1782042c0030fae)))) (q (q (q (w 0x1874041870b0a1e 0xa0432c80b70286 0x8457a878f0ea6 0x8c0b38093851a) (w 0x104c20c87e30e7a 0x102c3f5843f010a 0x21600187d701da 0x1b5c30e81b102c1)) (q (w 0x1934410881b160a 0x291c3c786450c96 0x207445d409581da 0x207a04bc2df01ee) (w 0x22bc1958b8f020e 0x2dc1ed82bd012e 0x1eec1ca80ed012a 0x102c3e587f90fe6))) (q (q (w 0x25e00187d70e4e 0x3b405f80510695 0x22ba028c0030fae 0x1a7c1f28095129a) (w 0x2afc20d82d90712 0x3b43f987bb00a2 0x25c028c0030fae 0x25639387cb0ff2)) (q (w 0x19642e5869513a5 0xa3454b8af50dd6 0xd1c20987e30366 0x540428095067a) (w 0x3b43f5806f0f62 0x21600187d70e4e 0x256076821716d9 0x196430e8001011d))))))) (q (q (q (q (q (q (w 0x104c23c844b012a 0x6138826d01da 0x15942b581dd013d 0x195c36b808f8f12) (w 0xd0c1468af50ea6 0x1fe43f980870112 0xc3eb80ed0b46 0x1f8c0b38a51070a)) (q (w 0x421f873d0f62 0x17743eb87f30f76 0x1fac39387cb002a 0x9c413682690006) (w 0x1bc04282730b8e 0x1a5400f830e8003 0x194c32c888f0c3a 0x56c1588b1e810f))) (q (q (w 0x8fc57a80950526 0x3b410b8413010e 0x17f2044c27104da 0x1a6c57a80950526) (w 0x3b410b841b010e 0x1d4c368808e810f 0xcfc0d9828d152e 0x1f8c043833d0686)) (q (w 0x9c42e380010112 0x3b4042827304da 0x1fe43eb87f30f76 0xc3e580150bba) (w 0x63f5806f0e4e 0x1f9a017c003005d 0x291c04680b70302 0xaac07881f4810b)))) (q (q (q (w 0x214134826d0b8e 0x244c14681df0366 0x182c41486d715ea 0x1a5c34786930cb6) (w 0x85c07688cb07c2 0x17743fc80030fae 0x1f8c39e81670fd6 0x10442d783f507ee)) (q (w 0x1ec40008329081a 0x600a806f0e4e 0xa342468b3b0121 0xd2c3c7850f02a2) (w 0x3b410b80bf00fe 0x24a03fc0030fae 0x21600187d701da 0x1fe03f866f0e79))) (q (q (w 0x652043c0bf0239 0x2a5c58280cf03be 0x1a9c0ad88291536 0xbc23e89dd0d52) (w 0x1fe43f987e3072a 0x1bc3e580150bba 0x1c9c07682170002 0x136a044c0030fae)) (q (w 0x10b42aa873d051a 0x23600187d71526 0x1814029868f13a5 0x1ae40aa409381da) (w 0x174437586f11036 0x30451a87e70a1a 0x10fc5b08093016e 0x1fcc044808d00fe))))) (q (q (q (q (w 0x1f2c3d880150ff2 0x3b400087eb00de 0x1fe00187d70e4e 0x1c600180710fad) (w 0x2cc0ea8a050a59 0x4fc0be85bd078a 0x8b404883ab0106 0x194c0ac888f0e16)) (q (w 0x2bd441287530212 0x168c011828d0042 0xc3eb80ed042e 0x8e2e0842d1466) (w 0x1c2c287861d0bc1 0x2bd43a980830cb2 0xd440d9828d0042 0x28cc01180b70286))) (q (q (w 0x10fc038842d02ce 0x1c9c07687b1002a 0x1cf413480030fae 0x2f2038c06f04e6) (w 0x2a5c5828095042a 0x1a9c32d861f1036 0x22613880ed0d66 0x4c41de82d90031)) (q (w 0x143c0ac88390562 0x1f2c3f987bb0e16 0x1d4c00187d701da 0x11a046cb61067a) (w 0x23401480c9022e 0x54393846316c2 0x2dc451e402982ce 0xa3401087530106)))) (q (q (q (w 0x50c08983510366 0x8c51980b7027a 0x1f8c21681670052 0x1eec03880891652) (w 0x542ee87f90fe6 0x43f587cb0f62 0x1f5c39380ed042e 0x9cc39e82690006)) (q (w 0x1ea000c06f00fe 0x111c220841315ee 0x251c34a83e28043 0x19ca011c0ed00a6) (w 0xcac18685131582 0x13401188af020e 0x2cac16e87f30f76 0x1f2c1ca80030fae))) (q (q (w 0xa634a8bb88047 0x2bec32986591052 0x8c1368271012a 0x1104223844b0042) (w 0x63c07687f30f76 0xc3eb82dd097e 0x2cd402040218f96 0x1cf455f8167010a)) (q (w 0x1f2c3f987bb010e 0x1f8c00187d701da 0x193c04740238816 0x2afc1a1833f168e) (w 0x9cc13682710b8e 0xfd43a9845b0046 0xb743d887f30f76 0xc3eb87cb01da)))))) (q (q (q (q (q (w 0x1bc0008021087e 0x1c9c3fc80150bba 0x33c57d85d08047 0x17bc29a89230dd6) (w 0x1cf42168167010a 0x1d4c22a845b010e 0x12fc0c780ed0f76 0x1f2c00187d705ba)) (q (w 0x401087e3087e 0x1c9c3fc85dd00de 0x10601187b1002a 0x297415581170771) (w 0x19643758028808f 0x11c1468af51202 0x116c36f8afb067a 0x59c528875308aa))) (q (q (w 0x9b4138873d0c76 0x8c020826904e6 0x1eec21f80210fc6 0x1ec400a85dd0fe6) (w 0x12fc0c780ed00de 0x1c9c00187d705ba 0x8600087cb0ff2 0xc340ad8107128d)) (q (w 0x3b416e839516d2 0x2d1c1fc80508047 0x2ec58685d10b96 0x8c1558269148e) (w 0xa3439e811702c6 0x19dc57a885102da 0x1a5432d860b1052 0x1dc34b868f0d26)))) (q (q (q (w 0x17743f987bb0042 0xb7403787b1002a 0x1f5c59580ed042e 0x1fe400087270006) (w 0x1145df40018f96 0x8fa010c2e7007e 0x84022847b0c1a 0x103410b867b05ce)) (q (w 0x77c0cb40298826 0x20a45828a97007f 0x1b6c36986d10c16 0x143413a80288083) (w 0x10407683010f76 0x1fcc00187d70bba 0x20a401f8af48053 0x1a5c347865b0c16))) (q (q (w 0x1fcc01488e307ca 0xc3eb80ed0bba 0xd941c588ea8053 0x56c07682170042) (w 0xf41c580188043 0x8447188150dda 0x1034209802902b6 0x3b418087f30f76)) (q (w 0xa628680030fae 0x744fc802111a9 0xbc014875302b6 0x1fcc00d87e70a1a) (w 0x3b43ff83010ff2 0x66a00dc0030fae 0x2dc39e81b304e6 0x1c9c02c866f02ea))))) (q (q (q (q (w 0x1f5c00b87ff0002 0x863d880150006 0x4c02d8133064d 0xb1c0a881670e7a) (w 0xc3eb80ed01d2 0x842318b6100fa 0x54393801b0fc6 0x5c3ff80010f62)) (q (w 0x4e00187d70fd6 0x1acc42b83110129 0x187c134826f1042 0x574303846f0c2a) (w 0x2c39e87e3017e 0x17743f987ff13c2 0x1f5c07682170f62 0x2d6400c401b8006))) (q (q (w 0x27e4010c0ed02b6 0x1eec3a9815b003a 0x2cac00d80ed0fe6 0x1cf2014c0030fae) (w 0x59c05b86ef04e6 0x1f8c074805902a2 0x6c3d887f90052 0x400187d70026)) (q (w 0x270a000c727002a 0x66400f84b70432 0x16b410b823f0b6a 0x291a009c9b31052) (w 0x18544478901119e 0x224a00ac10d0c2e 0x1f5c3a9872702b6 0x4440af40298006)))) (q (q (q (w 0x9c442f817d02fe 0x2ec4f089c30ffe 0x20040c6818f00b6 0x238c40a810b042a) (w 0x1eec10b84e1014e 0x1c9c0ad80e70fe6 0x1f5c16e87530896 0x43d881230006)) (q (w 0x187c30580290e7a 0x1fac0b586970cb6 0x1f5c3a9844b0e4e 0x27d2014c0030f96) (w 0x39c4128651106e 0x62017c44b02b6 0x2b6423f82d90826 0x196434a86af102e))) (q (q (w 0xbc2fb862d02e6 0x10c3f3838511da 0x209c158880100ae 0x39c3f987bb042e) (w 0x1d4c225872702b6 0x5c3ff84b50f96 0x1ec409180030fae 0xa60148001025e)) (q (w 0xc3eb801b1215 0x145c060891c8037 0x67c17080191386 0x19d456c83bf031e) (w 0x1afc06880a7102e 0x185435b88211036 0x85c225815b0c2e 0xe4413040198926)))))))) (q (q (q (q (w 0x104c28b80630342 0x1afc045867507c2 0x2c5c087844b1036 0x39c00c810b0176) (w 0x2734031402f82b6 0x112c04589a90826 0x56c0738b17021e 0x9c40bf885e807b)) (q (w 0x29c57a82931386 0x1a9c01e86970cb6 0x2c5c05d802f0c8a 0x1f9c00d80190216) (w 0x1fcc3dd8217000a 0x1c9c0ad80e70002 0x1fac01483010ea6 0x209200cc0030fae))) (q (q (w 0x284414684070282 0x12b40e985bd1606 0x2aa402786870ae2 0x14024854914c2) (w 0x209c56e88010e7a 0x1d4c393815b01ce 0x1ec4091802901b2 0x6400b87ff0002)) (q (w 0xc2200bc0030fae 0x5430d80b70cee 0x441c2850f021e 0x2a3c0da8a51076a) (w 0x13844008001085a 0x1cf40b387cb05ba 0xc3eb80e7059e 0x1c9c00587ff0ea6)))) (q (q (w 0x5600b87e30f62 0x545b080270261 0xb7427088010002 0x39c167873d0f96) (w 0x1ffc3a980030fae 0x1ec400b87e30016 0x10b458040158e4e 0x1f5c07382cf0e7a)) (q (w 0x1ec400587ff0006 0x1c9c00a81590e16 0x400b87e30ea6 0x43d881230fd6) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136355549216821),(1,1761333),(2,16175112393),(3,1144051202939166773),(4,2039910),(5,16980385985),(6,16712073328),(7,172884213875445635361611049392987154128921),(8,14161658060),(9,20942753274434087012288508136563239574106859762314336046096406),(10,1117019164848095285),(11,136349643186229),(14,37783101264014817846616089),(15,93097618525725993520513029),(16,11419241678048235381214010882237014346926055956486),(17,39098826292337296491905665663398414575528774639641),(18,1139536065151549513),(21,479136350120297425260026634645980542402589),(22,1540284404982276118),(24,1148557009912316124),(25,16712122597),(26,3468379737510031597588),(27,15237582622516415488022),(28,28412966809682179250135060),(29,124826276857168573766492182),(37,2040039),(41,4612235508163488948244),(42,76773873658265339802591257),(46,1139536614907035805),(47,1416267480067650649834985084687460047216091161),(50,1139536065151434940),(51,9799082121),(52,1139536614571491485),(53,125907571548307),(54,13490077833),(57,139104999555229),(58,14610384314609596538926),(60,1581108),(64,1148557009710989532),(78,2040001),(81,58033125323460311863697433),(82,16107044936),(92,119998505593084561550729220),(97,2039832),(122,1148541614802837649),(124,71637267518366271824879669),(129,16712081641),(144,1753174),(146,16712016101),(148,16712016073),(155,16174686353),(156,16174686383),(157,11879702673),(166,15033171992),(167,389329884951174371177438964367626783047694),(171,11745419399),(175,1044931881714614408),(178,69517920663841934796038169),(180,16710942744),(183,900803494196871191),(189,812186593374793230411010482246),(195,554635525606818109447677059097),(196,1044931881714384933),(197,15033639008),(206,983027758150590121552694681609),(209,16712122569),(219,1148550411634614465),(231,16711860310),(246,15436906723),(247,38388006895683748143300637),(258,9408924972659376513169),(266,10330505473188882989061),(284,15237506057473788264511),(307,9335178533160036745417),(324,136905708413129),(328,210015244632123),(359,4611924726252015132694),(381,2039915),(416,114860939934234693262360653),(418,1711436586065436741),(420,4685981958111478079561),(438,4685981958111276752969),(479,1540282755445891091),(486,9334737104521325355032),(492,67704531880377345194516553),(519,3579078225696647258134),(522,12987016787980898795549),(526,210023767433310),(528,105562780213273),(541,1139548160047816861),(595,1139547610292166844),(598,14832746653),(606,1711436585126076507),(610,17047691390),(611,3579060196456140087321),(614,16711942240),(624,572004986129915935),(638,1657456611449118793),(640,83569393541149),(642,13503521126143398363182),(673,572024229797994543),(687,16711385116),(705,2039860),(707,1715938534814793778),(771,10330613578271906013204),(773,3547445),(775,1148557009912447198),(783,3547417),(787,3514655),(791,1139547611030364308),(808,3468379719917845553172),(810,3137847),(813,3547447),(816,594257162724064806676216750104),(819,11990861078954968186946),(827,3481929),(829,14942340130748496445506),(840,3449175),(842,3514711),(855,3514721),(870,10201260055),(874,8855401035659521876039),(875,3481969),(876,14093884491596093415511),(884,139104999669917),(932,139652338819167),(966,1022615550695204518670360952854),(967,3210012724991264759828),(971,12618036865012607639574),(998,623991300413729154540505931863),(1018,12101528030949210136644),(1034,3579060201952221798408),(1035,12618009843414641926169),(1037,3383639),(1040,3383607),(1042,2287634973514098982932),(1044,3416445),(1045,3121505),(1048,14093884498193834369086),(1058,140204713017564),(1060,3383679),(1065,153),(1066,139104798736604),(1067,140204712886460),(1068,2039961),(1071,169328817643556),(1073,140195182403647),(1079,24),(1082,123709152665801),(1083,8486204919017993150497),(1095,3416373),(1097,10330568523584135995417),(1106,14020097521897922011165),(1119,1589839394113216572),(1121,37783433305410893599178784),(1134,76171219038349435975893196),(1136,12618144956902162350105),(1137,3468379737511440990233),(1138,105559626096665),(1146,864776896871931929),(1154,16913473660),(1159,16979828883),(1162,279805582297442758076450619465),(1203,702614870398566425),(1243,140204713058509),(1244,17114800360),(1264,140204712665245),(1289,9335133490567028736160),(1292,72544035579977143990100055),(1296,1148555360644874430),(1297,140204444623049),(1301,67),(1304,1396185707030241305),(1311,1148555360644612191),(1315,169328817643540),(1332,1585389670891126816),(1345,1148557009375502556),(1349,712727),(1350,1860038328989302806),(1355,1860038328989499417),(1356,10330415389101976133654),(1363,14093884498193632993367),(1368,76171182117838041390915780),(1371,123709823770784),(1372,262474421489161483201370275844),(1375,262472305979671133941301526556),(1381,1085491218744877213),(1382,12618036865013211799574),(1388,1540281106178498585),(1390,4612122915423555657753),(1396,14647043593583743614985),(1405,309519165997544756919495245870),(1415,10367565622014466637846),(1422,14093884498193834369118),(1428,12987016787982040137801),(1429,56630687506439),(1436,1139526167331766300),(1440,702609372504858647),(1452,34155954870289456265691158),(1457,70126184003803232857030790),(1460,279805582297442755326731616278),(1476,123709152592029),(1481,12987503185538090344480),(1482,3579060207449779937300),(1486,7083986621302447480852),(1495,14905446626656480772125),(1511,24181209932196912868540433),(1519,846789374361613980964590247961),(1521,136902150586440),(1523,10537312390),(1526,38386604776478418539847700),(1529,12885942359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2513485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x14140d681e7029d 0x179c05c86210d96 0x1c1410a8ad9077e 0x196c30a86270d2a) (w 0x28c416c8a970cb2 0x39c27082cf052e 0x6dc400845d0b5a 0xc3eb8015096a)) (q (w 0x43a985630e4e 0x5c3f1800b0ffe 0x1cf200ac7cb0f62 0x39c00082cf1596) (w 0x1c9c00187d70ea6 0x5c3f1800b0ffe 0x8aa000c0150f62 0x1854447881b0f2e))) (q (q (w 0x2005c10d0c2e 0x20ac594400190a6 0x245200ac417114a 0x5e1ca847d117e) (w 0x6613984171185 0x5a200dc0ed02d1 0xd2439940279126 0xa639d87390e7e)) (q (w 0xbe1a4816f0075 0x1f6c39a80150f7d 0xe545ca40158faa 0x2fc02587e90e9e) (w 0xb7401c87508077 0xe605f803b0692 0xf63aa80e716d1 0x1f9401fc3d90fbd)))) (q (q (q (w 0x1f3a020c7e10f82 0x7bc3f787fd002e 0x540148273082e 0x5e000804b0006) (w 0x1cd43df83950031 0x5422485ad0faa 0x1fea00ac7db0fb2 0x12c22480170f9a)) (q (w 0x5e00180150002 0x5c3948add1005 0x12c00180150052 0xec1e640178002) (w 0x400181cf0692 0x6401c87248033 0x400181cf0892 0x57433088768033))) (q (q (w 0xc0e780290032 0x224a00cc0010096 0x1c6c0ae802f0c2a 0xa400c87c50f92) (w 0x40258003039e 0x5743a4803c8033 0x1ca43f787fd0f9e 0x73c02580290032)) (q (w 0x2c3a00cc0010006 0x102017c89301da 0x12c00181cf0032 0x57400a40198002) (w 0x5a00ac7350e3a 0xd2439440178032 0x57443b87250e36 0xc00a8029002e))))) (q (q (q (q (w 0x5600c80010096 0x14a00bc04b007d 0x16b413980bf001e 0x1f9400b87d0801f) (w 0xc00a87e10f82 0x28643da40158002 0xc0908251002f 0x540c580010096)) (q (w 0x1acc5348a20802b 0x2fc412861f051a 0x16dc1e6801b004e 0x14d4017870e8033) (w 0x6e21f844b0c1e 0xb7400d86cd16d1 0x28fa00cc3950032 0x3b44128035051a))) (q (q (w 0x1fa439286d5017e 0x40e7804b0032 0x140400a80030b6e 0x1a9c5c980308033) (w 0x16745b4878d087e 0x2d0400dc2dd0b6e 0x12c39c870d0e76 0x259c0008003039e)) (q (w 0x6600a80190e1a 0x63c33d8baf098d 0x2084359823f082a 0x185430f840f16b2) (w 0x57410b889301da 0x1f143e4871b0e66 0x12c00c87b70f8e 0x214c0008003039e)))) (q (q (q (w 0x185454c874a8033 0x16dc2ce80ed0f1a 0x1cdc02587df05ba 0x73c00c814d0f82) (w 0x5600a80010006 0x209200cc0030241 0x3b4017803510c6 0x2b743d94027817e)) (q (w 0x442c809d0e2e 0x200ac0150032 0x5600a80298abe 0x5600a84cd0001) (w 0xaa017c4490989 0x77c42486b3083a 0x194441286150c3e 0x3b4449826b04de))) (q (q (w 0x99a015c0bf098e 0xc62d485890b1a 0xbc4378a2b0055 0xc0405280190002) (w 0x574437402b802a 0x16740d1402b8056 0x540158001005f 0x5600084cd0052)) (q (w 0xcc2ce8bf30f69 0xc04e87a1004a 0x400a89050032 0xef429c845e804b) (w 0xb3c00783e50d46 0x2c0ce8acd0472 0x1e843d487ab05ba 0x191440d878f01da)))))) (q (q (q (q (q (w 0x27413980bf148e 0x3451584750096 0x5400c8001004a 0x8e4418400f90de) (w 0x2bea012c5371092 0x1b6414885cb08b2 0x182c42486f7163a 0x85c2a1822b0c8a)) (q (w 0xc2015c5ad0a6e 0x241421580398252 0x5600780150002 0x28ac13980bf0055) (w 0x1ea44dc87b50186 0x4a404e87a30096 0xc0405280010006 0x2007c015001e))) (q (q (w 0x3c0144015813a 0x27400b87a4801f 0x241200bc1cf0096 0x239400d402993c2) (w 0x1e843d9886f01da 0x2400b80290f4a 0xc00081cf001e 0x1fb421c8030802f)) (q (w 0x28c437401b8096 0x2743d289b90f6a 0x3c00b81290036 0x5e000800d0002) (w 0x494034813b02bd 0xf4c2cb8ab08037 0x284a014c2cb064e 0x6a015c065026a)))) (q (q (q (w 0x2e241dc84a900ce 0x215455b84910876 0x4d40ab85890b1a 0xac253805d0066) (w 0x2f9c48784330072 0x400b89050c5e 0xb455c4017801e 0x85c07688e1003e)) (q (w 0x199a00dc449077e 0x1fd42b2817b068a 0x114c16e85370b5a 0x19c4375836d08b2) (w 0x2afc2e6401f8da2 0x1bac00f838d00be 0x114c16e85ad004a 0x1f7a00fc36d08b2))) (q (q (w 0x6a012c04b02ca 0x1a44357834105f6 0x1c0c30f860b1052 0x2a9c38286fd0dfe) (w 0x61c29b85ad0892 0x640008017004a 0x9604e87448037 0xae00c844b0002)) (q (w 0x19dc36b84fd0045 0x3b41f286930d2a 0xac00a87a105ba 0x5c00c801b0012) (w 0xbb4256401b8002 0x1b4014832316c6 0x4a402582cb00d6 0x1d1400e80208047))))) (q (q (q (q (w 0x12f200ecb2b0f56 0x742d783bd0b0e 0x1e9c10b84930a1a 0x6c5158023013a) (w 0x5c00485c10006 0x133400c8001001e 0x3400040038002 0xe4378003001b)) (q (w 0x1c242108399179d 0x7c16e87b501ea 0x2404e87ab0f42 0x423a8017024e) (w 0x28ac0078003085a 0xe437801901da 0x26e402580550f51 0x4001809d0252))) (q (q (w 0x30c0004003802e 0x2001c00d0006 0x3b400540098012 0x427080248017) (w 0x26004801905ba 0x2e72006c4c70e61 0x340398205070a 0xc00580610e12)) (q (w 0x402587a90032 0x23d4013400b8b6e 0xb7442b84390e62 0x166c1b88010801b) (w 0x4e407c81ed0aee 0x2a0c04088450aa2 0x1cc421c807304fa 0x34134800b017e)))) (q (q (q (w 0x1ed44db859d0b6e 0x543d287b30f52 0x2402580190206 0x2600080030602) (w 0x206c01b8bdf1519 0x9a4374400b8892 0x85c303822b0e62 0x2dc05f8b38801b)) (q (w 0x2c30a8645001a 0x16242c68a8b0f6a 0x1ecc3d48289005e 0x245f187a10f4a) (w 0xc00c85630096 0x2fb43a240098002 0xf543da8269016e 0x26e42c4858d0bae))) (q (q (w 0x24142d4842b013a 0xc08180190012 0x1c0c00940098002 0x1a5430a86450cb6) (w 0x238400586970d1e 0x112416e854301da 0x543d287a90f56 0x28ac00c85ad0096)) (q (w 0x1c3d2400b8002 0x158c2ee800b17c6 0x1e00480010006 0x1d14225815b0069) (w 0x217c09b81888017 0x63c305870900ea 0x16c0308ae9031a 0x205c40a88e30d2e))))))) (q (q (q (w 0x2c05d87450896 0x1e943d487ab05ba 0x640258a2b002a 0x2400080030206) (w 0x1e8451187b48017 0x4003800b17c6 0x1d12003c0030ac6 0x179a005c2dd09c2)) (q (w 0x117414b8a310caa 0x21d446e85350e8a 0x2c3d083af000a 0x26e42c687b50b5a) (w 0x1c00a87a90b52 0x6402580090b82 0x21bc00080030206 0x1e43d885830003))) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h122 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2513485 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4166 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1216,(R u101 Z2304 101),Z3327⟩,⟨Z284,Z1540,(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨(R (R Z563 u79 79) u91 91),Z1818,(R u37 (R u21 Z2720 21) 37),Z3884⟩,⟨Z903,(R u101 Z2000 101),(R u57 Z2926 57),(R Z4030 u20 20)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2358,Z3445⟩,⟨Z404,(R u92 Z1633 92),(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨(R (R Z665 u69 69) u79 79),Z1867,Z2794,Z3933⟩,⟨Z1027,Z2045,(R u121 Z3028 121),(R Z4067 u32 32)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2383,Z3546⟩,⟨Z473,Z1728,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨Z722,(R u37 Z1908 37),Z2823,(R (R Z3963 u20 20) u79 79)⟩,⟨(R u21 Z1081 21),(R Z2086 u42 42),Z3158,Z4105⟩⟩,⟨⟨Z159,(R u21 Z1467 21),Z2409,Z3610⟩,⟨Z516,Z1782,Z2681,Z3837⟩,⟨Z795,(R u37 Z1961 37),Z2858,Z3992⟩,⟨(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1221,Z2325,Z3337⟩,⟨Z300,Z1546,(R (R Z2482 u108 108) u128 128),Z3680⟩,⟨(R Z586 u28 28),(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101),(R Z3903 u32 32)⟩,⟨Z929,Z2017,(R u121 Z2935 121),(R Z4035 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1310 u28 28) u58 58),(R u106 Z2366 106),Z3467⟩,⟨(R u65 Z437 65),Z1646,Z2586,Z3759⟩,⟨Z676,(R u37 Z1879 37),Z2798,Z3939⟩,⟨Z1038,Z2051,(R (R (R Z3099 u108 108) u122 122) u128 128),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1435 92),Z2388,Z3566⟩,⟨(R u106 Z492 106),Z1750,Z2642,Z3792⟩,⟨Z746,Z1931,Z2837,(R Z3971 u79 79)⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64),Z4110⟩⟩,⟨⟨Z174,Z1500,Z2416,Z3639⟩,⟨(R u27 Z520 27),Z1796,Z2685,Z3868⟩,⟨Z820,(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64),(R Z4012 u60 60)⟩,⟨(R u85 Z1156 85),(R Z2217 u108 108),(R Z3258 u128 128),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1226,Z2339,Z3395⟩,⟨Z333,(R u27 Z1566 27),(R (R Z2487 u108 108) u128 128),Z3719⟩,⟨(R (R Z591 u28 28) u44 44),Z1845,Z2766,Z3921⟩,⟨(R u27 Z956 27),Z2026,(R u121 Z2939 121),Z4041⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1317 92),Z2370,Z3505⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3763⟩,⟨Z697,(R u101 Z1891 101),Z2803,(R Z3946 u32 32)⟩,⟨(R u85 Z1060 85),Z2055,(R u57 Z3112 57),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1439 92),Z2392,Z3572⟩,⟨(R u106 Z501 106),(R u106 Z1755 106),Z2646,Z3826⟩,⟨Z777,(R u101 Z1935 101),Z2841,(R Z3977 u79 79)⟩,⟨(R u85 Z1111 85),(R u106 Z2161 106),(R (R Z3184 u58 58) u64 64),Z4124⟩⟩,⟨⟨Z180,Z1518,(R Z2432 u79 79),Z3652⟩,⟨(R u27 Z528 27),Z1800,Z2689,Z3876⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R Z2907 u128 128),(R Z4021 u20 20)⟩,⟨(R u85 Z1170 85),(R Z2221 u108 108),(R Z3262 u128 128),Z4154⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),Z2349,Z3434⟩,⟨Z378,(R Z1577 u32 32),Z2541,Z3735⟩,⟨Z622,Z1856,Z2771,Z3927⟩,⟨Z972,Z2030,(R u121 Z2944 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z88,(R u27 Z1358 27),(R u106 Z2374 106),Z3522⟩,⟨Z460,(R u101 (R u65 Z1703 65) 101),Z2613,Z3778⟩,⟨Z715,(R u101 Z1898 101),Z2812,Z3954⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2060,(R u121 Z3137 121),Z4090⟩⟩,⟨⟨Z139,(R u92 (R Z1443 u91 91) 92),Z2399,Z3578⟩,⟨Z506,Z1770,Z2677,Z3830⟩,⟨Z782,(R u101 Z1940 101),Z2851,(R Z3982 u20 20)⟩,⟨(R u21 Z1130 21),(R (R u106 Z2168 106) u122 122),(R Z3209 u122 122),Z4131⟩⟩,⟨⟨Z187,Z1530,Z2439,Z3658⟩,⟨Z542,Z1811,Z2693,Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),(R Z2911 u128 128),(R Z4026 u20 20)⟩,⟨(R (R Z1204 u20 20) u32 32),(R u37 Z2284 37),Z3321,(R Z4162 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1217,(R u101 Z2310 101),Z3328⟩,⟨Z287,Z1541,(R Z2459 u64 64),Z3668⟩,⟨Z565,Z1822,(R u101 (R u85 Z2736 85) 101),Z3885⟩,⟨(R Z906 u20 20),Z2009,(R u57 Z2927 57),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1282 u91 91),Z2359,Z3446⟩,⟨Z405,Z1635,(R Z2566 u58 58),Z3753⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1868 u108 108),Z2795,Z3935⟩,⟨(R u92 Z1029 92),Z2046,(R u121 Z3036 121),(R Z4069 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1431 92),Z2385,Z3550⟩,⟨Z476,(R Z1734 u42 42),Z2626,Z3787⟩,⟨Z723,(R u37 Z1910 37),Z2824,(R Z3964 u79 79)⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2093 106) 121),Z3166,Z4106⟩⟩,⟨⟨(R Z164 u20 20),(R u85 Z1475 85),Z2411,Z3620⟩,⟨Z517,Z1785,Z2682,Z3854⟩,⟨Z817,(R u37 Z1969 37),Z2859,Z4004⟩,⟨(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1222,Z2329,Z3339⟩,⟨Z305,Z1547,(R (R Z2484 u108 108) u128 128),Z3703⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),Z2753,(R Z3915 u60 60)⟩,⟨Z930,Z2019,(R u121 Z2936 121),Z4036⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1311 u28 28) u58 58),(R u106 Z2367 106),Z3495⟩,⟨(R u65 Z440 65),(R Z1656 u128 128),(R Z2588 u122 122),Z3760⟩,⟨Z681,(R u37 (R Z1888 u5 5) 37),Z2799,(R Z3940 u79 79)⟩,⟨(R u21 Z1046 21),Z2052,Z3105,(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1436 92),Z2389,Z3568⟩,⟨(R u106 Z495 106),(R u106 Z1752 106),Z2643,Z3821⟩,⟨Z747,(R u101 Z1932 101),Z2838,(R Z3972 u79 79)⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64),(R Z4111 u60 60)⟩⟩,⟨⟨Z176,Z1506,Z2420,Z3641⟩,⟨Z521,Z1797,Z2686,Z3873⟩,⟨Z822,(R u37 Z1974 37),(R (R Z2885 u52 52) u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1159 85),(R Z2218 u108 108),(R Z3259 u128 128),(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2343,Z3417⟩,⟨Z336,(R u27 Z1570 27),(R u57 Z2490 57),Z3721⟩,⟨Z618,Z1847,Z2767,(R Z3922 u20 20)⟩,⟨(R Z959 u20 20),Z2027,(R u121 Z2940 121),Z4042⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1325 92),Z2371,Z3517⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3764⟩,⟨Z698,(R u101 Z1892 101),Z2804,Z3949⟩,⟨(R u85 Z1062 85),Z2056,(R u57 Z3117 57),(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1440 92),Z2394,Z3574⟩,⟨(R u106 Z503 106),(R u106 Z1758 106),Z2674,Z3827⟩,⟨Z778,(R u101 Z1936 101),Z2842,(R (R Z3978 u60 60) u79 79)⟩,⟨(R u85 Z1112 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3205 u122 122) u128 128),Z4125⟩⟩,⟨⟨Z182,Z1519,(R Z2434 u79 79),Z3653⟩,⟨Z530,Z1801,Z2690,Z3877⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z2908,(R Z4022 u20 20)⟩,⟨Z1180,Z2222,Z3317,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 (R u27 Z1248 27) 57),(R Z2351 u42 42),Z3436⟩,⟨Z400,Z1583,Z2560,Z3742⟩,⟨(R Z643 u5 5),Z1860,Z2790,Z3928⟩,⟨(R Z983 u91 91),Z2031,(R (R u121 Z2945 121) u122 122),Z4049⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2375,Z3524⟩,⟨Z462,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨Z718,(R u101 (R Z1904 u69 69) 101),Z2813,Z3957⟩,⟨Z1076,Z2064,(R u121 Z3138 121),(R Z4097 u60 60)⟩⟩,⟨⟨Z141,Z1447,Z2400,Z3579⟩,⟨Z512,Z1771,Z2678,Z3832⟩,⟨Z784,(R u101 Z1941 101),Z2852,Z3984⟩,⟨(R u21 Z1131 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3210 u122 122) u128 128),Z4132⟩⟩,⟨⟨Z188,Z1533,Z2450,Z3661⟩,⟨Z547,Z1813,Z2696,Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),(R u57 Z2923 57),(R Z4027 u20 20)⟩,⟨Z1213,(R u37 Z2287 37),Z3322,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1218,(R u101 Z2311 101),Z3331⟩,⟨Z288,Z1542,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z567,Z1831,(R u101 (R u85 Z2742 85) 101),Z3886⟩,⟨Z922,Z2011,(R u57 Z2928 57),(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),Z1288,(R u106 Z2361 106),Z3456⟩,⟨(R u1 Z415 1),(R u92 Z1638 92),(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1869 u108 108),Z2796,Z3936⟩,⟨(R u92 Z1032 92),Z2048,(R u121 Z3037 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1432 92),Z2386,Z3563⟩,⟨(R Z484 u42 42),(R Z1737 u42 42),Z2630,Z3789⟩,⟨Z744,(R u37 Z1911 37),Z2829,(R (R Z3966 u32 32) u79 79)⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3168,Z4107⟩⟩,⟨⟨Z172,(R u85 Z1481 85),Z2413,Z3632⟩,⟨(R u27 Z518 27),Z1787,Z2683,Z3861⟩,⟨Z818,(R u37 Z1970 37),(R (R Z2880 u52 52) u64 64),Z4008⟩,⟨(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1223,Z2332,Z3341⟩,⟨Z308,Z1553,(R Z2485 u128 128),Z3716⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1843 u44 44) u52 52),Z2764,Z3918⟩,⟨Z936,Z2023,(R u121 Z2937 121),Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),(R u106 Z2368 106),Z3500⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3761⟩,⟨Z684,(R u101 Z1889 101),Z2800,(R Z3943 u20 20)⟩,⟨(R u21 Z1050 21),Z2053,(R u57 Z3106 57),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1437 92),Z2390,Z3569⟩,⟨(R u106 Z498 106),(R u106 Z1753 106),Z2644,Z3823⟩,⟨Z749,(R u101 Z1933 101),Z2839,(R Z3973 u79 79)⟩,⟨(R u85 Z1109 85),(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64),Z4112⟩⟩,⟨⟨Z177,Z1507,Z2425,Z3644⟩,⟨(R u27 Z522 27),Z1798,Z2687,Z3874⟩,⟨Z823,Z1983,Z2888,(R (R Z4019 u20 20) u32 32)⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),(R Z3260 u128 128),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1228,Z2344,Z3432⟩,⟨(R (R Z352 u69 69) u79 79),(R u27 Z1571 27),(R u121 Z2516 121),Z3722⟩,⟨Z619,Z1848,Z2768,Z3923⟩,⟨Z968,Z2028,(R u121 Z2941 121),Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1328 92),(R u106 Z2372 106),Z3519⟩,⟨Z455,(R u101 (R u65 Z1692 65) 101),Z2594,Z3775⟩,⟨Z709,(R u101 Z1894 101),Z2806,Z3951⟩,⟨(R u85 Z1066 85),Z2057,(R u57 Z3118 57),(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R Z1441 u91 91) 92),Z2395,Z3575⟩,⟨(R u106 Z504 106),Z1761,Z2675,Z3828⟩,⟨Z779,(R u101 Z1937 101),Z2849,(R Z3980 u79 79)⟩,⟨Z1128,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3206 u122 122) u128 128),Z4129⟩⟩,⟨⟨Z183,(R Z1524 u32 32),Z2435,Z3654⟩,⟨(R u27 Z531 27),Z1808,Z2691,Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1988 101),(R Z2909 u128 128),(R Z4024 u20 20)⟩,⟨Z1182,(R u37 Z2278 37),Z3318,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1251 27) 57),(R Z2354 u42 42),Z3437⟩,⟨Z401,Z1588,(R (R Z2562 u52 52) u58 58),Z3746⟩,⟨(R Z644 u5 5),(R Z1865 u108 108),Z2791,Z3930⟩,⟨(R Z984 u91 91),Z2042,(R u121 Z3026 121),(R Z4065 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2379,Z3525⟩,⟨Z470,Z1712,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z720,Z1905,Z2814,(R Z3958 u60 60)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),(R u121 Z3143 121),(R Z4098 u60 60)⟩⟩,⟨⟨Z150,(R u21 Z1449 21),Z2401,Z3602⟩,⟨Z513,Z1773,Z2679,Z3833⟩,⟨Z790,Z1958,Z2855,(R Z3987 u32 32)⟩,⟨(R u21 Z1133 21),Z2170,Z3211,Z4133⟩⟩,⟨⟨Z261,Z1536,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R (R Z559 u79 79) u91 91),Z1814,(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨Z883,(R u101 Z1998 101),(R u57 Z2924 57),(R Z4028 u20 20)⟩,⟨Z1214,(R u37 Z2296 37),Z3323,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1219,(R u101 Z2317 101),Z3333⟩,⟨(R Z298 u69 69),Z1544,(R (R Z2461 u44 44) u64 64),Z3672⟩,⟨Z576,(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),(R Z3900 u20 20)⟩,⟨Z925,Z2016,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4033 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),Z1305,(R u106 Z2362 106),Z3465⟩,⟨(R u65 Z434 65),(R u92 Z1644 92),Z2579,Z3758⟩,⟨Z671,(R Z1870 u108 108),Z2797,(R Z3937 u60 60)⟩,⟨(R u92 Z1035 92),Z2049,(R u121 Z3039 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1433 92),Z2387,Z3564⟩,⟨(R u106 Z489 106),(R u106 Z1749 106),Z2641,Z3791⟩,⟨Z745,(R u37 Z1913 37),Z2832,(R Z3969 u79 79)⟩,⟨(R u85 Z1105 85),(R u121 (R u106 Z2100 106) 121),Z3178,Z4108⟩⟩,⟨⟨Z173,(R u85 Z1490 85),Z2414,Z3635⟩,⟨Z519,Z1788,Z2684,Z3866⟩,⟨Z819,(R u37 Z1971 37),(R (R Z2881 u52 52) u64 64),(R Z4011 u60 60)⟩,⟨(R u21 Z1145 21),Z2215,(R Z3237 u59 59),(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1225,Z2333,Z3351⟩,⟨Z332,(R u27 Z1565 27),(R (R Z2486 u108 108) u128 128),Z3718⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1844 u44 44) u52 52),Z2765,(R Z3919 u79 79)⟩,⟨(R u27 Z954 27),Z2025,(R u121 Z2938 121),Z4038⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1314 u28 28) u58 58),Z2369,Z3501⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3762⟩,⟨Z694,(R u101 Z1890 101),Z2802,Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2054,(R u57 Z3111 57),(R Z4075 u32 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u92 Z1438 92),Z2391,Z3570⟩,⟨(R u106 Z500 106),Z1754,Z2645,Z3825⟩,⟨Z750,(R u101 Z1934 101),Z2840,(R Z3974 u79 79)⟩,⟨(R u85 Z1110 85),(R u106 Z2148 106),(R Z3183 u58 58),Z4113⟩⟩,⟨⟨Z179,Z1517,(R Z2430 u79 79),Z3645⟩,⟨Z525,Z1799,Z2688,Z3875⟩,⟨(R Z824 u79 79),(R u101 Z1985 101),(R Z2906 u128 128),(R Z4020 u20 20)⟩,⟨(R u85 Z1169 85),(R Z2220 u108 108),(R Z3261 u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1239 27) 57),Z2345,Z3433⟩,⟨Z353,(R u27 Z1572 27),Z2537,Z3724⟩,⟨Z621,Z1851,Z2770,(R Z3925 u32 32)⟩,⟨Z969,Z2029,(R u121 Z2942 121),Z4046⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R u106 Z2373 106),Z3521⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),Z2607,Z3776⟩,⟨Z710,(R u101 Z1895 101),Z2811,Z3952⟩,⟨(R u85 Z1069 85),Z2058,(R u121 Z3132 121),Z4079⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R Z1442 u91 91) 92),Z2398,Z3577⟩,⟨(R u106 Z505 106),Z1765,Z2676,Z3829⟩,⟨Z781,(R u101 Z1939 101),Z2850,(R Z3981 u20 20)⟩,⟨Z1129,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3207 u122 122) u128 128),(R Z4130 u60 60)⟩⟩,⟨⟨Z186,Z1529,Z2437,Z3656⟩,⟨(R u27 Z532 27),Z1809,Z2692,Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R Z2910 u128 128),(R Z4025 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u37 Z2281 37),Z3319,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u106 Z2356 106),Z3439⟩,⟨Z403,(R (R Z1600 u79 79) u91 91),(R (R Z2563 u52 52) u58 58),Z3749⟩,⟨Z651,(R Z1866 u108 108),Z2793,Z3931⟩,⟨(R u92 Z1024 92),Z2043,(R u121 Z3027 121),(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2382,Z3545⟩,⟨Z471,Z1724,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z721,(R u37 Z1907 37),Z2815,Z3960⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R u121 Z3144 121),Z4104⟩⟩,⟨⟨Z156,(R u21 Z1452 21),Z2406,Z3608⟩,⟨(R u27 Z515 27),Z1774,Z2680,Z3835⟩,⟨Z792,(R u37 Z1959 37),Z2856,(R Z3988 u32 32)⟩,⟨(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z4134⟩⟩,⟨⟨Z262,Z1539,(R Z2457 u44 44),Z3665⟩,⟨(R (R Z561 u79 79) u91 91),Z1817,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z901,(R u101 Z1999 101),(R u57 Z2925 57),(R Z4029 u20 20)⟩,⟨Z1215,Z2299,Z3325,(R Z4165 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
