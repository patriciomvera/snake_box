import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2743053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 123705863905425) (lf 9445602264933327044768) (lf 128108474212521)) (node (node (lf 84122371432583) (lf 2031651) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 5436448837) (lf 1007715)) (node (node (lf 29138736029701) (lf 138554572243056) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 123709085556881) (lf 3326211)) (node (lf 51129505521685) (lf 68723570860061) (lf 139103053652125) (lf 3277117))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 88255274414891845003001860) (lf 13490495621) (lf 1941613)) (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 14832738445) (lf 8389615675)) (node (lf 12147990677) (lf 1387141674136125460) (lf 14765555860) (lf 3178773)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 17114587343) (lf 3375433))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 3154452519) (lf 963883583378350274) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 13893165199) (lf 141304358887615)) (node (lf 14429642887) (lf 170427658059798) (lf 6376087635) (lf 3178789)) (node (lf 999903581619568790) (lf 9298010295745849426076) (lf 1153045214564942032) (lf 3408215))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 8560226109437932765320) (lf 1144045712696787118)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 62127843418129) (lf 141304224686273)) (node (lf 828750302635278484) (lf 1116998273120665752) (lf 12839492372788972978204) (lf 3326251)) (node (lf 10805813393) (lf 1441187619047702576) (lf 130307497435301) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 680003) (lf 136904835670185)) (node (node (lf 110511187370119) (lf 98967321215016) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 7315497029) (lf 811059)) (node (node (lf 86321931657363) (lf 17047715964) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 132505178546321) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 15369543813) (lf 68727060930637)) (node (node (lf 24740957888517) (lf 12885778496) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 5436465223) (lf 1711436586065690716)) (node (lf 1677910035) (lf 103916265447589) (lf 47834326425623) (lf 3375385)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 53332689952801) (lf 3490121))) (node (node (node (lf 4764803079) (lf 16644177936) (lf 4764803079) (lf 4764803079)) (lf 385063) (lf 40136939708425) (lf 9298226494919463764140)) (node (node (lf 11745222791) (lf 123158724870216) (lf 11745222791) (lf 11745222791)) (lf 35737416622121) (lf 8781650092566125265038) (lf 141304359002337)) (node (lf 10330320810210796666888) (lf 106115288703129) (lf 14832853147) (lf 3326245)) (node (lf 1318945) (lf 4362592303) (lf 1153045214564843680) (lf 3359067))) (node (node (node (lf 22541666164743) (lf 109961632350236) (lf 22541666164743) (lf 22541666164743)) (lf 128104447385737) (lf 647245) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 62128917192721) (lf 141303956119745)) (node (lf 1269787) (lf 8254873627) (lf 16980353243) (lf 3375413)) (node (lf 12953329817) (lf 106115691421881) (lf 129757741613220) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 55530505183301) (lf 1117020815994978472)) (node (node (lf 110510650499205) (lf 16644374568) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 14027432133) (lf 2040023)) (node (lf 12147925139) (lf 483379) (lf 8855446076609906966672) (lf 3211529)) (node (lf 86322065875085) (lf 68723570810925) (lf 140202833862875) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 5302198343) (lf 68726792233005)) (node (node (lf 112709673787525) (lf 17047224384) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 7449731143) (lf 1711436585126035516)) (node (lf 5838675991) (lf 103366442524836) (lf 1540278906820018198) (lf 3490073)) (node (lf 12819112079) (lf 103915996946589) (lf 12986944728738600452128) (lf 3244363))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 95668720124038) (lf 1477224663142154248) (lf 13503521126143666798638)) (node (node (lf 44533509398537) (lf 16644636744) (lf 44533509398537) (lf 44533509398537)) (lf 62125695688721) (lf 62128917192783) (lf 141304358969537)) (node (lf 1261025489527685128) (lf 136901614280857) (lf 68725987057755) (lf 3457321)) (node (lf 35736342732817) (lf 12953575599) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 10469859356) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123428) (lf 1679555) (lf 141303419347121)) (node (node (lf 10403111059) (lf 17047519332) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 114912858284177) (lf 9482761497348356702400)) (node (lf 10537361555) (lf 12819325083) (lf 16980386013) (lf 3506485)) (node (lf 15101075617) (lf 106115557105825) (lf 196819158614054) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 11953940561512599404548) (lf 876643)) (node (node (lf 92919001391241) (lf 109963242962996) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 14832738501) (lf 16712016057)) (node (lf 99516071190661) (lf 29140480991253) (lf 14832672917) (lf 3293455)) (node (lf 103914654638229) (lf 106115557187765) (lf 140202833862863) (lf 3178821))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 5839052807) (lf 132507057823949)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 16040730831) (lf 140754468700348)) (node (lf 10268893319) (lf 846777897163456660) (lf 1794139) (lf 3391773)) (node (lf 12819030159) (lf 7084401006900703232156) (lf 141302345490653) (lf 3391821))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 1333091880732508196) (lf 128106595131529) (lf 140203773255855)) (node (node (lf 114910844559501) (lf 14362173526) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446957) (lf 62127843418185) (lf 141304224751857)) (node (lf 101715631349909) (lf 136901614182553) (lf 53332555702301) (lf 3195179)) (node (lf 53328528744465) (lf 17114325167) (lf 13134568224772871192612) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 1597603) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034107016) (lf 1925327) (lf 9445818464107210014896)) (node (node (lf 29138736029715) (lf 16912449643) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 123709085556937) (lf 3227907)) (node (lf 14698111123) (lf 35738222026781) (lf 139103322218653) (lf 3473719)) (node (lf 106113677893777) (lf 7121298999747529801888) (lf 132506789388489) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 9445602263833815416992) (lf 136905372803273)) (node (node (lf 92918464454791) (lf 2031779) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 6241787981) (lf 1007699)) (node (node (lf 29139004465157) (lf 17047617648) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607913) (lf 132505178579089) (lf 3350935)) (node (lf 51129237020685) (lf 35738221977645) (lf 9298167940976811278492) (lf 3211583))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 88255274414894044026257412) (lf 125907571875973) (lf 68727060930661)) (node (node (lf 7379454313395251101828) (lf 117660629778496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218125) (lf 15906480269) (lf 8255135803)) (node (lf 12147925125) (lf 1387137825643986964) (lf 14765555860) (lf 3227925)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 1843297) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 125353990062096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751782919) (lf 963880284776317062) (lf 139104127590573)) (node (node (lf 113809185431687) (lf 2080835) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 16040845519) (lf 1153061708313116862)) (node (lf 963853893275631750) (lf 170428463366166) (lf 8255135771) (lf 3195173)) (node (lf 999903581619568782) (lf 9298023808193998979228) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 13745036271623) (lf 17046896664) (lf 13745036271623) (lf 13745036271623)) (lf 101716705222823) (lf 1044945627757707400) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 16644833376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91880723694654925561987088) (lf 62128917192777) (lf 141304224555201)) (node (lf 828746454143238280) (lf 4228358203) (lf 15101305051) (lf 3391789)) (node (lf 12953329821) (lf 1441187619047702560) (lf 129757943210180) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 1614019) (lf 1117024664621449416)) (node (node (lf 110512261111943) (lf 105564391079976) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 7315628109) (lf 679987)) (node (lf 10268876947) (lf 434227) (lf 132506252353681) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 68723839311917) (lf 1576312652513886286) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 8412634141899923931268) (lf 68727060930605)) (node (node (lf 9887797121270329483268) (lf 131954281152576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 6376005711) (lf 1711436586065690684)) (node (lf 47830433718291) (lf 103916265447573) (lf 52232641372183) (lf 3408153)) (node (lf 12819112091) (lf 106115557073053) (lf 53332555735073) (lf 3539273))) (node (node (node (lf 2617434119) (lf 17046831120) (lf 2617434119) (lf 2617434119)) (lf 319495) (lf 1477224663142154308) (lf 1957999)) (node (node (lf 13892706439) (lf 125357748158536) (lf 13892706439) (lf 13892706439)) (lf 62125695688745) (lf 1712209) (lf 141304359002305)) (node (lf 10330320810210796666888) (lf 136902151184565) (lf 14967070875) (lf 3375401)) (node (lf 18143888220177) (lf 1432179870104240174) (lf 1153045214430625952) (lf 3178845))) (node (node (node (lf 40133852209159) (lf 117658213859356) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222793) (lf 745549) (lf 1657386792661942320)) (node (node (lf 82814444134824463330082835) (lf 131956697071716) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 141303419248833)) (node (lf 1270064574820999186) (lf 94905178124558541550665754) (lf 14832853149) (lf 3391797)) (node (lf 15100813465) (lf 106115691389089) (lf 1062977070777794724) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 42336097181701) (lf 1117024664621220008)) (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 14832771277) (lf 2089175)) (node (lf 86321931657349) (lf 417811) (lf 6107619411) (lf 3227913)) (node (lf 121506572230805) (lf 68723570810909) (lf 15101321435) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 5839069255) (lf 110016382146554406048989228)) (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 7449862223) (lf 141304224522429)) (node (lf 5838659603) (lf 103366442524820) (lf 1540282755446259734) (lf 3522841)) (node (lf 10403111055) (lf 139100905971885) (lf 1585320401457250336) (lf 3260747))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1477224663142137864) (lf 140203907735759)) (node (node (lf 82209907429036952849072140) (lf 138551887888456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 53331750412305) (lf 141304358904033)) (node (lf 1261025489527668744) (lf 106115288604825) (lf 53332555816989) (lf 3506473)) (node (lf 53328528777233) (lf 140200686117039) (lf 1603340847750594628) (lf 3244383))) (node (node (node (lf 40134925950981) (lf 16644276252) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 1794253) (lf 141303419314353)) (node (node (lf 84672462880915) (lf 16107044971) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849681) (lf 132506252353743) (lf 3162371)) (node (lf 12550643867) (lf 104466222637210) (lf 15101304989) (lf 3522869)) (node (lf 88521223381137) (lf 141300197728433) (lf 196819963920422) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 13758963909) (lf 1007723)) (node (node (lf 110511187435657) (lf 12080472116) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 15906480325) (lf 141303956185273)) (node (lf 10268876933) (lf 33538661720085) (lf 1802436) (lf 3457297)) (node (lf 103914386137229) (lf 106115557187741) (lf 15101321423) (lf 3227973))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 118211393167559) (lf 132507057823917)) (node (node (lf 918828892453707908) (lf 16107044931) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 14027448463) (lf 139104060407996)) (node (lf 14429659287) (lf 4228177943) (lf 6376104027) (lf 3440925)) (node (lf 14966513807) (lf 9298023808194401697964) (lf 141302345490641) (lf 3178833))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 1333088032240467976) (lf 128107132035209) (lf 1144046262788374734)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 44535388905489) (lf 141304224751841)) (node (lf 101715094446217) (lf 864792845361676440) (lf 68725987057693) (lf 3244331)) (node (lf 53330676293657) (lf 1581121) (lf 130307766132933) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 13423108168) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 2080875) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 132505178579145) (lf 3252619)) (node (lf 14698373275) (lf 68723839311931) (lf 16980353229) (lf 3506487)) (node (lf 123705863938193) (lf 9445602264933595545776) (lf 132506789388457) (lf 3506535))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 123708011454609) (lf 565315) (lf 136905372803241)) (node (node (lf 110510650499207) (lf 2080803) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 7315529805) (lf 1007667)) (node (node (lf 10182728842672787832836) (lf 16913465468) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030800529) (lf 132506252353737) (lf 3416479)) (node (lf 51131384569877) (lf 35738221977629) (lf 1826911) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 15369609413) (lf 62129722662989)) (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 2072701)) (node (lf 6641530511650192507012) (lf 11363464594523139899412) (lf 1761367) (lf 3277077)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 53332690051153) (lf 3424585))) (node (node (node (lf 1105927) (lf 9664552976) (lf 1105927) (lf 1105927)) (lf 335911) (lf 963883583311200390) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 2080963) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 14966972559) (lf 141304359002361)) (node (lf 1253401) (lf 1396149972701069334) (lf 104576584825608357357961242) (lf 3227941)) (node (lf 999903581619536014) (lf 1564735) (lf 1153045214564941984) (lf 3490135))) (node (node (node (lf 22541129293831) (lf 98966515908636) (lf 22541129293831) (lf 22541129293831)) (lf 97318121808009) (lf 1044949476249747592) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 17047486560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 53331750363153) (lf 141303956250849)) (node (lf 828750302635278472) (lf 4094124083) (lf 139103322218715) (lf 3178801)) (node (lf 15100813469) (lf 1441187619047604256) (lf 129757943210148) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 1630403) (lf 1117024664621449384)) (node (node (lf 84122371432581) (lf 109962437656616) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 6241755149) (lf 1666398938913718322)) (node (lf 99516339626131) (lf 3959857203) (lf 8855446076609906966728) (lf 3383707)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 1576312102422495310) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 1630279) (lf 68726792429645)) (node (node (lf 86321394720901) (lf 16644571200) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 7449747535) (lf 1711436586065559612)) (node (lf 1677910023) (lf 101716973625493) (lf 1540282755446358086) (lf 3424537)) (node (lf 10805764239) (lf 139101174472877) (lf 1585320401457348688) (lf 3162443))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 12101424440460528091144) (lf 7584211023)) (node (node (lf 13892968591) (lf 13422649416) (lf 13892968591) (lf 13892968591)) (lf 35737416622097) (lf 53331750412361) (lf 141304358969585)) (node (lf 1261025489527685140) (lf 101716973658265) (lf 122060556427418) (lf 3408169)) (node (lf 35736342732825) (lf 12953575611) (lf 827491) (lf 3277149))) (node (node (node (lf 40134925950983) (lf 123155772080156) (lf 40134925950983) (lf 40134925950983)) (lf 128105521225897) (lf 12175328519692063703106) (lf 1657386792527724592)) (node (node (lf 10134659219) (lf 16644866148) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 123709085573321) (lf 9482770506747171700928)) (node (lf 1270064576834273307) (lf 12819341499) (lf 139103053766813) (lf 3424565)) (node (lf 12953329809) (lf 141300197744817) (lf 196819964149830) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 55530236715013) (lf 893035)) (node (node (lf 110511187370117) (lf 17047027752) (lf 110511187370117) (lf 110511187370117)) (lf 11879686285) (lf 15906513101) (lf 17249018089)) (node (lf 99516339658901) (lf 1482805) (lf 5839151123) (lf 3326217)) (node (lf 103914386186381) (lf 68723570745373) (lf 123710025162959) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 47833655336967) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 14027448519) (lf 140754468831452)) (node (lf 5838659591) (lf 101167217803412) (lf 12617996332616565440534) (lf 3244315)) (node (lf 12819062935) (lf 139100905971869) (lf 1585320401323032608) (lf 3293515))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (lf 26940786663461) (lf 114912455614601) (lf 140203907735727)) (node (node (lf 82209907429036952849055752) (lf 17047289928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 62127843434513) (lf 141304358904001)) (node (lf 88520954929289) (lf 136902151184553) (lf 68725718605853) (lf 3522857)) (node (lf 53330676293661) (lf 17114341567) (lf 1603340847750594596) (lf 3293535))) (node (node (node (lf 22541666230281) (lf 17046929436) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 1695939) (lf 141303419117745)) (node (node (lf 1220629) (lf 2031723) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 123709085573265) (lf 3187075)) (node (lf 14698127515) (lf 1548349) (lf 139103322218701) (lf 3359031)) (node (lf 106113677893785) (lf 141300197728417) (lf 1612349146315407398) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 88253503491431971867082756) (lf 125907840344261) (lf 1941739)) (node (node (lf 110512261177481) (lf 16644472884) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 13758931085) (lf 140754200363192)) (node (lf 12147957909) (lf 11363464594523139899412) (lf 1802388) (lf 3391763)) (node (lf 121506572181645) (lf 139101174472891) (lf 17114603743) (lf 3293509))) (node (node (node (lf 11074183301) (lf 105562780467216) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 113812943986823) (lf 139104396091597)) (node (node (lf 1216014783430647814) (lf 2031683) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226791) (lf 14966972615) (lf 1153060608667254972)) (node (lf 118207768879239) (lf 170428463464486) (lf 6241869907) (lf 3490077)) (node (lf 855771900466610318) (lf 9298023808194401697948) (lf 141302345474257) (lf 3211601))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 1333091880732508168) (lf 1044949476249747652) (lf 1144046262788374702)) (node (node (lf 7674566190327676371080) (lf 16644751446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 62128917192781) (lf 141304224751809)) (node (lf 6789122479188201341064) (lf 1116998273120764072) (lf 68725718491165) (lf 3260715)) (node (lf 53330676293649) (lf 35738356260913) (lf 130307766132901) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 15302156388) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433773) (lf 1053962173398220994) (lf 9445818464106941382832)) (node (node (lf 15944596496389) (lf 2081003) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 114912724066449) (lf 3260675)) (node (lf 981886983818403986) (lf 33539064504349) (lf 14832738461) (lf 3522871)) (node (lf 123708011454621) (lf 9445602264933595545760) (lf 136904835899593) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 581699) (lf 132506789159081)) (node (node (lf 92919001325703) (lf 2080931) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6241755205) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 2081016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607889) (lf 123709085524113) (lf 3482023)) (node (lf 85835946946058649289785356) (lf 68723839311925) (lf 53332690034775) (lf 3309887))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 13758931077) (lf 62129722662957)) (node (node (lf 42333143965709) (lf 125357211287616) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 1695823) (lf 68726792364093)) (node (lf 1237015) (lf 1387141674136010772) (lf 52232641470535) (lf 3293461)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 53332690051105) (lf 3457353))) (node (node (node (lf 2617319431) (lf 131951059927056) (lf 2617319431) (lf 2617319431)) (lf 2751782919) (lf 1646665) (lf 9298240007368015970476)) (node (node (lf 13892722831) (lf 117661166649416) (lf 13892722831) (lf 13892722831)) (lf 1450033) (lf 16040714383) (lf 141304359002353)) (node (lf 18143619751945) (lf 106115288703145) (lf 14967087323) (lf 3309861)) (node (lf 999903581216882830) (lf 4362592315) (lf 9445746397716005126304) (lf 3539287))) (node (node (node (lf 40133315338247) (lf 105563585773596) (lf 40133315338247) (lf 40133315338247)) (lf 101716168319113) (lf 1044949476249731208) (lf 1657386792662171728)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 62127843385361) (lf 141303956250817)) (node (lf 828750302635262088) (lf 8254906427) (lf 123709890977949) (lf 3211569)) (node (lf 10805780625) (lf 1441187618913386528) (lf 127558718357668) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 1613893) (lf 1080992018976014504)) (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 2089209)) (node (lf 10537312403) (lf 3557187603) (lf 8855378520966094717072) (lf 3178761)) (node (lf 88521223397525) (lf 33538661785629) (lf 123710025195735) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (lf 125905424130181) (lf 47834058006599) (lf 68726792429613)) (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 6375989319) (lf 14020088513050138345532)) (node (lf 47830433718279) (lf 103915996881045) (lf 1540282755446358038) (lf 3473689)) (node (lf 12819112087) (lf 139101174472861) (lf 1585320401457348640) (lf 3195211))) (node (node (node (lf 10134560903) (lf 92369177608216) (lf 10134560903) (lf 10134560903)) (lf 95668787273890) (lf 1477220814650114056) (lf 7584210991)) (node (node (lf 26940249612297) (lf 131954818023496) (lf 26940249612297) (lf 26940249612297)) (lf 62126769446959) (lf 62127843434569) (lf 141304358969569)) (node (lf 1261021641035644936) (lf 136901614280873) (lf 1810525) (lf 3424553)) (node (lf 53328528777241) (lf 140200686117051) (lf 1876069) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 1695949) (lf 141303419347153)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 132505178595529) (lf 9482770506746634698944)) (node (lf 1270064576834265106) (lf 12685107355) (lf 15101305037) (lf 3473717)) (node (lf 15100813457) (lf 106115557171361) (lf 196819964149798) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 11953832472922519257092) (lf 909419)) (node (node (lf 110512261111941) (lf 105565196386356) (lf 110512261111941) (lf 110512261111941)) (lf 15906250925) (lf 14027432077) (lf 17249018041)) (node (lf 10537345173) (lf 33538661834773) (lf 6107586579) (lf 3326221)) (node (lf 121506572230797) (lf 95509714816837451367415836) (lf 15101321431) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 5839118407) (lf 139104396091621)) (node (node (lf 112711552868493) (lf 14362001475) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 14966989007) (lf 140754468831420)) (node (lf 10268893331) (lf 103366241058964) (lf 122060220711062) (lf 3293467)) (node (lf 14966546575) (lf 139100905906333) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 128106595147913) (lf 132507191861423)) (node (node (lf 114908697043081) (lf 125358687682646) (lf 114908697043081) (lf 114908697043081)) (lf 35737416605713) (lf 53331750395977) (lf 141304358772929)) (node (lf 101715094462601) (lf 136902151184537) (lf 68725987057741) (lf 3162411)) (node (lf 35736342700049) (lf 17114325179) (lf 1603336999258325028) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 12080930868) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123400) (lf 1794255) (lf 9445818464107210014928)) (node (node (lf 15944596496403) (lf 2031851) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 132505178595473) (lf 3195139)) (node (lf 12550627475) (lf 35738222026805) (lf 123709890863261) (lf 3408183)) (node (lf 123705863938201) (lf 141300197630113) (lf 136905372803301) (lf 3424615)))) (node (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (lf 88255274378863047984037892) (lf 15369576645) (lf 1958123)) (node (node (lf 110512261243017) (lf 17047126068) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 15906611405) (lf 8389615707)) (node (lf 10537312389) (lf 1387141674136125476) (lf 1605780) (lf 3490067)) (node (lf 121508719730829) (lf 103916399665309) (lf 17114587355) (lf 3342661))) (node (node (node (lf 13221666949) (lf 109960827043856) (lf 13221666949) (lf 13221666949)) (lf 3154452519) (lf 118210990497927) (lf 139104396091565)) (node (node (lf 9731956871) (lf 2031811) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 16040714439) (lf 17249067199)) (node (lf 14429642899) (lf 170428463464470) (lf 8255152219) (lf 3522845)) (node (lf 999887088542466190) (lf 9298023808194401632412) (lf 141302345375905) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 16644243480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732491784) (lf 936859236700815496) (lf 1080995317913600174)) (node (node (lf 7674638247921714299016) (lf 17047404630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 53331750395921) (lf 141304224686305)) (node (lf 720660063086346376) (lf 1116998273120764056) (lf 12839366271999406604316) (lf 3309867)) (node (lf 10805813401) (lf 35738356162593) (lf 128108474179749) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 1925283) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 1679437) (lf 9445818463007429755056)) (node (node (lf 29139004497941) (lf 16644964464) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 132506252353741) (lf 3293443)) (node (lf 1286173) (lf 68723570860085) (lf 16980353181) (lf 3359035)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 136904835899561) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14b2485c4330a59 0x1f72486c4370b12 0x682487c72d1046 0xa0a488c2990536) (w 0x172a1e7c3cf07a6 0x20b43f449138dae 0x14ca48ac80b0fd3 0x245e394870d0f7e)) (q (w 0x127405c491982a2 0x246e41b87be8173 0x1a241a0491d8f42 0x1c243fc877b0be2) (w 0x14cc3e187c50e0e 0x1dd2383c433048a 0x2486394891f906e 0x248e185814d067e))) (q (q (w 0x1f6c492c82d1055 0x16bc494c6a9124f 0x18dc01f842a9257 0x24b635a851b0a3a) (w 0x14bc497c91b0e51 0x24ce345852e9263 0x14da49ac30b067d 0x147a49bc5950876)) (q (w 0x202a49cc1230842 0x3fc190493b924a 0x24fe3458385127b 0x222e45683591115) (w 0xa0a4a0c1eb02c9 0x5921e6c3cd07a2 0x17342f643d183d2 0x25161a983d09287)))) (q (q (q (w 0x1f6c4a3c82d0e71 0x252e36586b89293 0x22b24a6c11d0a39 0x1cea4a7c8e303e2) (w 0xc740c6876d1046 0x20b43c6473b871e 0x222a39cc73912a3 0x180c481495386ae)) (q (w 0x255634e868f11aa 0x22be36886c5115d 0x22bc48486dd1161 0x255e4a9869c915f) (w 0x22424acc8270f5d 0x222e445895306a6 0x1f624a9c3a91295 0x2054346495b906e))) (q (q (w 0xd4444848158e1a 0x208c3b6434d869a 0x223c4a288a48edb 0x22b2447c16503d6) (w 0x22bc48289070d96 0x1fe440887c2928b 0x257e48f876892bb 0x178a4b0c6090d39)) (q (w 0x256c3df49638c02 0x1f824adc52d0f7f 0x25963c987e18fc6 0x25443b549678b66) (w 0x25ae349890692d3 0xda40b7496d91ba 0xd5442f43698a86 0x150e445884f10a6))))) (q (q (q (q (w 0x2272427c41b0a35 0xd361a6888906b2 0x25824b7c43f0a6d 0x15c42e04971869e) (w 0x25d636486b892e7 0x1e2a4bbc8371051 0x180c34e4979923e 0x219608e886492f7)) (q (w 0x148a4bec2f50505 0x77c0df497f8836 0x260e3ba833c9303 0xc724c2c5050b95) (w 0x1a4446f431d8616 0x20224c4c68f130f 0x22724c5c7f3106e 0x1c2439e498d823a))) (q (q (w 0x1cf608e889e8e13 0x16ca4c7c9150cd9 0x1f5c3da49918fb2 0x264e13d846d0ebe) (w 0xcca4cac691118d 0x44400d49978222 0x7a41ea84009333 0x9ec38187609337)) (q (w 0x267602e82748ec3 0x175a4cfc3d50389 0xed435c49a18d12 0x26960ef815e9347) (w 0x1472432c11710c9 0x20b43b549a78afe 0x220c45f801a9353 0x26ae3f18770917f)))) (q (q (q (w 0xf9a4d6c10f0a45 0xc0c13c49af92d2 0x82410582749363 0x26d60fb815e9367) (w 0x1f9c4dbc8370fe5 0x9ea4ddc5f11373 0x15c44ba475f8ebe 0x7ac2ce85c892eb)) (q (w 0x26fe2a485c4937b 0x19da4e0c5791345 0x16744cf49c38936 0x156c0c6499f83e2) (w 0x271e4bc83e2938b 0x1dd638687750681 0x20ba3b6c76d105d 0x1db435649c99046))) (q (q (w 0x266609189989397 0xc824e6c57d12fd 0x26c0af49cf92d2 0x274e0e985b093a3) (w 0x20aa4eac78b07c5 0x275e1f1895192a2 0x27663b5882d0e99 0x85416e831f04b2)) (q (w 0x2776089816693b7 0x277e3a788230f1d 0x179a4f0c9cf07cd 0x272c18f49e3883e) (w 0x279e1c9855b13cb 0x1f743d2c8230f49 0x20e24f5c45113d3 0x208437c49ed80f2)))))) (q (q (q (q (q (w 0x191a4f7c0070eb6 0x27c62f185e7053a 0x191c14b829d04f1 0x27d61d9828293e7) (w 0x20343a7c8230e9d 0x27e62a7852093ef 0x16b24fac3a113e9 0x18a42ab89299252)) (q (w 0x1c1441586ac93f7 0x27fe49386ac93fb 0xc2c18f4a018b6a 0x281641087b09407) (w 0x1532503c6810ba9 0x178a2b6c1750ada 0xc2c19e4a098c82 0xe8c1db82829417))) (q (q (w 0x283610a85d68747 0x20a2380c7030e01 0x1f8c3e247039236 0x962507c77b0f8b) (w 0x249c2da4a11842a 0x16bc4b283e29427 0x256e4ad85ae942b 0x1ab250bc37507fd)) (q (w 0x25a41f149d793ae 0x16d250dc3211433 0x27fc2d74a1d89c6 0x19f414b8676943f) (w 0x288e3df85ae9443 0x289633b8a210c91 0xe1c1f389510d55 0x28a65078340944f)))) (q (q (q (w 0x28ae098830b0a66 0x1ea2516c62b0d55 0x28be3a987a98fc6 0x1cca518c25d08a2) (w 0xeac1e647338e16 0x28ce0f184030802 0x1a51ac4e90b65 0x260a37cc6fb0df2)) (q (w 0x125432446fb8e1a 0x702386c6790cfa 0x1d40a8498382e6 0x1d563858754946f) (w 0x11323bec70b0ef9 0x114251cc5b513d2 0x28f603d8a3b89c6 0x1dca51fc173034d))) (q (q (w 0x27bc13d47738e16 0x2906271844a93df 0x174a3adc75b04f5 0x1ec42364a438d02) (w 0x29161cc82828f63 0xec61d8839f0505 0x203a523c9510d61 0x29263ef880f9022)) (q (w 0x2402525c5b50cda 0x240a480c6c50d9a 0x240648089090db2 0x29362cf81750a99) (w 0x293e3b5882d0e55 0x2842528c7e90f45 0x1fa43a64a5385ba 0x19b4385881294ab))))) (q (q (q (q (w 0xa64199470b8f2a 0x1e9e40887a694af 0x296e0a98a598e5e 0x20fa0dbc1b701b5) (w 0x6a252ec4e309d2 0x296c51d4a5f815a 0x243c2da4a5b80f6 0x2486490815094c3)) (q (w 0x1bce37a86f3000d 0x1d4237ac78d07cd 0x298e39787519022 0x14c2532c1cf0b5d) (w 0x4b40a84a679452 0x29ae0f683f894d3 0x1e3c396c8230e59 0x50a537c14d14db))) (q (q (w 0xc2c1a04a7182e2 0x3d42a7851c94e7 0x29de0f081a894eb 0x29e6382876b0641) (w 0x14c253dc4290bcd 0x29b40a84a7d8d16 0x85412d4a6d87ce 0x2a064e38a0a94ff)) (q (w 0x1ab2541c1710349 0x2a1e1908a858d0a 0x1c16382876b1056 0xc823b5c3871501) (w 0x16ca415c7311356 0x5424d5c5330f7e 0xbfc0704a5994b2 0x2a2621485229503)))) (q (q (q (w 0x2a1a545c17101e5 0x16d2419c8330ee2 0x23406e4a8792ca 0x36c24b850c951b) (w 0x20dc3a54a8f81c6 0x2a4e04c80e29523 0x1a7254ac1750349 0x1b9c4814a9786b2)) (q (w 0x6fa54cc6231162 0x26444a4a9b81de 0xc7a54ec1671096 0x188c3544a199432) (w 0x18ac1c886aa953f 0x2a8e3df85ac9543 0x163423689590fa1 0x25660568a8c8b1b))) (q (q (w 0x59a1ddc36f0775 0xb6c1f34aa5813e 0xd145078530954f 0x29161d28a44868b) (w 0xf0a549c3051525 0xc821dec3bd04fe 0x25e41a143c392be 0x17944784aa987ca)) (q (w 0x2ab6517844e9557 0x174c557c40f0a45 0x21d2558c6810a9e 0x18843344ab38ae6) (w 0x2ade4fb825c956b 0xf9a55cc75504b1 0x7341f34a6f94de 0x1a242ea4abb871a))))))) (q (q (q (q (q (q (w 0x19f424a8678957b 0x2b0634385ec957f 0xbbc5224ac38a62 0x146a562c40107fa) (w 0xbec1e74ac78ae2 0x1142564c3fd0806 0x3340e14acb89ce 0x2b3606280e2819b)) (q (w 0x1faa567c0b30351 0x1d441f49c99392 0xeac1414ad180f6 0x25dc3f94ad38736) (w 0x173431185ef0d56 0x2b56374869c92ef 0x266256bc6870be1 0x208c4064999881a))) (q (q (w 0x20362f787f70cd2 0xcd256cc05102c9 0x2b6e08c81670066 0xcd256ec2f10801) (w 0x13e42e54adf823a 0x1faa571c57515c3 0x188435b47eb9046 0x1fe640887f895cb)) (q (w 0x172a573c4f30b91 0x2a443f94ae98aee 0x277604a89dc8fe7 0x1fb2548c6230d55) (w 0xc40b047ed9022 0xd428f4aeb82ca 0x2bbe08d816715db 0x1002578c11d0665)))) (q (q (q (w 0xe9452283cd056e 0x100c17d83cc95e7 0x3141624af587fa 0x291457983cd05de) (w 0x14c2579caf5074a 0x15c435c4af795ae 0xdca57dc6e315f3 0x5cc0d24afd82e6)) (q (w 0x2c0631b86b695ff 0x2c0e46d8433119d 0x19b2582c11d0a3d 0x2b32583c6a91276) (w 0x128c05d4b0987e6 0x1c0638080069617 0x212a586c58f0a6d 0x38a587c90305be))) (q (q (w 0xa041df4b11817e 0x2c562e685ee9627 0x211a52bca570669 0x1e5258bc2dd05b6) (w 0x139c33647958f2e 0x10cc2e685f09633 0x2c7606384c89637 0xcd428f841f046d)) (q (w 0x7c41e68400963f 0x1fde41187f69643 0x1472591c20915bd 0xe741414b258ae2) (w 0xa041e04b27875a 0x247422843c184fa 0x20f416f88aa9653 0x2cb62ed86b49657))))) (q (q (q (q (w 0x2cbe469838d10d1 0x28162368a050f35 0x100a598c5711299 0xcca599c3a505fa) (w 0xa6c11b4b358752 0xec05c4b378072 0x2cde1048b368173 0x1982127c20b049d)) (q (w 0x187c32d46618c3e 0x111620684448cb7 0x197232fc61f0cbd 0x1034220461f8c3e) (w 0x10ae205842a8883 0x110a105c20b04a1 0x18743224251881a 0x191630e86468887))) (q (q (w 0x8da323c61d0c91 0x82411a42378412 0x8e61048238846b 0x25ea11dc2090475) (w 0x185431a46498dca 0x18ce30a86328c6b 0x87220cc4050831 0x185c328421d840e)) (q (w 0x105e20284168ca3 0x88a10fc207043d 0x81c1104223840e 0x8860f98958840f) (w 0x2bd230ec61d13e5 0x11ec496465d83da 0x25660f68af2925b 0x1a37fc6ff000d)))) (q (q (q (w 0x1bf400346f78dee 0x1bf638e80ea800f 0x9ea075c71f01d5 0x1d6413d471d8eae) (w 0x9ee3ae827a8e3f 0xdaa147c763051d 0x1eb4236436b8efe 0x1d663d7846c8eaf)) (q (w 0x11b23aec7b308d9 0x1edc23647638f6a 0x123e3dc848e88db 0x1a322a2c7c90a89) (w 0x2064346477f902e 0x1ebe40f868c8f5b 0x1a323d9c81d0d19 0x20dc1b5468d9036))) (q (q (w 0x151641b854486d7 0xa3a37ec82d0df9 0x20b4247428f905a 0x1dfe416877e891f) (w 0x1eb238dc8110e35 0x1f8c39847ad9046 0x3ae3f180ea8e63 0x1c7239fc7970e7d)) (q (w 0x20943ab471d904a 0x1d0e41387428eaf 0x1c7a37bc8270ded 0x209c3ac471f904e) (w 0x1c4e41087128eb3 0x1d12391c8210e45 0x20843cd47459042 0x1e40280068f2f)))))) (q (q (q (q (q (w 0x1d7213dc80504f5 0x1f5c38c475d900a 0x1c9e3eb87268e33 0x1e7239bc7d70e6d) (w 0x1f5c3ea479b8fae 0x1bfe3eb86fe8f3b 0x1d223b1c7d70ec5 0x1e2438a47498f12)) (q (w 0x1c5e3c487168e2b 0x6a23ac4750035 0x103400d440b8816 0x11c6238801a881b) (w 0x6a23dc47b0035 0x22d400d47899172 0x6e462801a8f6b 0x11f200cc01908f9))) (q (q (w 0x3c23e47b790f2 0x5600a847c801f 0x1e2223ec87f0f6d 0x21ec3da478990fa) (w 0x6e443801a8f6b 0xc7a3dbc4731259 0x27ba3dcc2151342 0x84c3e4c30f061a)) (q (w 0x119a3eac3270642 0x1f5e28285f9083e 0xcd452b8033046d 0x26a43f487b88fc7) (w 0x5400c88be8f73 0x1752402c8f7001e 0x2af418f48118fd2 0x20d441787730fd6)))) (q (q (q (w 0x205e10a86230d56 0x5240cc22d0669 0x1ae240dc5910b32 0x207e221881d8542) (w 0x2c62410c40f0a3d 0x1192411c2e10c46 0x264a412c5050c0e 0x175c30a828b0912)) (q (w 0x136c24748278baa 0x18b42ae8411014e 0x136e1158334891f 0x126c40fc81f0d69) (w 0x15c4416c6b50a36 0x1ac45588a90906f 0x188c40587e9124a 0x27dc33648799046))) (q (q (w 0xb7c03a84e904be 0x1dbc3f685d490ff 0x85440b831f0d02 0x15fc35e48b58c46) (w 0x23164d7831e9173 0x205e40b86851169 0xcc245ac1db1439 0x1e6420b492d807a)) (q (w 0x17542e98757042e 0x1a7c2ab84e309a2 0x2a44358866d0d02 0x1e443f48925101e) (w 0xb7431183e70f1a 0x175434086a88f33 0x114a4d0c7e9124a 0xa74221445389c6))))) (q (q (q (q (w 0x1adc35c8331093e 0x90412389ee935f 0xbec1778282848f 0x27de09486f893e7) (w 0x11b2558c2450bdd 0x54a579c4d109ba 0x91458a4af581fa 0x2ce616e83e69633)) (q (w 0x2cee30a86170cd1 0x18d259ec7331025 0xcfa31ac7631002 0x2cfe09488018626) (w 0x2d0635b849f0885 0x2d0e106806104bd 0xe5e1cb827b0f01 0x1c923c0c0bf0389))) (q (q (w 0x127405d4007800e 0x20f40f08866893b 0x219e090851c8e4b 0x9142f84b458afe) (w 0x2d261ea86c2968f 0x1ae25a5c43d08bd 0x15a44024b4d893e 0x2d3e35b86b9093e)) (q (w 0x1bfa5a8c57b109d 0x90c1a04b5381ee 0x3c00a801a96ab 0x2440724b5791fa) (w 0x2145884b59815a 0x2d6e1ea83fe9623 0x2fc5aec0b301b5 0x2d8626e85b496bf)))) (q (q (q (w 0x25ba4fbc12d13ed 0x188c2e941418282 0xf2c13d878492df 0x3d428e427b86c6) (w 0x2d8e30d86a88f0b 0xe045b2c6a10d59 0x2d6458888be8703 0x2d9e36586b69623)) (q (w 0x1d925adc6d516b5 0x1eea173c2e70e3a 0x1e7a3ddc4eb0eae 0xac5b4c4170e02) (w 0xaac19e4b6b880a 0x2d8e30a8b6296db 0x2d925b7c2890d61 0x7b45ad4b7186f6))) (q (q (w 0x1e003810696e7 0x17c2083c1e316b5 0xaa458a404d809a 0x12cc2f64b15855a) (w 0x12c02644af895e 0x2dd62408416809b 0x1ada5bbc5cd0ba5 0x3dc2b04b798752)) (q (w 0x1ec43ae86f90f9a 0x2df652186aa96f7 0x96a534c06914d1 0x543c44b7f8052) (w 0x2dba5c0c00f0032 0x1d4412e4b6f8516 0x298c12f4b838e5e 0x3d45574b8582a6)))))))) (q (q (q (q (q (q (q (w 0x2e1e31f86b6955f 0x13dc0704b898766 0x1b1c35c4b8b818e 0x2e3e00c840c971b) (w 0x2e4616482d30ebd 0x2c425c9c6c71711 0x1a4c46e4b1183c2 0x2e5e4ef825c972b)) (q (w 0x2c7a5ccc38d10e5 0x2c7e49c811114ae 0xf8a4f5c9eb0b69 0x5425cdc72d0f1e) (w 0x1f842da4b9d8e66 0x2e863f9825c973f 0xa242ea86810d5d 0x24943f4828b050e))) (q (q (w 0x2e8e20a844e8d5f 0x9142eb8a5504b5 0x15ec4024a558b9a 0x24864908342974b) (w 0x17c24e4c9c90ba5 0x9142e68b190962 0x3940d680de974f 0x13bc27d8804835b)) (q (w 0x147c24c842a9753 0x2c0888bab8a3a 0x160c0f080dc8017 0x2eb623b80c709ee) (w 0x96a5d7c69112d9 0x1df43fe4bb194c6 0x156c1c689d69767 0x2ed637d874a93af)))) (q (q (q (w 0x2d5e47e801916ad 0x17c25dbc9650b5d 0x2e862e682451742 0x5425dcc7310291) (w 0x2eee12e8a6394c6 0x1ae25dec6230cd9 0x12d42864bbf8656 0x2b141608a449783)) (q (w 0x25660f6865d12b2 0x16ba5e1c4df0b69 0xbc41414bc58ab6 0x2e241e742fd85fa) (w 0x54c48785b29713 0x2f261d38338978f 0x2e3e21d843f171d 0x2f2e3c5891f067d))) (q (q (w 0xe344eb83e30d0a 0x2f3e34f86a8979b 0x18ac5e8ca4707cd 0x14242324bd38716) (w 0x9145544bd5810a 0x2f66088851e97af 0x2b92496c92d0665 0x194c5124ae586ea)) (q (w 0x2f7605a81a897b7 0x2f7e31e857b0d69 0xcca5f0c68f12d9 0x237a5f1c1210762) (w 0x2ebe5d78be597c2 0x1e3a5f3c0bf01b5 0x1a3c46f47f78fee 0x2fae090833297d3))))) (q (q (q (q (w 0xf925f6c06b02a1 0x18b42e94bef962a 0x126c2154bf18822 0x12be25785b297e7) (w 0xcf25fac6510bd9 0xd025fbc3c90492 0x1bfc4fb8bf98496 0x17b25fdc75f0eb6)) (q (w 0x12bc5fec4ad0952 0x2ffe4018650895f 0x101c202844b1165 0x38c01780e09803) (w 0x301624888049807 0x9da603c2d707cd 0xe1c3554c09847a 0x303620f82369817))) (q (q (w 0x303e30186e70d39 0x384071802f0175 0x25408d8166805f 0x304e27685c89823) (w 0x2ea60ac10b02c1 0xa5401b84a1033a 0x111201bc0dd01c6 0x4640b3419d897a)) (q (w 0x18dc35a44a1812a 0x3066341852e982f 0xe1c31189c90d61 0x16bc3df852e9393) (w 0x306e04681668f7f 0x292a60ec4e90cd9 0x59260fc2e109d2 0x2040f38c218272)))) (q (q (q (w 0x193421885ec9847 0x19ac52485b4984b 0x2ccc1e783fc9493 0x1042ef8236984f) (w 0x58402781669853 0x30b634187be9857 0x10846064c2f943e 0x30c636a899a981b)) (q (w 0x8da509ca130d61 0x392619c33514ae 0x262c2f94c358166 0x2b5e56b890a986f) (w 0x8c631d82310bc9 0x30e6089808d02b9 0x14ca61dc6b30a39 0x27cc5194c3d8866))) (q (q (w 0x15fc4a54c3f8736 0x17344b74c41875e 0x310e3a287b092df 0x146a622c95d0be1) (w 0x30fc32e4c47881e 0x1b0c15d8ad28cbb 0x28cc0f183d507fa 0x30a652b8c28987f)) (q (w 0x2b0a624c41f0a35 0x19fa561c91b136e 0x17342ea4c4b8a0a 0x313e28987be989b) (w 0x314e2a88c518b0e 0x18a450e89270d61 0x2dbc1f349278aae 0x14c262ac38b16df)))))) (q (q (q (q (q (w 0xe1c40b4c578262 0x316e37485c498b3 0x317628d803f0a39 0x53262fc1cf0b69) (w 0x76c0a64c6181fe 0x319632a86c298c7 0x319e36182c30389 0x148a634c5050b81)) (q (w 0x171a635c11f0842 0x16643614c6d8a16 0x1b4c4de4c6f8ca6 0x31ce14e823498e3) (w 0x58263ac3af0d79 0x59a63bc35303d2 0x27c0b14c7983d2 0x31f620f851e98f7))) (q (q (w 0x1b0a63fcc0d0a3d 0x16843614c818b3a 0x15fc35d4c838ca6 0x190c1d686b6990b) (w 0x2ae655c87f0990f 0x15fc1d786dd0d71 0x315c497814c9913 0x322e0f483fc925f)) (q (w 0x230a4e8c1e713a1 0x126428f4c8d8d1e 0x1fb42eb44998a3a 0x2f2c1f14c8f8ede) (w 0x324e2b985c49923 0x1eca64ac35715a9 0x15bc29147b38f8a 0x32662b9851c992f)))) (q (q (q (w 0x110a64dc1ef0b91 0x24543334c9d8936 0x7942e249158ba6 0x32862cd85c0993f) (w 0xc82651c30b0641 0xd4c13b4ca581ea 0x76451a4ca7810e 0x32a608b89a6946b)) (q (w 0x502655c1cd07c5 0x152c4df41418b2e 0x165e2ce85c68a97 0x9d24dfc41f0a45) (w 0x1912656c16500b2 0x166c2e14caf8546 0x32ce2c8854c9963 0x32d625b84b90d85))) (q (q (w 0x28b265bc4910a35 0x323445e4a2d8716 0x326e2ce8c9a9973 0x32da65dc2a10c89) (w 0x1e943c74cbd8926 0x33061ab869c997f 0x138c485891d1801 0x1f8a204c4091166)) (q (w 0x45c28e47e3813e 0x300605a80e4923b 0x13bc33e4cc38a06 0x19fc25c8678998b) (w 0x332620f845c998f 0xf8a665c2530c21 0x12dc22f4ccd83aa 0x4f429b8089199f))))) (q (q (q (q (w 0x179c63985e299a3 0x334e282846698e7 0x1ad266ac10b18f9 0x1ad266bc6370d8e) (w 0x336e2b88cd98d92 0x337601a803f02c5 0x8d23f1c7e302c5 0xe1c1f14cdf8536)) (q (w 0x338e048845e99c3 0x1b4c23784f317b5 0x3396499834097b7 0xec4673c3d715f9) (w 0x33a617f82f30506 0xd041e380e913dd 0xcc2675c33d17ee 0xba44be4ced845a))) (q (q (w 0x12fc029844492fb 0x11b2677c45d08ce 0x2c72678c48b0a76 0x4440794b1d89e2) (w 0x2a6e0768a9a81e7 0x521b8c37102f9 0xcfa679c4ed09f2 0x246c48f81311266)) (q (w 0x33de1b6828299eb 0x33e635c86b50542 0x1aac014870119e1 0x33c618f86ad0642) (w 0x26923e4c7c90641 0xdc40df49a58272 0x33ee085851e86e3 0x87a427c56f109d)))) (q (q (q (w 0x1bfc3a2813516aa 0x1ac267ec75f0eb6 0x131c32f428d851a 0xa3418f42c38586) (w 0xa3649289a90722 0x221267fc6230ba9 0x79c0ae48858d1e 0x156c1c68a1e9a03)) (q (w 0x2e6e5cd814c9a07 0x54a26dc12309b5 0x47459a4d0580ea 0x341e0f48402966b) (w 0x303a440c8851101 0x156c2da48858696 0x342e27285b49a13 0x34361a3839919d9))) (q (q (w 0x2b72687c1cb02a5 0x309c5998a45079e 0x309e3298cc495bb 0x110a662c4950bc5) (w 0x2082688c4a30546 0xd4c645482181ea 0x344e1758acc9917 0x172a68ac09f02bd)) (q (w 0x12e43304d17896e 0x96a68cc6790cfe 0x127c3224d1b80c2 0x32be2518cae9a3b) (w 0x2dca643c6cb190d 0xd4456f4b73860e 0x1ede2b487b69a3f 0x2f6a58fc017163d))))))) (q (q (q (q (q (q (w 0x1b2441b447988f2 0x18d630a8634906f 0x2b724ebc1d513ad 0x1b545c44add8daa) (w 0x2eb62378bac9713 0x21225e9c2d917a5 0x22fa5edc891013a 0x2832690c8910116)) (q (w 0x3f45a94a0d8b9a 0x15fc4d14b539102 0x2b444f688549347 0x3a402689ee93db) (w 0xc8c18f82ab06c6 0x1dcc505834104b2 0x914185877d0eaa 0xa2418f49ef9102))) (q (q (w 0x1d543b989ef04b2 0x962144c2450616 0x91458a82b5176a 0x3a437f49ef9632) (w 0x175c1a0802b009a 0x26a43f4891f0646 0x32e4185874d0e96 0x220412282150b9a)) (q (w 0xa24010832295a3 0xa2665c830b0ee6 0x942248489082d 0xa243f885d70baa) (w 0x1d7c3cd8ad104b6 0x27bc2e682450be2 0x2c6430b82150616 0x145c3d749ef9102)))) (q (q (q (w 0x1e5c20b45178d46 0x1ebe24486a38f62 0x27bc3d7851716d1 0x175422484890516) (w 0x32e414487f10bae 0x96458c8617174e 0x9142f8825b0092 0xc8a144c8810b9a)) (q (w 0x1b4c63644498436 0x1ebe34788b08a2f 0x2b7a568c2450681 0xd4408e8b051852) (w 0x247c48d8ce4962b 0x2e9e28385ca96d3 0x10cc28a812b0a61 0x30a66478322976b))) (q (q (w 0x31b602085df0855 0x323e27186231425 0x17342f6c4330bd9 0x23a64748b8099cb) (w 0x54c0a880e916d5 0x4ac2974b819102 0x1d643e8858a9a47 0x349e21985309a4b)) (q (w 0x34a658d8bb30681 0x7140e381df02f9 0x4cc18983409a57 0x88e3a082229a5b) (w 0x59a08cc1191835 0x24c63c4c1b8406 0x2122697c349023a 0x167c4024d3183a6))))) (q (q (q (q (w 0x160c2904d338b42 0x474238847b0816 0x281c5484d358412 0x9a61348c789a6f) (w 0xea46978ca71a69 0x9940b34ca7874e 0x27c00543f187e2 0xfc41168277194e)) (q (w 0x2b7a1f8c11d0692 0x98463c4adf8692 0x98656f8349023a 0xfc2653c34915e1) (w 0x2b7c1308ca704d2 0x233a130c349023a 0x1712134c4e909ca 0x15dc2e343f19a2e))) (q (q (w 0xac43354adf89fe 0x75c60342a98552 0x3361ec80cc980f 0x33da5e5cbcb07c1) (w 0x68c0d282bf053e 0x2a15fc1c11302 0x14da005c1111032 0x338a40cc04f00a6)) (q (w 0x120c2d749818842 0x22043ea4ce38b66 0x91e44082468fab 0x1bca413c881104d) (w 0x220437b46f39102 0x1c0644087008def 0x1bfa37cc8810df1 0x22043af46ff9102)))) (q (q (q (w 0x1d8644087608ebf 0x1c723adc8810eb5 0x220438f471d9102 0x264e44089928e3f) (w 0xb9a5c8c8811721 0x22041cb42e79102 0x2dae4408b6a872f 0x1a5bdc88116f5)) (q (w 0x220413d40079102 0x27de44089f684f7 0x33aa5fdc88117f5 0x22043e44ceb9102) (w 0x33c64408cf08f93 0x22fa440c88119f9 0x1f3267bc1090226 0x1bfc3af475d8eba))) (q (q (w 0x182404f82788f9b 0xa74148867a99fb 0x1fc379870e9a2f 0x87c37f87468e1f) (w 0x34d6271866a9a5f 0x2e4269cc70108d9 0x2e461f183e7078e 0x34ee266842f0895)) (q (w 0x17ba5e2c1d51789 0x34f64db83410d12 0xc8a69fc68f10bd 0xa840d44d41842a) (w 0x1f2c2af4d438546 0xa469747578eae 0xffa3e5c31f0642 0x1282697c2a1052e)))))) (q (q (q (q (q (w 0xa041dc4d458692 0x161c3d84d4784fa 0x46c2914d498b12 0x4c419f4d4b8842) (w 0xdfc4c94d4d8616 0x35461228a0a9a9f 0x1a726a9c62b1325 0x1a3c47b4d558bfa)) (q (w 0x2ae655c85d491ef 0x306a58acb150d39 0x45c0ae4d578236 0x356e219844a9ab3) (w 0x276612f89d9063d 0x315a6aec13116d1 0x10a6afc3410d16 0x17a26b0c0ad0852))) (q (q (w 0x4cc2974d638852 0x2b6602c8ad89acb 0xc2623285070611 0x10326b3c5730b85) (w 0x87201fc03f01de 0xe0c3b04d698052 0x10cc56b4d6b86ee 0x10e409a8af695af)) (q (w 0x35b60ed83e495ef 0x35be10e87450eb5 0x2b5a47bc8f711f9 0x264a47ec91b136e) (w 0xc6c1f34ad78c9e 0x31344dc89ee9ae3 0x205c1c8837f042a 0x271c6a649b98c46)))) (q (q (q (w 0x35ce48d8d26938f 0x112a2f6c98b0bd9 0x2e82528c5d314a2 0x45c0b04d7585b6) (w 0x2ede5db83e69aef 0x27e26bcc08102c9 0x85418f49f9881e 0x173410a8cfe9af7)) (q (w 0x35f607c8bfa99ff 0x34e26bfc20d0bd1 0xb4c12f4d8181f2 0xe544c94d838422) (w 0x361e28385c29b0b 0x362634f853b0d51 0x16bc2d9855115e5 0x4ac09787009b17))) (q (q (w 0x1a841bf86aa9b1b 0x199a6c8c9931b1f 0x1c4c3ad4d938516 0x76c6704d9580fe) (w 0x29962ad8a649b2f 0x357a6ccc2cf0ebd 0x1260988049008e 0x1b0a6afc3c507c5)) (q (w 0x47c5444d9b8dae 0x269604089a49b3b 0x23f26cfc6810bdd 0x155c5e14da1848a) (w 0xb5c1e389929787 0x4d437c4da38556 0x369e1e3875a9b4b 0x1c8637987210209))))) (q (q (q (q (w 0x17ba57bc24b15ed 0xc7a6d4c2af056a 0x1dcc1f08a0b04aa 0x16b212ac7950efa) (w 0x7d46bb4dab89c6 0x36be02b81be9b5b 0x36c625984ab0cd5 0x363438084390a61)) (q (w 0x145e2ce85169b67 0x1aaa6dac7830795 0x199c4794db78d42 0x36ee1238a529b73) (w 0x36da6dec42f08d9 0x34fc4314dbf86f6 0x2dfe0108b7e9b83 0x370e010802904bd))) (q (q (w 0x37161078383064d 0x1d6a6e3c0bf00bd 0x2f26e4c2d50596 0xd9c40a40bd8566) (w 0x1a1435442b3867a 0x2056244866c86cf 0x337e2f4803919bd 0x2056579881508d9)) (q (w 0x372e107838f064d 0x14c26e6c13301d5 0x9142f94dcf8266 0x200609988009ba3) (w 0x6160c2818107c5 0xa0a1e7c8f7079d 0x23dc1e6428391ee 0x28ce47b8a32879b)))) (q (q (q (w 0xe8a386c8f70e19 0x23dc1d843a391ee 0x27c647b89f08763 0x2b4a522c8f71489) (w 0x23dc5124ad391ee 0x2c8647b8b20944b 0x27d2593c8f7164d 0x23dc56249f591ee)) (q (w 0x3e47b800e958b 0x27ca564c8f71591 0x23dc00a49f391ee 0x6647b8018802b) (w 0x2f8a40dc8f71035 0x23dc4ac4be391ee 0xbf647b82fc92b3 0x2e2256ec8f715b9))) (q (q (w 0x23dc5c74b8991ee 0x197647b865c971f 0x33e261fc8f7187d 0x23dc4be4cf991ee) (w 0x33a647b8ce892fb 0xafa679c8f719e5 0xc446e442bf91ee 0xace18882b291ef)) (q (w 0x1d7a6e4c2dd0cd9 0x350c2214dd38792 0x6a45c686bb0946 0x13b45ab44a3876a) (w 0x77c2514d4389f2 0x78c41d4115822a 0xf3a392c72503da 0x21c1054dd5874a))))))))) (q (q (q (q (q (q (q (q (w 0x8a431d85ea9baf 0x11ac2c5463b8bf6 0x25f4200446988d2 0x376e1ec8c649bb3) (w 0x377e1998ddd93ea 0x7126f0c3d90505 0xdc609c80cb06e2 0xc7a6f1c3870d61)) (q (w 0xe0c3af4de58d0a 0x37943564de786ee 0x377e3638dde9bd3 0x7126f5c5cd0bad) (w 0xa0c1eb86c30586 0x319e1ec8c669bdb 0x37b26f7c64b0d85 0x79c41d4ded98ce))) (q (q (w 0x181c6254df183be 0x1b1c6ee8b8c9be7 0x37d606280da9bbb 0x2cc6fbc1730505) (w 0x37e61d181a9034a 0x17526fdc741043d 0x5c415f4dfd841a 0x1414303867c857f)) (q (w 0xe0c10c831e9bff 0x380e327866a9c03 0xc0c3038cef1bfd 0x18044be82789c0b) (w 0xafa686c22d1a1a 0xbd41e642bf826e 0x322e64584031c0f 0xeb41ce897d1641)))) (q (q (q (w 0x9dc2fd823a9c13 0x5c15f4e0b84de 0x383627985c6857f 0x349a707c4830895) (w 0x32bc021495d92ba 0xb0c0e14e118bd6 0x385636286b89c27 0x22fa70bc04f0285)) (q (w 0x386e09b8e198272 0x387627a85011009 0x2022673cce70505 0x7746854e1f9586) (w 0x31166228c569a17 0x172a710c1310299 0x166c402450b8a16 0x1ad424a85c69c47))) (q (q (w 0x3896364859d103e 0x2122713c1d91091 0x14445f4e2981c6 0x2d7e0418b5e9c57) (w 0x14d2716c6df182d 0x27d467645359236 0x33b613a8279056e 0x1814717c6e50d39)) (q (w 0x290e5218a9e9c63 0x22c2719c0870035 0x1c0271ac6e7071a 0x1be46a44e3795ee) (w 0x38ee3ca88129c73 0x33b611689b319d9 0x29423d6c7ad105d 0x1a7271ec4e30c46))))) (q (q (q (q (w 0xbdc5af4e3f8db2 0x390621b89aa96bf 0x17ba721c58909a2 0x354a722c64f0492) (w 0xa642014d538c52 0x39260f88b211c8f 0x19a26d7c05b1b5d 0xf92256c66d095a)) (q (w 0x1ac5944e4b859e 0x2046408872a9653 0x39362c885991009 0x1c32727c68f1205) (w 0x1c3656983ab0caa 0x1adc1fe86430799 0x119c25a84448c87 0x4dc00d4e5188c6))) (q (q (w 0x1fac6fe4e538272 0x16d44b283e69bfb 0x395e527814c9cab 0x9d415bc2b70415) (w 0xabc13d4e5984f2 0x353472ec3411cb7 0x138c551890a9cbf 0x76427485b49217)) (q (w 0x260e1eb89829547 0x172a730c4f31009 0x152c7094e6389fe 0x17242498cb5100a) (w 0x167436181f10b8a 0x1644402454b87aa 0x39961ac8e309c27 0x68a64fc59d193d)))) (q (q (q (w 0xd644b04e6782ea 0x39ae1c88e5a9cd3 0x39b621c84371a71 0x2012737c06102c5) (w 0x31c0714e718c82 0xbdc17582829ce7 0x1d0e3a187109ceb 0x15d62b285751009)) (q (w 0x1f3273bc4b91009 0x23423e6c3c70792 0x3072571c8e315c6 0xf1c6e94c1d85c2) (w 0xe741e68dd89ba7 0x322e0f48c8b075a 0xc9a6ecc6410d69 0xf1450b4e798046))) (q (q (w 0x39ee394814c942f 0xff273ec3a30d71 0x7c470484031c0e 0x38264db82889c0f) (w 0x3822514ca290a5d 0x17543f887e70eaa 0x382618585cd042a 0x252a73fcc87079d)) (q (w 0x1e451d4e81875e 0xace48f82b29d07 0x1ae251bc1d9146d 0x7646824b419682) (w 0x3a166e587d49a0b 0x53a488c1711221 0x3241414e87949e 0x4d41218a288193)))))) (q (q (q (q (q (w 0x3a2604488be8487 0x108e21182330bcd 0x26ce4d9897d04ed 0x1ed2745c4bf08bd) (w 0x1ed600c800f002a 0x2822746ca4f064d 0xf5c1414a09883a 0x3a461798acc9d1f)) (q (w 0x21b2744c0951d11 0xf5c6f0486d839a 0x85418582889bc3 0x3a5627880dc9d27) (w 0x16ca74bc4ed1941 0x160435a4e9989a6 0x1a40a84e9b8c82 0x296e0ed8a5a9d3b))) (q (q (w 0x38a74fc495103d 0x7dc2e54ea183f6 0xee61b683b89d47 0x372274fce9f0d69) (w 0x17b459d4ea58c42 0x114a2f6c6170c32 0x114e0108dc3145e 0x2b5a30cc5791cf9)) (q (w 0x2d42524a2f8c9a 0x190420e858109fa 0x160670985c4883b 0x7744b3c96707cd) (w 0x384e107831e95af 0x97252fc11314bd 0x20445f4ea780da 0x127601d849c9d53)))) (q (q (q (w 0x3325b5c48716d5 0xd6467e40cd8b42 0x145e0f7851699fb 0x3732100c2011b0d) (w 0xd1c6864d878626 0x339e1d88ce69a1b 0x322a104c2091c91 0x441b84c8b86a6)) (q (w 0x307e0ee8c1e86e3 0x39b26a9c6151aa5 0x1b5c2a54407880e 0x28be30b8a2e8a97) (w 0x1c32144c2150511 0x101440a470d8daa 0x37361da8bea902b 0x1ae4150897b0885))) (q (q (w 0x1a742ed8c5d0856 0x15c435a851b0936 0x14546c342a18db6 0x176e0f08b5e8937) (w 0xafa1b8c47706e1 0x1b8c70342bf8212 0x1c361d7870c96bf 0x255240acb3b1029)) (q (w 0x10f42304b3b9202 0x75c03b81529b0f 0x392634788629c0f 0x39b646a85fd11e1) (w 0xa224afc95f1aa1 0x2012755c9b70ea2 0x164c7114ead8cb2 0x3abe6ed8e7c9c47))))) (q (q (q (q (w 0x3772758cbb30be1 0x2d3435b4eb38b3a 0x34ae1ec8d2a969b 0x1ca275ac1cd0299) (w 0x5d40e047758eea 0x3ae610983229d6f 0x304a2c0c3f10b01 0x2b8c2c085750b32)) (q (w 0x160647186c911a2 0x2b8e0ea81db1099 0x4c4622868914cd 0x3116046815e9827) (w 0x171a74ac0c71d29 0x54275dc1e51c46 0x246c3968ebd8092 0x3afe3c5878f123e))) (q (q (w 0x1d82760c68f11a9 0x32c2761c2d9059e 0x1e6c6e94ec589da 0x24c6498814c8f37) (w 0x4ac72bce570645 0x4ac498430f861e 0x245c0a649318a2a 0x15c474f85ca922f)) (q (w 0x3b2627a85c29d8f 0x532765c10f134d 0x3b3e2d98ecd921e 0x148a63ac57f18e9) (w 0x207435a4ed1807a 0x2b408f81a8903b 0x3b5606381c49da7 0x10942f44ed78b36)))) (q (q (q (w 0x15a45d24ed98c82 0x3b6e15c8282974b 0x3b761bc83890ebd 0x3b7e1be838f0ebd) (w 0x35b2770c4910855 0x20c6e34ee3859a 0x2a0e0878a829dcb 0xe0c193828707cd)) (q (w 0x3ba623f84429dcf 0x12dc1628df70385 0x3fc4394df78972 0x5400c840a9dd7) (w 0x3bb6214842508fa 0x220274ec12f1d39 0x97a440c215041e 0x1d443c98d719ae2))) (q (q (w 0xb740a8872f0e62 0x32e418588809ddf 0xad615a8ab49103 0x3bba55ac0f5134d) (w 0x1d546b84eef80f6 0x14ac2d94d718f2a 0x35c43d587e5147a 0x138c0ed82dd1dde)) (q (w 0xd406e407b80f6 0x144c29740358076 0x1c8665c8720947b 0x37e26b2c5151ac9) (w 0xac2294df983c2 0x3bbe2ac899288a7 0x259e27182dd12cd 0x372778cb270d71))))))) (q (q (q (q (q (q (w 0x30406d4ef3817e 0x42c08d8e188183 0x2d5609a8b549c33 0x6423e840b158d) (w 0x1edc27f8015001e 0x15c44c285cb07e2 0xc9a23ec1eb0dbe 0x1bfa77ac7b9155e)) (q (w 0x3b7c07d8ef78206 0x3bee1858d7a9df3 0x22c277ec77d1aa1 0x27ba77fc86306ae) (w 0x40c2244f01936e 0x3c162b4851a9e07 0x16846998ba51bb1 0x9143ba814c9bb3))) (q (q (w 0x396a783c1310616 0xa2272dc341071e 0x1d443fc8d410206 0xc2c3bb87791352) (w 0x3c26013821e8513 0x3c2e0a68a4f1945 0x532786c40f16ed 0x73c07f8f0f9056)) (q (w 0xc82788c30b0262 0x1ca44d4891b1266 0x3fc499c14d0e56 0x3fc0e78f069e27) (w 0x3c560988a369e0f 0x23421ebc3d71905 0xa0a78bc84900ee 0x37746ed8ba507ae)))) (q (q (q (w 0x220c5ef8b931a66 0x2cd61a48b3487af 0x1ad462e8bf30a35 0x1dcc5bf8d4097e7) (w 0x382462687f10eaa 0x3826122830b042a 0xc2c7048ae51af5 0x2c6c3f98a7e95cb)) (q (w 0x3a36746815294ff 0x235418581311a51 0x2da473d4f1990c6 0x296652c845096d3) (w 0xe1407f882b18c5 0x1a1c7584e7b8616 0x2c52533ca670682 0x3ac67248b1586a2))) (q (q (w 0x304e609868b14cd 0x296278dc2451635 0x16846ed4f1d8866 0x3c861ea8c829e3f) (w 0x2962791c1311e15 0x4c46094f258262 0x304a793c2451827 0x302794c2450866)) (q (w 0x34e2060c47b0102 0x349c5da8c250a26 0x2b0c1e28dee9e57 0x3cb607681249bdf) (w 0x3532797cf2911a1 0xd544b043c38786 0x3cce2b88bf29e63 0x3cd64468e091131))))) (q (q (q (q (w 0x328279bc5851265 0x15c45df4ca189e6 0x3ce62b88c16977f 0x2b1a596cb2d1e09) (w 0x1dcc5724f3b9dda 0x1a2c6934f3d8ffa 0x257e4af8ae49e7f 0x3a3e6418f1f1d1d)) (q (w 0x3d0626b84cd08d9 0x2e427a1c4d70eb1 0x15642da4f459dba 0xf927a4c4d71e8f) (w 0xb267a283c90592 0x12ba7a2c0c7006d 0xa7c0174f4b8b9a 0xbcc141402f81c2))) (q (q (w 0x3d3607e8b7a85e7 0x110a710c1cf1c41 0x3dc37c44439a5e 0x3d3e04d84669a5f) (w 0xf9c1f182d91ba5 0x3d4e26e8f469ea3 0x128e2bf81210945 0x5722b0c75d0ac1)) (q (w 0x1bc6c6475d8102 0x2bd60378af49eab 0x250e32684371285 0x3d5e1c482d307cd) (w 0x2d5a7acc1170a45 0x16ba7adc4fd09e2 0x2bca7aec5870aa6 0x3d7e2d985af0aa6)))) (q (q (q (w 0x1c827b0c4d708d9 0xf247254f638052 0x1d8c725cf511dba 0x27c30084669ecb) (w 0x4cc6d24f67883e 0x3da602386f89b4b 0x36e27b5c61719c9 0x2ffa6dcc6150c2e)) (q (w 0x339458d87590562 0x3b747a842b19ed6 0x2d263658b489637 0x114422580250831) (w 0x33943cb8d4899cb 0x1bdc28a8dce9ed7 0x1144012807d0e22 0x32e42198af70896))) (q (q (w 0x1d8c6f38f509b9f 0x3dbe7a98f649edb 0x1c02630c13118c1 0x3d1a7b8c10101f2) (w 0x13c47394f4789be 0x3abe3638eae9ce7 0x11827aecf5d1edd 0x33b27b9c601083e)) (q (w 0x2fc00d4ced8c02 0x3dde30089e29eeb 0x12d42228b510029 0x27c7b38f0508c6) (w 0x2d4c76e4f79883e 0x119c029845c9dbb 0x3df639e88629ef7 0x2fe27bfc1f11309)))))) (q (q (q (q (q (w 0x374c3ad86ff1b4a 0x42c7194f81878e 0x13bc27d800e9c67 0x2e8e0388ba29f07) (w 0x3e1609784390a65 0x2c6a691c5151a45 0x2c6e0e68eb516a6 0x17ca557caaf16ed)) (q (w 0x17ce4db8ac30676 0x1bdc2098071089d 0x12cc2c58d250fa2 0x2b0c29985130c2e) (w 0x4c457b8c571972 0x246c5da8433136e 0x12ce75e8b1a8827 0x1c82535c30114d5))) (q (q (w 0x8cc6b140e981d2 0x315e347889095ef 0x358e4768e091139 0x3af64688cc11141) (w 0x3e1e36c86e11159 0x3e264538e09112d 0x255a6b1cd631121 0x22ba7c4ccc11f12)) (q (w 0x358e6b18f890d4a 0x35046bd82ab1df1 0x1dcc0368d511422 0x29fc439877d0eaa) (w 0x9141858c750ffa 0x224444e88ad1e36 0x3cf478d4f8991da 0x255c45388971e7b)))) (q (q (q (w 0x32e475e8f891982 0x3af63528944912f 0x358c30a8621112d 0x3be46bd48979d7a) (w 0x38244784d639a82 0x3cd679a88ca9df3 0x23b44488f3d1139 0x3cf44784f8991a2)) (q (w 0x1a3c46a889f112a 0x294c47f4f8b9f12 0x241c3fe86c70eaa 0x224444e8f1b048a) (w 0x294a7c6c8d111da 0x23c44808f1b0fe6 0x235444a889f048a 0x1a947c58f8d0d8a))) (q (q (w 0x1b647c547f3912e 0x183e3f986110c1e 0x2162308cc571129 0x21a23f9cf291e7a) (w 0x21543108f0718ea 0x1fcc46488a11e6a 0x1fce75e860f0c22 0x214444c8f291111)) (q (w 0x1fce30787f310a3 0x3e22444c68f11c5 0x3c6447848978d1e 0x225c44cc895048a) (w 0x1b1444c48978c1e 0x183c3f988971f1a 0x296a307c60f10a2 0x1c743b2407b80f6))))) (q (q (q (q (w 0x1b1443142e585ca 0x1b6c5f9476590be 0x1b6c36489068fe7 0x183e3078f3310a3) (w 0x3ac430783d7120d 0x3c9c44843d78c1e 0x225244bc3d70866 0x225c44ccf270d1e)) (q (w 0x1bfa1ebc43307ae 0x1e543be82c91a5a 0x2e843fe807300da 0xb740ea82451e36) (w 0x22f42198b35115a 0x23fc44888ed11ea 0x217a036c9a310e6 0x238c448806d1e4e))) (q (q (w 0x3ac4307406d8866 0x183c1eb806d1132 0x1b1c483406d8866 0x37221ebc06d0db2) (w 0x202412c844b0ba2 0x1fec4db87550f52 0x10cc1228f1b0ffa 0x224447f84e305ba)) (q (w 0x1b475e88e311da 0x30ec19943d787ae 0x1d9244bc11d06a2 0x1b1444a88971e4e) (w 0x183c219806d07ae 0xf5e3c98f6480db 0x1b163c587291635 0x1b43b2cec111a1)))) (q (q (q (w 0x2cc4797885e80db 0x225e307806d1122 0x225c1508bbf1649 0x1b4428806d0c1e) (w 0x7540ee883a80db 0xf9c4b48d7a8c1f 0x59a44bc1d5070a 0x1ee437a48999be2)) (q (w 0x268e09881508deb 0x296e47984e31b71 0x226e44d8c0b1151 0xc7a59ac1fd18b5) (w 0xc2c3be87731102 0x164c2b185c29743 0x30ee2cd8ec8977f 0x1ac262bc2dd112d))) (q (q (w 0x1e343118c5b924a 0x18ce244863298eb 0x323a6dcc1dd0b65 0xe6417e4df18ab6) (w 0x11dc3db850e9d63 0x312474f4ebd88e6 0x17042b28ebd0a0a 0x15962b285c503de)) (q (w 0x18fe31f83ad0d79 0x159235ec2a110bd 0x15ac5264e9f8b1e 0x3af61c98f10949b) (w 0x3b2631586230f95 0x860a880210299 0x3c1e12584391825 0x1f640a880d10b65)))))))) (q (q (q (q (q (q (q (w 0x3460988cf50e52 0xd0c0108f6902a1 0x1f943be8733167e 0x3442c4846d1786) (w 0xdec166875b0ec2 0x314c1f183e50716 0x11c69c40d18262 0x162401081511786)) (q (w 0x1cb43f08b3f0686 0x1e3c3c9891f19ea 0x4c462980d10f16 0x3466e98bca808f) (w 0x29ea5e5c3911c25 0x15442364d398466 0x3c6634f8d529c27 0x3cce2ad83810d5a))) (q (q (w 0x34d278cc6a11e31 0x28bc3334c37986e 0x349c2a082b09e6b 0x1fa448d89b717e2) (w 0x296439587290956 0x10cc2e6891902a2 0x7f456983fc8a83 0x353e1c88d4e9e7b)) (q (w 0xf0a7b4c1d7154d 0x24fc69343c38616 0x1cac39489a91236 0x26c27c4c0ff1d6a) (w 0x17dc63949b18c0a 0x35445d98f1a98e7 0x3e361c383e09f17 0x5c7c7c68f0035)))) (q (q (q (w 0x4e441800d0026 0x3e4621984e31355 0x1ac2707c4871c1d 0x103c2e885230a9e) (w 0x3e4e3638b008ba3 0xd727cac6370bd1 0x22fa68ac1611a2a 0x138c6844f978d22)) (q (w 0x2b862b78ae09a13 0x21de43b83491645 0x105a591c2ad0ccd 0x155c3b08f998f3e) (w 0x2f3e2a88bce9f37 0x26a43f48abd0891 0xb745c24abd8436 0x3aac3b74f9d83b6))) (q (q (w 0x35b2755c30b0ed2 0x3cc27cfc33f12f2 0x15cc2914fa18dd2 0x1b3c2b98c9e9f47) (w 0x3e9e2b185c49f4b 0x3ea617081d707cd 0x165a7d5c57310cd 0x374a2cbc6d703e2)) (q (w 0x32427d6cf510716 0x6827d7c30b070e 0x17f44f84fb18166 0x3ed62b9851a9f67) (w 0x3ede27482df0cd9 0x37927c7cf8f117d 0x379655083910432 0x3cae48d89b71e55))))) (q (q (q (q (w 0x36262898d890a59 0x3ee62cd81eb06e1 0xefa298c6830a61 0xefe1b6827d07a6) (w 0x27c21e9c6c90ac9 0xcc2304cc5998a 0x178c14e8495046a 0x46c28f446193e2)) (q (w 0x3ef607c86f69f77 0x32e44008d4d000d 0x17346d48bee9f7f 0x8743a1807e97df) (w 0x327a001c0050006 0x3c7c740058d9e 0x13e467980190e87 0x3f060428ef289f3))) (q (q (w 0x107c2338b430bd5 0x1ac4310862311e2 0x1e343c789250e9e 0x1b9448182dd1672) (w 0x1fdc59c4b43912a 0x28942e689030be2 0x9144cc8c7d11e2 0x221c5a1869d06b6)) (q (w 0x10b4352889507b6 0x240c63a8b388fef 0x12fc3fb86031cda 0x2d5c1c681cd087a) (w 0x158c2b788751a86 0x22542a784470ae6 0x254459c47f790c6 0xe340e689998d62)))) (q (q (q (w 0x178c3738d1c9687 0x17f420f869d0a36 0x3476794898898eb 0x31b624c8c6d0a3d) (w 0x26a44928a851af5 0x2a9e0ee8aa6950b 0x37a64d489251bd1 0x15dc75184911eb1)) (q (w 0x324c2c9859b16ae 0x324e65b8b568aef 0x1ab22dbc59b0b6e 0x26dc2f88cb78d02) (w 0x9743a6874b124a 0x24241c98433048a 0x16dc2e2854f0ae2 0x23544258b0f00f2))) (q (q (w 0x14045ab45b79a86 0x16dc4c34ea389ea 0x15dc43a8b15113e 0x147a2bbcea304a6) (w 0xd4461985b78082 0x184556825a9867 0x10cc1228e5302c6 0x31f420788d51312)) (q (w 0x8346198233160a 0x31ea556c89506a2 0x2c1424c842b1ca6 0x2ab4116822b06a2) (w 0x2eaa24cc89f0e7a 0x2fbc4c9473d8c12 0x239445881db121a 0x1a844818e310dce)))))) (q (q (q (q (q (w 0x18bc31686830d3e 0x20c435886ad0c46 0x1fb43ca891b136e 0x23ec2eb87f10fce) (w 0x103c48485cd1186 0x147c1ba854f0d66 0x1a744c483330a3a 0x1cf6478834f0e7a)) (q (w 0x1fa43f284af104d 0x1cac39983c9078e 0x3ad41c68b9b14de 0x3612257c1cf0b9a) (w 0x20c47a986b10702 0x17544d087ed0fb6 0x240c3118e451286 0x314c25788b10dce))) (q (q (w 0x230c47d81cf0ab6 0x12be4c481310b9a 0x22c431188111d69 0x4c437286e91206) (w 0x318c54c48119312 0x1ff43fa87331342 0x2044472855b095e 0x12be4c481310b9a)) (q (w 0x1ccc3c987e51eb9 0x23947218eb50e62 0x22bc48082a1039a 0x262409884af1212) (w 0x3caa257c8c311f6 0x14c45d18a9f1c1e 0x246c2e684330262 0x12be10684ae9023)))) (q (q (q (w 0x1fb43d488311021 0x188c2ea87e70fde 0x181448189af1212 0x1a4434e88d511be) (w 0x6c02284af12c2 0x484088832f10ea 0x23ec2e6873d01ea 0x8ac1a7820d1186)) (q (w 0x218c44f822d11e2 0x2352257c9070932 0x147c606873d9a3a 0xa641978863112a) (w 0x2ec4710432f920e 0x209e531825e9023 0x135c531c5570b69 0x2a7e03084649533))) (q (q (w 0x35b2556cf2911a9 0x13743c687631f5a 0x188c52589a109a2 0x212c53b88749737) (w 0x2e6c43f838d0a9e 0x23c459b86230f32 0xb7410688c311f6 0x31f446a4799912a)) (q (w 0x1e6644a87991a3a 0x9f4148829d1a31 0x21fc6068aac90ff 0x1a6428f87991206) (w 0x22544848c530d2e 0x2624098834b1162 0x3ca444a4799865a 0x5347b7800694ef))))) (q (q (q (q (w 0x1f843c88d2d0b0e 0x1d4448f8d5d0e62 0x964037874b0ea6 0xb747218f07104e) (w 0x31fa5cdc2450262 0x240c480860310fe 0x1a9453b88d51736 0xcb445889890f32)) (q (w 0x83446188fb0696 0x227c24c889510c6 0x156c71a86ac8f33 0xd044aa8b3b0d0a) (w 0x249448f82451e52 0x53443a872b0e52 0x240c19980f50242 0x1be447b4a778262))) (q (q (w 0x1bc1a08d2d04b2 0x1cbc408891f0ea2 0x4840a688750e52 0x4c446188fb01ea) (w 0x29dc1998f07048a 0x261c44a8907113e 0xcbc3cc8863041a 0x241c44f8499095e)) (q (w 0x21d41a58bea8f33 0x1e640ed81cf1162 0x1264257832f10c6 0x39b23ccc907113e) (w 0xa4479482370b9e 0x1a4420188df125a 0x204644a834b0dd2 0x148c0d485df166d)))) (q (q (q (w 0x73443a85730242 0x23de0e488111162 0x5d47768ea31961 0x148c0d481a5166e) (w 0x21d442585730242 0x24b60e481cd03ae 0x24b4458834b15a9 0xb7c55c48f791ee)) (q (w 0x39b442586230b9a 0x914794820512aa 0x1a7446f89091022 0xd2c37486910542) (w 0x2ae2408c895041a 0xb74311892d8b9a 0x91479489551cda 0xa84484869111be))) (q (q (w 0x24b6122892c92ab 0x1d441c687911671 0x1a544aa4a7790ea 0x83434c88b1112a) (w 0x350c54f46999022 0x158c3fb88f114aa 0x147463e8909081e 0xcb444a8b250a3e)) (q (w 0x29dc12c47f7841a 0x240c122812105ba 0xa8432489090666 0x23dc44a820d0fee) (w 0x218c34c88111162 0xcbc3cc88e50e7a 0x126443184af112a 0x2762197c907113e))))))) (q (q (q (q (q (q (w 0x240c48482dd070e 0x1ba437286db1162 0x1042ef82388933 0x26fc0208238895f) (w 0x312411c45df8a46 0x26222efc5df007a 0xc2c12283410262 0x31f44784699912a)) (q (w 0x3d40808e930f33 0x26a43a887f90646 0x1a643bb87790616 0x1a664318895041a) (w 0x4c43fbc24514e5 0x225434c873c9023 0x3b4234cc90710c6 0x17dc43f473d8082))) (q (q (w 0x39425d80da90ff 0x1f6a4aac1f911ef 0x293c0a849d99bd2 0x1ada52ac1311406) (w 0x8e411a85dd0532 0x3304257851f0236 0xa6468344af8dba 0x31b408d82350522)) (q (w 0xd5c18a8cc11aaa 0x18a45178ab08bbb 0x1ac41c086810d3e 0x1fd43b988350d5a) (w 0x156c1c98de9064e 0x45c11a8875050a 0x83446180f50236 0x96a35bc895062a)))) (q (q (q (w 0x91472987551cde 0x10cc271844b0f56 0x31f428f88d5081e 0x225434888df041a) (w 0xcc63c4a7386ae 0x240c35b8a7314ef 0x24241ab85dd0dce 0x391a257c315095e)) (q (w 0x80c57782350522 0x8e22eec3570dd2 0xc542ee88e5095e 0x12bc08d8a76895f) (w 0x46c2db44af86ae 0x242445c88748b6f 0x280a2eec387070a 0xa7414c85dd041a))) (q (q (w 0x12bc4588315046a 0x1ade16e82588bbb 0x1dbc3a8887f1206 0x225410682450bba) (w 0x8d411c84af1162 0x77c0d44239862a 0xe1443a857f022e 0x9643a689a91406)) (q (w 0x22c448186ef05ba 0x3dd22eec895048a 0x79c0af80db0216 0x49c4258d1b10ff) (w 0x1d443c68341154e 0x1da43b789a9123e 0x198c48083871406 0x22c444a82450bba))))) (q (q (q (q (w 0x28622eec30b0b46 0x177411c48b9870e 0x8d414882990536 0x12be2578315041a) (w 0x17762728a87154d 0x2866122843314cd 0x212a257c5b7095d 0x1264030807910fe)) (q (w 0x8e472982910536 0x177c39e88d5046a 0x239444a8315041a 0x3052148c30b095e) (w 0x8e4729801b0d2e 0x15bc5ab8fb903d6 0x239414885730ac6 0x13cc2bb4239895e))) (q (q (w 0xcc0b386970b92 0x2d5c2cd82390236 0x7ac148856f0ac6 0x8e625788e5112a) (w 0x1a62148c2dd1f19 0x58211cc9070472 0x126672981651c66 0x126408d803302cd)) (q (w 0x28e2257c35903d6 0x147420784330a9e 0x33ec0e4898909ca 0x126442588d50216) (w 0xcc04c809f0036 0x15de1ac8061010e 0x58c28f80411ca5 0x16de16b8dd28083)))) (q (q (q (w 0xf8c2c385891b45 0x1e342d98f4707ce 0xc743b889a90fc2 0x77c4588875070a) (w 0xc7646188fb03d2 0x156c4f383690311 0xb5c6e989010e6e 0x1dc4384830b05c2)) (q (w 0x26a43c683e307ce 0x34b21b4c385064e 0xf9c1b482c71812 0x1e34611884b0c1e) (w 0xc9c3b489a9123e 0x21d41e888b1070a 0x46c00d81171ca6 0x262402080f50216))) (q (q (w 0x15dc1ac820d11f6 0x10634a84af11ca 0x308c0e4831d1095 0x46c271801b0932) (w 0x31b448180f50216 0x2a5c4c488d50c0a 0x12bc472804112c2 0x8e4483820d06b2)) (q (w 0xc7607a8e568083 0x4c4185820d18da 0x14c435443699312 0x1dcc48d88350933) (w 0xda434e44af8ed2 0x3e47c0436992c2 0x20d462a814d0042 0x1dcc3c687770e56)))))) (q (q (q (q (q (w 0x22e45018de90792 0x23ec4d38909070e 0x4c4185820d1186 0x30a22bbc51d0a9e) (w 0x235463e88f10b9a 0x15dc43a80ff1f12 0xc2c106851f081e 0xd54458831d0262)) (q (w 0x2624185813106d2 0x26aa1b4c863041a 0x5422bbc589099a 0x177e035824b0eea) (w 0x1a1c3fc82ad0be9 0xf241a287791f3e 0xd16098824917ee 0x21d442583550cb9))) (q (q (w 0x76c0e781d91162 0x164c649460f910e 0x7242e285cb07e2 0x82232ec60f11ca) (w 0x22c442583550602 0x15cc43a81cd0396 0xda430788e50cba 0xfb457e420990c6)) (q (w 0x22c444383f312fa 0x1fa462643698412 0x35344c443ed8c46 0x8a447883ed0eee) (w 0x221c1fc83c5079a 0x240c1aa8863041a 0x8a60f182090dce 0x53401080491b01)))) (q (q (q (w 0x237c0988a550b12 0x249c2d985510d22 0x230c47d84e3143a 0x1cc43b4891b123e) (w 0xfb650187710fc2 0xd04030823d1365 0x18244c4813114aa 0x1da448f83ed11aa)) (q (w 0x183e1aa830b1406 0xda411483750736 0x1ba44728863041a 0x82445886e71206) (w 0x1ac431188f08453 0x9fc3b9883518ea 0xfb4307832111aa 0xe4c07f83550616))) (q (q (w 0x83411488750ab6 0x1ba447286dd10c6 0x82445886e71206 0x3145698a6a8453) (w 0xe411380db079a 0x2442019c3010066 0x9fe2ed801b021e 0x5c40e184c30cb5)) (q (w 0x26cc16280830036 0x4c448f8341047a 0x280c06288df0ed2 0xdd41cd8ad30d22) (w 0xf3411d8a6b0bfe 0xc04185803304fe 0x73c0ec88751096 0x1b9c47282290392))))) (q (q (q (q (w 0x22c44a283550dd2 0x218c18a820d110e 0x241c11c80410412 0x312420988d48067) (w 0x1dbc3d3869111be 0xe1c11d8a030ed2 0x1b6c39e890904fe 0x239443a884b0ae6)) (q (w 0x7240ed81cd03ae 0x2a42114c315041a 0x20c418f827f8d0a 0x31343f887ed0ee6) (w 0x1a0c69343698c46 0xa2c480807f1816 0x3e047a88711180e 0x3e402486ff0dee))) (q (q (w 0x4c40a681510042 0x1da448d891f0616 0x1dcc41a87710e62 0x1e341f183e70556) (w 0x230c47d8a031352 0x94c106898710c6 0xcc43182090452 0x241c19782390082)) (q (w 0x83418e851c8093 0x237c098857f0616 0xe1448488750d22 0xcc1148049070e) (w 0x218c11c89070412 0x14da019c32f0082 0x15bc7314041999e 0x3fc1c983268093)))) (q (q (q (w 0x8a61bf82468413 0x8e61ca862b0d61 0xafa18ec1710345 0xeec0d442bf83be) (w 0x397419f432f8346 0xe340e883e6872b 0x1b942fb869c8737 0x20c413f83248777)) (q (w 0x31343f887ed0ee6 0x10847dd427f8c46 0xfb608b8874864b 0x26ea2edc56b0a39) (w 0x183e2e68a0d048a 0xe1443a8ca91211 0x1054755465b870e 0x183e1858d7b0c1e))) (q (q (w 0x147232ec1171f45 0x11dc2c146978222 0x17f4664446f88de 0x2e3c21d800e8d33) (w 0x1cf62128c968e23 0x1dd6427841f1f65 0xd0243fca470735 0x1f843f7488786ce)) (q (w 0x26ce00481249223 0x91a4ddc9ff0b59 0x1a3c44e49ff8622 0x28e616a866c913b) (w 0x2c0244ec89d113d 0x219244fc2f1164e 0x3b342da486582fe 0x1c403586f8948f)))))))))) (q (q (q (q (q (q (q (w 0x29ce05f81be94d7 0x264a023c1db008d 0x1a3c377490d921a 0x274e27489d294ef) (w 0x227a026c04d17f1 0x141c64d489f8dc2 0x2a5e3638bde950f 0x3bc214fc29f0175)) (q (w 0x107c4d64a9f8dc2 0x2ac608d8aec935b 0x54a4dac1171369 0x1bac0244ab98e62) (w 0x26ce00889b295ab 0xfe28d803f0a99 0x382576c56b1ccd 0x2b4c51f40e1817e))) (q (q (w 0x2962177c2ef13e6 0x24945be4a3f80ee 0xd644304b018fd2 0x4047de48939126) (w 0xdb41498eda966f 0x2cee27e8fc086db 0x340a252ccdf0949 0x9420b4b7d83aa)) (q (w 0x7ec2b98ba6882f 0x2e6e0888336971f 0x2e8e2f38a7b0815 0x2e8e5d182331f1d) (w 0x178a58bcb171655 0x15ac4d94b2b9dda 0xe6a5d3c51f0a36 0x46c45f4bb185b6)))) (q (q (q (w 0x13ec2334bdf8216 0x12144c94beb8836 0xf9c1f186b10556 0x343a5b8cc5516e2) (w 0x3a7437c4bf981fe 0x4e43ae4c0995ea 0x303620a844a8ebb 0x30ce2b1856f1009)) (q (w 0x3c8262ac1730385 0x16441e94c758daa 0x297e0f98a5e87a7 0x2be263dc1ef1dad) (w 0x1b1c5c34c7f8db6 0x26c61aa89b0970f 0x3582596c5691659 0x4c6f64c93823e))) (q (q (w 0x326e3708c16992f 0xbba2bbc42f0aed 0x3e418742ef83f2 0x2da60988b68861f) (w 0x37da43fc38d10fd 0x4b42ef4cb18976 0x17760ee85dc825b 0x2dc22efc1d51edd)) (q (w 0x27c2324b6396c6 0x226e30a889a96e3 0x2892603c38b180d 0x13cc26449c39386) (w 0x2c4e13e8b1289e7 0x332634f853b0d59 0x10a285c6e50a15 0x124419781a90532))))) (q (q (q (q (w 0xa1c2ea41a98926 0x2db65b682588923 0xcfa49ec3931279 0x2cea1b1c36506c6) (w 0x43c28e4365816a 0x167c0ef8eb69677 0x337e3478908999f 0x1982681c5931f4d)) (q (w 0x37cc261864704fa 0x209434c826b144a 0x130e302884f0a0a 0x172234ccbb90ee1) (w 0x32625dcc5c50926 0x75c5dd4d07822e 0x4047494d0f80ea 0x1d443bb89a91a82))) (q (q (w 0xd0468cc7790ff2 0x34763678a869a37 0x15326a0c57318d5 0x31222b3c1750ace) (w 0x15f40d14d558ac6 0x36065fb8f809ac3 0x3d7a6c2c2111259 0x1c37c87011a92)) (q (w 0x368e2b1894c800f 0x1d726f6ccdf1209 0x10f4232475d83ce 0x37de16d8bba9be7) (w 0x38c60a68f5502a5 0xb4c1c5862f17a1 0x11b45798a6297a3 0x298e6c585890b0e)))) (q (q (q (w 0x31a26c5c50518e1 0xb841cd4e338da6 0xdec1888c909c6b 0x39760988ebe9c8f) (w 0x247c48d8a7d067d 0x398e2738a5894fb 0x2ba2179c2ff05e5 0x12fc5124ae983ca)) (q (w 0x39b66048d489ccf 0x37c2737c54f188d 0x39526f8c1d5071a 0x39560ea838d0ab6) (w 0x1a24345895d168d 0x1a0c4fe495d9432 0xf246b649fd8fb6 0x144c4ad42cf859e))) (q (q (w 0x1bac7bf4e938b0e 0x2a060598a809d47 0x138c62fc55b18bd 0x133626685b29d6f) (w 0x16d2089c1131889 0x31162ad838d16c6 0x155c2d684850d51 0x17a41178612890b)) (q (w 0xf2438e45e98bc6 0x28e63158a388d53 0x369438085151a4d 0x31160ea8c449d7f) (w 0x82a151c2a31615 0x7946b34b0b80a2 0x2c245224ecd8b3a 0x143425b83709613)))))) (q (q (q (q (q (w 0x20407180db092e 0x3ac42004371817e 0x2db2758c6e707fa 0x2db611f877d0eaa) (w 0x3832768c59915cd 0x291444e4e0d8b32 0x38162828e04948b 0x1a8a1d4c3a91139)) (q (w 0x2641ae402b8056 0x369a76bc15f02c2 0x1c9c08288010792 0xa410f87470e8a) (w 0x2b4c1778df48e4f 0x29342d088e885df 0x66c0cf851c9003 0x35e06b84c88337))) (q (q (w 0x65c47480cd11e1 0x36426440cd8ad6 0x1644788659058a 0x1e2400a81b500b6) (w 0x78406280cd1506 0x5d405a80ad0336 0x35e02980d680b3 0x35c02f84b501c5)) (q (w 0x71415e82c10572 0x1e240ba801500b2 0x7840668a83034a 0x3140cd80ad016a) (w 0x3362b58a9480b3 0x16406bc80111e1 0x16840e14059816a 0x5cc47880d99bc2)))) (q (q (q (w 0x2cc43e80590506 0x66c06688e9018e 0x70a02cc0b503c2 0x64405a81e101ae) (w 0x1640878789017e 0x37844784059815a 0x166059887d00b2 0x27cc17d83cd18a9)) (q (w 0x5560aa8ada81af 0x23520c8c31313fd 0x66e1ab8903181e 0x30820d2cb151139) (w 0x32940b041b58112 0x1a3c0cd42b98616 0xbee09b8f8e8337 0xf347584313836a))) (q (q (w 0x19661a586e71666 0xd2c32c8c0f10f5 0x3e3a32cc89d1c9e 0x3cc23c4c11f021e) (w 0x91468d48018dce 0xd0468c88f090fb 0xc2c098824513c6 0x225646f88950066)) (q (w 0x2252474c24b1455 0x393c40086030d1e 0x2fe232cc6910cb2 0x3b02400c93d149e) (w 0x12e43da46598cb2 0x15a42bd86790cfe 0x17dc64d889f0c6e 0x265443d86e700da))))) (q (q (q (q (w 0xf6c3478efe8f6b 0x66c32c8855181e 0x1a4444a46599c9e 0xaf4105487b8d1e) (w 0x26c413883fb00a2 0xc8c190820d06ea 0xc0c1aa86e70616 0x2652105c0ff0c0a)) (q (w 0x82c3b8873118c2 0x78c434420b8392 0x27b4400420b8416 0x78c0f68869107e) (w 0x1964105888d0616 0x82c3da42bd8336 0x82e15e88d30cb2 0x3cc4105860310f5))) (q (q (w 0x66c72486e70416 0x3b04442889c8417 0x2b42105ce4f0416 0x21f215ec729123e) (w 0x164c2b346598616 0x1ed610588fe8acf 0x474400c56f12fd 0x4fe09f8936907f)) (q (w 0x38e243dc43d08b9 0x13140de487d81ee 0x127c32341bd8382 0xbf45698afe910b) (w 0x11d2178c1e305e2 0x27642d7488d8062 0x12e625c850c912b 0x289c3c6868514f1)))) (q (q (q (w 0x25fe3428c0a913f 0x3e3a4caca230a65 0x12e24d8ced31506 0x2cec7c74497892e) (w 0x348c60444b998d6 0x27fe28085ca93b3 0x24ae34f85871255 0xc82511c38b0ec1)) (q (w 0x26a477a497f92fe 0x153c5424a2b842a 0x20ac0a44a2b9456 0x29e63808a629057) (w 0x2d0a54ace3114c5 0x249469b4ad18ab6 0x315a56dc6230fd2 0x1d45dd4aff8616))) (q (q (w 0x28f62c38a3c962b 0x290a599c34b1791 0x290e31187e9124a 0x2cca5e4cdd31921) (w 0x3ad2599c89d0242 0x39ac1904c218262 0x1dec3b88d4d0682 0x2d7264dc30b0262)) (q (w 0xe1c6514b5d818e 0x24943c98b6e9a33 0x2dbe1c5872b0e62 0x296268dc3c71c8d) (w 0xe4c3584d37886a 0x38e617d81609b4f 0x14ca56bc2e115ad 0xdaa723c135086a))))))) (q (q (q (q (w 0x26ea0b5c16b0d42 0x1bfa1b5c5510d3e 0x374c09a89bb8052 0x34b418f83211c02) (w 0x1df43b98a0b0682 0x3642505c30b1972 0x6441a14d919542 0x208a0c8ccb9067e)) (q (w 0x952411ce351c76 0x2d546b142558616 0x32e43be877316da 0x8a26b1c2150616) (w 0x2b12114ccb90722 0x2b6a562cac91baa 0x24943118b010ba2 0x3ce079889c8ba3))) (q (q (w 0x1df412a8b550f99 0x38e23e6c30b1972 0x4660f38c230232 0x302a08ec11d1139) (w 0xf640e14a07940e 0xec47d843d9818a 0x4340b883d919ce 0x6840598ce6821b)) (q (w 0x2b4443841a187b2 0x21c630a88f911e6 0x2ea564c2dd1575 0x2ee07180dd052a) (w 0xa5600c80150e85 0x1a323a1c1fb13fd 0x2c6a346c5d30fda 0x32e43c6872b17da)))) (q (q (q (w 0x37f441749ff839a 0x9a6134884697db 0x313a090c1211139 0x532627c5870aa6) (w 0x6163c58729030a 0xa526afc7951abd 0x22822bdc5690af6 0x20d45034dd58416)) (q (w 0xc7c3b787730fda 0x243c551431f870e 0x328a503cd05121f 0x1d7a3b6c6ab0eda) (w 0x363c333866d055a 0x26a4492880f1bca 0xab631187770ef2 0x37f607f8e871279))) (q (q (w 0xfc42c8c5910529 0x22723a1c7430b8a 0x26742324e39869e 0x136c34b8f8f0116) (w 0x25c42dd85b90066 0x3ea226dc609069e 0x218c425893d12d2 0x16ee1c6809f013a)) (q (w 0x106c25e85930529 0x350a4b4c46708ca 0xc2c2dd89690b26 0x22c430484db113a) (w 0x3b0434788751f42 0x136e347890319be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,178279083316243392578520743945),(2,1148554809278431389),(3,32154296157679423409373186054131757113508085415940),(5,900821092691943571),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,139647775719556),(16,1261025489527685125),(21,262470492037476336092465086485),(23,515044718533180521813973803150),(25,2080933),(26,7674732831760427630725),(27,66800826099900788803485832),(31,67103500542402082072862854),(32,64987400661665223802011784),(35,2535563673064448460008581669003281),(36,1153054010859167904),(38,1612459097478021127),(44,1026907036435193956),(54,1139536063473451095),(61,2292152471877090238220027570757657),(92,108313439240333),(93,515044717463179285298995593348),(94,1216014784571498502),(96,36391186522030295863961056291794813060),(100,837764099563708551),(102,986391683225854100),(104,1000287590675154022842518306838),(107,549703714644382321117173522574),(108,77076658727187332730142862),(112,7674638256168252833927),(116,1033125767164584837124),(117,129660319644891343849947155),(121,84672462872628),(131,9408924951217557602461),(134,631416522096983577911708770449),(137,5903665252851260727429),(138,77078356079875580388155545),(140,828761847507353745),(142,10268876852),(144,10537312308),(150,328790262736429063),(159,1013428127551529107),(160,123709488177287),(170,6789217054780443140229),(181,68627115231416724649671504049622712338),(194,1020090702294815356998461366294),(200,93695662009124756369096708),(205,1121502420355907656),(206,122609909424262),(208,42373645526096368761749253812720402577),(210,1153058405080047668),(212,343039356096065244229504787093834630758533),(214,7674638251220450508936),(218,905324690909896839),(219,67404108418090684514402440),(222,932349587209011350),(256,8302034753246343667857),(259,10773348927599102173188),(260,11363757328497979400217),(261,136902150586440),(270,10773132750418941878276),(271,10773348923201055662084),(272,7674552683927042113669),(273,14315123789751604518916),(276,309517048606306346713332465668),(280,1085495068914524333),(282,810742502202318980),(283,1026915284316102788),(284,14020088508101261893661),(285,1026919682631049348),(289,3468379744108309454855),(291,262463237744544753136515039236),(295,11678318759),(296,117661167575174),(298,15975173135897138208809),(304,1008912431551160473),(308,8855337954478413062225),(317,3910998008641286946860),(319,37783101282014371338551316),(321,102266259734690),(324,1400675013006532637),(326,15385147558008279416877),(327,126034501461787381667758092),(328,96718677764131257546350633),(330,14631420108),(335,918838238302544004),(336,139104932864184),(337,130302598029444),(340,1657386790648406055),(342,1000349550337257283003001471029),(344,7261379967204795688013401380429890),(345,1860040527677186086),(346,13577871053488552017967),(347,11879637126),(348,93094077232805634652995637),(350,154484739481622),(351,999920074092650643),(353,16108085391),(356,122113314174702018139258909),(359,11806425167262682308633),(370,277330607474187983474303238160),(371,277330607695589446404865884176),(375,4462608014786254092587878518456456),(376,72845898068465885713244308),(377,1085469776657268881),(381,84122774061188),(382,1085473625552068770),(388,39881545949709296881284768027238563976),(391,3209972179399069605907),(393,7416419867933875036292),(398,8117288054694178087052),(399,37782916814576383022219300),(402,13490135173),(407,5111711971772587458231506138464396),(418,29319661174411294348271641),(422,101715093651496),(433,170428396429334),(434,7564070381717485133959),(435,1711436585126035507),(436,4612194980714644938788),(437,4612122919274396909628),(438,105016045478050),(440,4868332962466785707417612168863879),(448,1711436584052023325),(458,93695662018141302076833814),(459,307041168527758110209454997532),(461,11806479192864883712017),(465,1139514621251829917),(468,139101174472756),(472,851279847053607069),(476,7084410015749225414812),(477,1121528813736173752),(478,1135012671898681500),(479,9408974489714014150812),(480,1135011022027219100),(481,3210012724991264759828),(486,106115691282594),(487,1148524020670759074),(488,869295893421146248),(489,140204712927451),(491,71115989949248703876587916558055243805),(492,9408839372927153684625),(502,139648245604380),(504,1153045214430617760),(515,32039855025575894636969988),(516,7379206589574336405571),(517,887298196832829572),(518,896305396087570564),(521,15238487838344264359961),(523,1459208065542299657),(524,1459221259950268420),(526,9335083938325132976273),(529,1044961021121699973),(533,1026932878649892996),(544,117661570236615),(545,633897844408075202315341512864),(546,117661570228358),(548,11363649242107861958661),(553,34155733401252737667211269),(560,41875550220003123045443992934264668325),(564,192420978090061),(566,15053020595190753755202),(567,1135030266232430748),(568,923326993851793540),(570,932334193106534532),(572,77078319244940828349309135),(573,986377388634980484),(574,139104395993241),(578,114860939934234693262360653),(583,126035128835749417312296977),(584,13134568224772871036973),(587,8855513638850856026253),(588,940937797626638517488289628182),(589,1932092070642745363),(590,108313439338637),(592,7416419879479216906373),(593,9408979013654069641373),(594,584376917663376681140430995624),(598,1657386792527716400),(599,93394131737687874263891990),(601,255944016192933683448195731963161951149980252639535126),(604,120959769223302),(609,348491351827690944771328031123709822967977),(614,12986944728737727979552),(621,623997044287553257118916378696),(633,72846562295392469364818062),(636,1013429776953229513),(645,9187564039927376380049),(651,1148550411231920273),(664,1540298698364862486),(666,15237433991083321770006),(672,20771459314105104266954791054062305288),(673,101709120864280),(674,124826092304153396034289690),(677,1148554260529291457),(688,307041169708493860410606764060),(690,1153060607929073883),(691,15101288605),(694,139103120875677),(698,1139547060267884750),(699,3579060206902842753046),(701,16980353230),(704,9408979024647776108616),(710,32040039506532928642973762),(712,1148541615004565708),(715,1148541614803255489),(731,14905446628856175140881),(744,15385251158945677746236),(749,14698127508),(750,29319845655362830996938769),(751,58492522465415955934092620724578033693),(756,74962256316237808980754565),(758,508965587604021296),(761,1860047125082587199),(775,3726571104149061410857),(776,1376296),(780,9445872500151751557277),(782,623994324093810174514053849224),(783,139654084812974),(793,13429734148748914237484),(794,307042076661112988414421516332),(797,1085493417432424617),(799,9445872508950931841197),(801,633901773121683409897151283360),(802,1135039063399170220),(803,1135037413527748780),(804,1121528813467541688),(808,1648379043718479918),(812,454892702174224406),(813,1143998422354206773),(814,123708212748441),(815,131957436039342),(816,139654017433774),(838,36876222449883555029352498),(843,14765432979),(844,11400231966485950660616),(849,262470492037476336092465086468),(852,14352044306644888666156),(855,15385147562958698979373),(859,10920981434130827100196),(862,1139534413132136472),(866,68457533957671618096112140413527310342),(889,1751936540138848260),(890,250084442072927238925756735520),(891,1769950938648330244),(892,1787965337157812228),(893,227053312294950),(894,126033542186047456325828627),(895,1823994134176776196),(896,1842008532686258180),(897,3121495),(898,15385147558008749203476),(899,423386198627917846),(900,3514653),(901,1445717610041311280),(902,5172611206156221633643797888123037),(903,178283314408939000453610389508),(904,8043748802220925706402),(905,3252489),(906,3350793),(907,3350797),(908,3318031),(909,3481873),(910,1751958533056086060),(911,1769972931565568044),(912,1033125766064871882756),(913,3252501),(914,88514981232656),(915,421967749281364226408571249602037341683733),(918,3449113),(920,3514649),(921,3547417),(923,3318043),(924,2629917),(925,1866112920293351043608965686657036),(926,125909182554260),(927,3547421),(929,77380661308244732228640913),(930,3252517),(932,3350821),(935,3449129),(936,3481897),(938,3547433),(939,262472305979671133941301526556),(940,14499618272979467206722),(941,1783483730447679532),(942,828746454008995975),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,1638472),(949,4611978786491584528416),(950,4612235516959581970452),(953,3547445),(954,9298280541413594374345),(958,3547447),(959,1878068121400131634),(960,8191210140627239051399),(962,1802261),(964,10537312390),(970,3547457),(971,3252549),(972,139651466821732),(973,1463728157374275628),(974,3318111),(978,3449161),(979,3481929),(980,3514697),(982,1715938534814793778),(983,16711680064),(984,14610298737421724516418),(985,1544801748974714930),(986,131954348261448),(987,1153060609002791112),(988,15385039458423552778281),(989,2271892346101135253292025345753104),(991,29319919527919614859411478),(994,3514711),(996,51177427936563469212387987540404125700),(997,51177306242105847302383458256748167174),(998,71946615422697772792056404920250810372),(1002,51177427936563469212387987541813526534),(1003,1085493419378811016),(1008,3514721),(1009,68916188137913341705371796),(1012,3416421),(1013,3449189),(1014,3481957),(1017,9335174022963675234504),(1019,170427859410966),(1020,3481959),(1024,123708817088660),(1026,136354073264332),(1030,4169459615997574381606),(1031,3481969),(1032,1396163716797767705),(1034,1010270297401675909507230244912),(1035,4612194980714644938793),(1036,122060220211335),(1037,1148541615004549255),(1038,140754468700333),(1039,9445872508401713119436),(1040,565269),(1041,37783101282021518969380881),(1042,8892344063958369771656),(1043,14508622630536774728990728),(1045,148568824826174063128862687240),(1046,1153060608935755996),(1049,15790975927630359339028),(1051,1148557009308385505),(1055,1013422629590573209),(1063,15101173961),(1064,17249050849),(1074,86321931657268),(1075,14765432989),(1078,8264843959344669401113),(1080,623994321104874625787826085913),(1083,106113812078644),(1084,366468034729754582889110405137),(1085,8560226112736668975239),(1086,144295842390971137499199812168315419279364),(1087,37782916774043986040168465),(1088,51509734987502575367690101888523583492),(1090,1135037413527888044),(1091,114859390407724804742627350),(1092,17114595424),(1093,101715093749800),(1094,7637681711578803675270),(1095,55616233081574214498517032),(1097,9298280511169976664088),(1098,309514329740872973494287368224),(1099,250093206785087918140614320157),(1100,6789090951241090170896),(1101,14020390286112150470763),(1102,1474612),(1103,6510963000425403027725480324497428),(1111,141303955292224),(1114,106389641527147772022104089),(1116,37781330218939061262123040),(1119,136349240836228),(1122,19647258416744840498020384),(1140,3468379737511440883719),(1147,7637744768020833730696),(1150,1860038328989589542),(1152,141303955292272),(1157,34155733495852522185310281),(1158,465523892186404555211658022938705217830956),(1159,10367579129515149041681),(1160,2924897),(1161,9408852908468268966048),(1162,34156213174253781957345348),(1163,28412966809682178847457300),(1164,28412966809682178847457288),(1165,3383639),(1166,14765236377),(1167,3383607),(1168,2287567419519688425480),(1169,2287634973514098982932),(1170,3416445),(1171,37783101264009320020279328),(1172,37783433354953239219109968),(1173,37782916796576830470152224),(1174,486444288314777636),(1175,26297162157915840696205332),(1176,3468379716618840866835),(1177,232759023736076107084845989908),(1178,170428463489046),(1179,1013428127551529110),(1180,13490364549),(1181,3121521),(1182,11363757328498918924313),(1183,11363568183911840456729),(1184,1013411081497002120),(1185,1612350795784314959),(1186,17247993920),(1187,3416349),(1188,2892061),(1189,1148557007965921468),(1190,14765432985),(1191,136350247157824),(1192,3121473),(1193,1148557007965921461),(1194,62569032400989367489888392),(1195,9445854489600122683432),(1196,9445602261634590720145),(1197,29319919527919614859722784),(1198,391853304453603350),(1199,9445872431974513549353),(1200,1153058407294894249),(1201,1062975419631304873),(1202,2892097),(1203,279803768797938281253037219872),(1205,2031831),(1206,2031702),(1207,1603350194404761668),(1208,1153058407294869673),(1209,1153060607929073872),(1210,140204712927420),(1211,37783433377478384651042854),(1212,2629943),(1213,1153058409979388088),(1214,869296994543542434),(1215,940927521757171778295085572116),(1216,936859236700397701),(1217,9408839379524223475862),(1218,9445818456959310438560),(1219,17047691350),(1220,2039894),(1221,3023207),(1222,136349710721076),(1223,1607847196626649136),(1224,1855536379099480096),(1225,262470492037476332793191841836),(1226,29319919527919614054105110),(1227,103366442524819),(1228,309519165960660268824102510624),(1229,9445881489759491457177),(1231,1148541612990840974),(1232,15385147566807594008612),(1233,1261055726567235592),(1234,707149264069992583),(1235,16979828884),(1236,3416373),(1237,29319919505397767626555414),(1238,1031445274437066899),(1239,77380587588826831726772405),(1240,8117414157133615865990),(1241,810733705035423879),(1242,1013396238090027144),(1243,3383655),(1244,563012082606710825),(1245,14942159957622517809158),(1246,1153061707440586905),(1247,125908846977172),(1248,1153060607928737949),(1249,633901471333153050184327495877),(1250,703187724824897537175839735820),(1251,26296534932603932594405401),(1252,309519165702432888233877053493),(1253,1391681012522254396),(1254,112713432014996),(1255,1445688469291941908),(1256,905307647808536721),(1257,106389641527148872808505361),(1258,1855518784765788192),(1259,4612235510912603635741),(1260,65969876568185734030741041998471602201),(1261,279804976653788186214161260582),(1262,7416419867934143488133),(1263,2629929),(1264,19647258416744840497987604),(1265,127558718398628),(1266,37783433282875301464260644),(1267,37783433305389451108974621),(1268,2892105),(1269,29319845686892427106058248),(1270,900803498021822473),(1271,13208323652227797712937),(1272,9298240004618901356740),(1273,869296994543485073),(1274,1139514621721690274),(1275,1787965337627713540),(1276,9932873797),(1277,37783433377471237355864141),(1278,1589839394113216572),(1279,8437762201607201129485884954189846),(1280,37783433305410893599178784),(1281,169328817643556),(1282,11990861078954968186946),(1283,34155733486817281222803473),(1284,1139538264443166921),(1285,1072088114281993257530836820006),(1286,1603336997244936233),(1287,2810167),(1288,10920927384338698674214),(1289,37782916796576829731733536),(1290,29319919527907518889558048),(1291,9445602257235134111805),(1292,391853303111426070),(1293,19647332235247982129446932),(1294,12987016787981905764384),(1295,37783433305411993916112928),(1296,9445818464106941382829),(1297,123617277219031559224901678),(1298,633901471333153050184327495884),(1299,37783433354935644281241632),(1300,3468379744108309430294),(1301,15385147562956551528489),(1302,14020088513050473668653),(1303,34156249986663390040768556),(1304,24181209932205710035435528),(1305,9445602261634255175837),(1306,12987016787982039588881),(1307,10330613552982870114321),(1308,13577366650331427348521),(1309,12101573072442572193800),(1310,1540284404982276118),(1311,24181209932196912868540433),(1312,12101573072442572193860),(1313,15385147569556373078084),(1314,869298643609600052),(1315,29319845686869884097708052),(1316,34156213124709237045723168),(1317,34156139337732942207516704),(1318,17114554525),(1319,2531609),(1320,32644723813294625893433412),(1321,89464680070542517336350758),(1322,26296350424617603303677960),(1323,101167217877140),(1324,24181209932196912868540424),(1325,1657456611449118793),(1326,900799097895395409),(1327,8117414155484079988869),(1328,1265564827779727392),(1329,8276094665860639745236720230613024),(1330,12987070831177568067609),(1331,391851653843959830),(1332,1261030437799796743),(1333,14647043593583743614985),(1334,19647258394216945212899336),(1335,19647258394216945212899348),(1336,7895913613911538196614),(1337,8191075029339883053191),(1338,761877),(1339,9482761497898112516288),(1340,479138344104290253687573984152316280881156),(1341,127558718095493),(1342,1860034479557951510),(1343,30528587007530124731269128),(1344,72845455256526777952116878),(1345,990895282853224595),(1346,126035128835757662777286697),(1347,1153061707440529553),(1348,125908846542981),(1349,86321730322579),(1350,62870046267194771252543621),(1351,4868332964281059952614886513688712),(1352,14020088513050473963580),(1353,72845455238512379174199438),(1354,3925312291963820732886496538083328540830539796),(1355,140204713058509),(1356,12987070831176427577376),(1357,999887088206897294),(1358,76773578668008140660080656),(1359,9335137989766461898914),(1360,14020088513050473570349),(1361,12987016787981905371153),(1362,7416419872882147139732),(1363,11806353092076122742801),(1364,2398355979149968146454),(1365,1144044063294783588),(1366,1144024262353690649),(1367,1603402420871536661),(1368,10268778629),(1369,139653078032412),(1370,16979828757),(1371,1661854653530554376),(1372,1932061834005872648),(1373,11806479192864883712025),(1374,15385071001762416197637),(1375,9445818464106941358256),(1376,196819964026950),(1377,1860047125082587158),(1378,633902376256387107658237477009),(1379,16980385988),(1380,96718677764131256136867865),(1381,12101573059248230899720),(1382,7674638264415596716168),(1383,66497856833787026402869393),(1384,309519165960682786820964196377),(1385,869298643609600157),(1386,1085491219013312672),(1387,34155733495845923638968337),(1388,828754151395762311),(1389,15385147569556372815908),(1390,77077913200372033191690400),(1391,77380144799411770892746909),(1392,1153045213423935648),(1393,702645111263600673),(1394,11364347410004689985577),(1395,9445818456959444705440),(1396,1153045213625295005),(1397,828750302635278469),(1398,986376289861664908),(1399,101165808427141),(1400,103366442524825),(1401,123314603042287727034376258),(1402,10330361346456203501573),(1403,129757741490309),(1404,140754468741308),(1405,139103321989308),(1406,104466222637213),(1407,34155881083301065054822429),(1408,15385147566807593812028),(1409,1080981571735781447),(1410,13154820249),(1411,37783433377477284535599152),(1412,5213094309532466498055125240782984),(1413,11678310537),(1414,1013430327111630998),(1415,1144046256411516969),(1416,74961075566961964667256977),(1417,1135012671898640540),(1418,14508622639543973983731729),(1419,1080969473349263401),(1420,196819964174377),(1421,435607954930828453739312696836582212288518),(1422,8781650092015966797969),(1423,905324692319305875),(1424,77379554359465331444252834),(1425,13577312604387119865903),(1426,16980385940),(1427,1139516821281816738),(1428,12654826762671814287367),(1429,1062977070777974990),(1430,1153060608466002139),(1431,9298059818841827450941),(1432,139103321890969),(1433,1121502421094473780),(1434,9187491980684071280797),(1435,14499438108649850052614),(1436,11806425149670160670752),(1437,14765236371),(1438,3023129),(1439,170428463259667),(1440,9445872508401712857260),(1441,309519165960660268822827343897),(1442,16980025501),(1443,196819158614057),(1444,1148557009174118593),(1445,7674777890300112208007),(1446,140754468577468),(1447,1153060609472446652),(1448,16980222153),(1449,14942159953224739758086),(1450,1396163716596441095),(1451,139652608147660),(1452,62871559003799854209179781),(1453,9408924951217557602464),(1454,62568405198181712555810952),(1455,9335065917328412975266),(1456,12987016787981905797152),(1457,517282369375186869726752533728843304239136),(1458,1711436584052031547),(1459,1148557009039663292),(1460,3468379719917845553172),(1461,3431418694817707868166),(1462,1950086129596571684),(1463,10367633169960086642720),(1464,8560226109437932544153),(1465,1148550409084174481),(1466,1459210814321369092),(1467,195720318328900),(1468,1153060608667033781),(1469,168797668150216573936684183442075429158916),(1470,4612235510914549817373),(1471,1333088032240345093),(1472,693269394247027544480156811270),(1473,1265537886321950728),(1474,14508622630536774728974344),(1475,1148557009375166637),(1476,77078356138407532808282274),(1477,8892262985418631422092),(1478,1148557009375428796),(1479,1153045213155139729),(1480,122113314174702019414401056),(1481,1148557009375109293),(1482,17114792022),(1483,1445681871416770568),(1484,1116978477883990077),(1485,103366241058963),(1486,1950076232515371016),(1487,1932097572630560800),(1488,71946615422696261560994911438455848964),(1489,8560320674032574939270),(1490,139104865722574),(1491,986396082614501511),(1492,1117025213370474697),(1493,125357748551812),(1494,623994625845600194305648066696),(1495,86),(1496,11806479192864413949969),(1497,2941239),(1498,1540278906215669779),(1499,29319919527907518755242016),(1500,1153045214564819104),(1501,14508622639543973983731720),(1502,13577366650332836921392),(1503,123709756670112),(1504,8855446076609772716231),(1505,12987070831176427241489),(1506,12987070831177568362525),(1507,29319919473846178935898120),(1508,1000287590675154022842249773078),(1509,11363757328498919055401),(1510,37782510824075524149846038),(1511,1711436585126076507),(1512,37782658519626953905217568),(1513,4612194975767178092576),(1514,8892375589155761168519),(1515,2398355979150169473046),(1516,13154820243),(1517,1117003217700716560),(1518,66498484090639526938181777),(1519,136349710721158),(1520,2089046),(1521,828761848916754589),(1522,1753174),(1523,6493974569610130817159),(1524,16711860310),(1525,1085495067304075400),(1526,1715962174986035298),(1527,13209309964186497179680),(1528,13134644785966536564809),(1529,1153060608130384072),(1530,110629920867952385094893614),(1531,170428664791087),(1532,10330415388002196004872),(1533,51509734935509093607023667548965191684),(1534,196819158704207),(1535,1765472634030112814),(1536,62871706577752443885592712),(1537,7674638256168252850309),(1538,1117012568382750917),(1539,11806479192864682352657),(1540,8052809885368284702762095335383058),(1541,14020088513050138124341),(1542,12101519019901194911749),(1543,1121528811856863416),(1544,905324690909896837),(1545,47833453740057),(1546,828750302635278483),(1547,1153060609002873052),(1548,1540298698834763798),(1549,8301904129062719357064),(1550,13577312604388260847633),(1551,4169450602750603173905),(1552,10330568530181004402708),(1553,101165338599559),(1554,1612350795582922825),(1555,77380661380308926490812592),(1556,30528992813381748808515604),(1557,828750302635262087),(1558,37178048044889095121666070),(1559,309514329740872988338164072470),(1560,9408924951217289167001),(1561,136354543149262),(1562,62870636653085369849487496),(1563,34156213124698791014170662),(1564,55616491367525793297211525),(1565,1013430876330262673),(1566,1540282755446284310),(1567,77380661294719091550208157),(1568,140204712665245),(1569,10810269458237556883522),(1570,63145470000283397004500115044417675293),(1571,1802309),(1572,15369732297),(1573,77380144848956865694474416),(1574,195720318328868),(1575,3579078225696647258134),(1576,3579082731498988896278),(1577,4612122917624860639254),(1578,8191210155471317213326),(1579,279804977834402324929709416477),(1580,4612194980714980483113),(1581,1878069771338743868),(1582,1802373),(1583,12987070831176628543513),(1584,10330568523584135995417),(1585,10330613566177009647636),(1586,9445881516150320775343),(1587,9445881505701805949078),(1588,9445818456959444811977),(1589,120959769223301),(1590,128106527760532),(1591,9445881516150522241214),(1592,1148550411231821977),(1593,75264524633086273017675908),(1594,140203907473601),(1595,869287647083937940),(1596,869295893421129864),(1597,1013423728363749521),(1598,15369576596),(1599,139104932864188),(1600,1153061708313141438),(1601,1153061708514320574),(1602,139104060145821),(1603,1148557008569901229),(1604,139104932602013),(1605,9445872482559229968537),(1606,2039875),(1607,309519165702428384634585186336),(1608,2398355985747843219478),(1609,8449347462419258081413),(1610,1121523865665151129),(1611,77380661375799826956157078),(1612,15100780692),(1613,1059714456471250064457295142932),(1614,1080994217999245484),(1615,1153061707440685213),(1616,1153054010859290831),(1617,169328817643540),(1618,1387190602873348146),(1619,106115490029721),(1620,16979828889),(1621,11806208975238779346969),(1622,574459795051856895719146324103),(1623,138554573168781),(1624,4239536171769933726358021562695837),(1625,1148541614803345562),(1626,1153061706366836926),(1627,1711436584522055740),(1628,67),(1629,1135039063399170237),(1630,1712333),(1631,2695489),(1632,1153058409375342745),(1633,72845344589573134576918664),(1634,9298240004618901397700),(1635,9445818463007429746864),(1636,1711436584253612092),(1637,1117020815994978345),(1638,11806353092076257116189),(1639,9408825870374407446678),(1640,64987400661665223802036359),(1641,8892375602350102446216),(1642,125907571515539),(1643,1148557009375502556),(1644,1148557009039925468),(1645,140204713017569),(1646,887310291930628229),(1647,16913473660),(1648,11806479192865823432736),(1649,1585320401457225760),(1650,99143871148963304418385990),(1651,9408654724793481052317),(1652,77077913146324988097437841),(1653,51509734935511209227198982651962769412),(1654,76473007604735746594119816),(1655,8818588620008420090052),(1656,34714098371530974360876913147404806476809793323014),(1657,1013429776953188487),(1658,1860038328989499417),(1659,1116979029519540358),(1660,9445872497404113436834),(1661,13154590867),(1662,9187383869000824160409),(1663,13134644792563807461417),(1664,6789090952341408063624),(1665,140752589643936),(1666,10330613552982870097937),(1667,15100780697),(1668,106390084321065883868069917),(1669,12986944727637813633041),(1670,69218419633349396719222920),(1671,19646815640837277326950417),(1672,131957302001805),(1673,7674633757517434462344),(1674,614079015092344711674588217492),(1675,8892402627796626940069),(1676,1387177409069359124),(1677,562985691508899862),(1678,1148554809278275729),(1679,136901345706137),(1680,9150490364358582894632),(1681,1540282755445891091),(1682,32040076422541273222185026),(1683,1540278906820042774),(1684,3726634156192440827926),(1685,5172564160201938812955371760664718),(1686,170430141087763),(1687,119988322697587809748828164),(1688,1116971878934913053),(1689,140204377366732),(1690,13577312605487772540976),(1691,215425748045417224110983938055),(1692,127558718234757),(1693,12101501009351378804804),(1694,1860157077788606486),(1695,17114005528),(1696,123708548292741),(1697,1144038015041675465),(1698,7416460411875863240837),(1699,864795044384989340),(1700,119687567288493311217205314),(1701,120959769190533),(1702,1396163717401845785),(1703,2535563670948496279326199803977774),(1704,170428463489065),(1705,309519165997544756919495245870),(1706,125909182669001),(1707,8301904129062719258757),(1708,6789122481387425939592),(1709,1477228511902638148),(1710,1860038328989302809),(1711,1950163646374445088),(1712,7563885732483294199948),(1713,130870131137938629264220189),(1714,188022797295635),(1715,1013431975908999325),(1716,10773132750418941878293),(1717,15089914069593136472110),(1718,11806353092076257017881),(1719,262460819671553603842240454660),(1720,1072075721021279122924192833544),(1721,1860034480363347990),(1722,3726557590600124866568),(1723,828750302903738518),(1724,6789122479188201316487),(1725,11363649245956354228265),(1726,421967748591690495735579832242329492824068),(1727,129757741613093),(1728,51509734987504993662127755057839620100),(1729,10920927390935567114248),(1730,486444288314810409),(1731,70125372315538792245166215),(1732,114860570999345522087223366),(1733,1148550411231764633),(1734,15089828501747556081668),(1735,1711436585125765173),(1736,4237311749177297981555786200275051154778791982),(1737,13577312605486631493677),(1738,17613731421256547063769279142847102980),(1739,96718677692073663508422681),(1740,122105677222655503525879852),(1741,9408911458013143376062),(1742,125908846616709),(1743,196820836663334),(1744,1860038328989589545),(1745,123709756448921),(1746,1787976885251268612),(1747,14020088505352482889757),(1748,196819158556719),(1749,12987016787982040137801),(1750,869295893689606294),(1751,999908529421893767),(1752,1657386791655301168),(1753,1012738318503120915942388940804),(1754,1765446242529656878),(1755,1711436585125773371),(1756,12986944728737795022865),(1757,3300664114626700120080608254662740416550551556),(1758,1010191111911895880212456988738),(1759,1711436585125814331),(1760,1245208),(1761,1333091880732368901),(1762,11363487112520941248532),(1763,7305658333200229924999),(1764,13577312604387119996969),(1765,11363433064927097757716),(1766,139100570427549),(1767,7261949488229296514077669797855248),(1768,196819963920425),(1769,1819512527936544812),(1770,1121506265894813760),(1771,783719255103447177),(1772,9445881522749135691999),(1773,1153061708514443439),(1774,77078356138423477673042082),(1775,631425893485965109306351435924),(1776,140200551743650),(1777,14020088505352482988085),(1778,114859316620751259287593005),(1779,14905446628856040955950),(1780,15385147558008749203492),(1781,195719848296484),(1782,2064508),(1783,1022615853111018767876459323414),(1784,37783101282034713646080029),(1785,8560226112736668483719),(1786,6494042131851214160008),(1787,160944597998847164221300547592),(1788,76472675441733133644497041),(1789,14315123785353289572356),(1790,37780887443024900887068680),(1791,77380144857960215047700649),(1792,11363649248705133297709),(1793,1657386790648414255),(1794,633898146196745196159756673193),(1795,10330505479785952739345),(1796,59380406329385),(1797,4888516330822665503396764843049092),(1798,77380661380305079072579744),(1799,1477231810236194886),(1800,5111761501465224958596606862622853),(1801,1010196854899879905402200621122),(1802,1148557009912299708),(1803,963853893275631753),(1804,136349710737557),(1805,136349710737540),(1806,1117016417277452433),(1807,1661888741478285334),(1808,10330613578271906013204),(1809,136354543165644),(1810,77078356133923176916418720),(1811,1116971878934913049),(1812,74961075454363176883257360),(1813,1116984526607818884),(1814,1139543212245655772),(1815,1121528813937500344),(1816,1012719580152844817852717539348),(1817,9408924968812025708745),(1818,11806479219254303629329),(1819,123625874464631514898513924),(1820,136901614182452),(1822,309519165702432890982991708228),(1823,1139547611097530552),(1824,29319919505397768230535190),(1825,4169401057656271274006),(1826,196820165476399),(1827,1540282755446284295),(1828,16711352344),(1829,122113314206249757129834525),(1830,1148554259522642124),(1831,16712073328),(1832,8560253131035562279046),(1833,139648245620868),(1834,4612122911576070422557),(1835,16020111946448387969302548),(1836,8560118005452407636102),(1837,6287809439765484010377998395219990),(1838,1445703311289425927),(1839,51509734987504389051598959157302206486),(1840,9150670551779823460556),(1841,279796514357392208362425425928),(1842,1121528813467279513),(1843,5192920853160968408155732638793927),(1844,1153058407294771353),(1846,3122248623636678210952499758036985970612707346),(1847,761925),(1848,9335169524312118608078),(1849,7637857366808617689224),(1850,837766848812695697),(1851,1117024113858846924),(1852,11363464594521126412293),(1853,3578961113414436593686),(1854,9445872497402972487837),(1855,9408979014204631015586),(1856,1148557007965921437),(1857,99136086609449551411879953),(1858,51177427936563469212387985891740778502),(1860,1117003218775326857),(1861,8818480529768602697864),(1862,18135842811238431282331656),(1863,9445881516149313994914),(1864,8892267488468502978696),(1865,3579082731498989207584),(1866,7637857358011517993096),(1867,1153045214430617801),(1868,12986944728737727643665),(1869,1153060608197370013),(1870,10330568516987066195975),(1871,1153060607929049303),(1872,68009751991577410062631048),(1873,1085491220020011201),(1874,13577871053489693007913),(1875,10920801280799883444231),(1876,9150274191577006022788),(1877,1391667813751791620),(1878,9408956501705730130095),(1879,77078356138423477672886429),(1881,77078356138425126940483746),(1882,10330469431197724491796),(1883,106390084321065883868045337),(1884,11363433067675876753413),(1885,77380403053827703516528797),(1886,4612122915423555657753),(1887,1012754950641002616534591389700),(1888,16711745608),(1889,15089945617330784911409),(1890,1013430876330598560),(1891,9445872508401713160352),(1892,419248647526212502388084480795719975976966),(1893,16979828883),(1894,140202833739933),(1895,29319919473846178935914516),(1896,9445881516150522241184),(1897,8117414157133615865989),(1898,8191286718314249896081),(1899,614076294566438645148876439697),(1900,139103590523044),(1902,2150098845719558013830939430526982),(1903,14905446626656480772125),(1904,1026935627428962436),(1905,96717644530288697423372305),(1906,7305671852795540676743),(1907,96725429056282854917668884),(1908,1080994217999040589),(1909,1116978473051824149),(1910,125908712800453),(1911,17614238568165740544017971682778382365),(1913,7674566190327542120583),(1915,122406174444905658178486278),(1916,1144039656925863977),(1917,1387164214594281513),(1918,238048428597289),(1920,15237465500335848390697),(1921,11363649242107862032389),(1922,16980336836),(1923,5838675975),(1924,10773348923201055662093),(1925,2213847997219260776468),(1926,195726291075173),(1927,18135842874288826065534996),(1928,3579060196456140087321),(1929,232759023736076107085114449942),(1930,10330613578272711319569),(1931,1117002668414541833),(1932,37783470270965980770877486),(1933,1612344197774909481),(1934,26297088384450344740110344),(1935,1153061708514320559),(1937,3210003713942310035476),(1938,26297088384471235930824712),(1939,47833453764633),(1940,47833655091225),(1942,6641530511650326749316),(1943,1117002664589467673),(1945,63140865380791356107833936900438474781),(1946,7464206541237011115812727172841516),(1947,552147553871704218008820039700),(1948,1153060609002873057),(1949,1139536614907396302),(1950,633893309312767021187264168093),(1951,1540278906215882774),(1952,123314344747334449559576642),(1953,973052910991602402545413726274),(1954,66800826311576018872311944),(1956,12986944719391476154397),(1957,13209454079376720781344),(1958,168797668150216573936684183444274720972806),(1959,8560226109437798195345),(1960,122113314206249757130063904),(1961,12987016787980898795549),(1963,11806208965891655467037),(1965,1144034166146932881),(1967,8276094662233603991441753449431069),(1968,1010191112170163810792387452994),(1969,1365185175439622160390),(1970,53171412006152339592386521244270592029),(1971,1031438677367398553),(1972,11806208974137992618001),(1973,446468079699696563647250176208109058965570),(1974,435580207154399965940830382033066099327008),(1976,15089733919008555704326),(1977,8449545644995675234440),(1979,125907571646628),(1980,76473118411317472434397337),(1981,1044949476249731207),(1982,139647976374296),(1985,1085487370991116421),(1986,1540282755445891079),(1987,141304224686144),(1988,26296830094016060927975446),(1989,3726634156193246257193),(1991,9798992004),(1992,34155733495849772466307094),(1993,1148557009375502524),(1994,1139543212245418148),(1995,118207298977924),(1996,1837510434241421316),(1997,20771337609745775394498664061647290372),(1998,279803767727882993844539785224),(2000,1121520015763841193),(2002,140204444491933),(2004,11806425149670160539665),(2005,15100977309),(2007,4611978786491584479254),(2010,15101100189),(2011,13577312604388260651025),(2012,1013423726082072711),(2015,767549120781034768296862334980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743053,get4 s2743053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219a2c9cfa10f5d 0x16e644e89710b72 0x1dcc3f58aaf0641 0x3a822ddc835105e) (w 0x9cc42580550a0e 0x15604582c705c2 0x19a43368483145d 0x1dcc65285d092d3)) (q (w 0x1544b488131016 0x302c3588dbf0d3e 0x8642b984b90b76 0x32e43118369041a) (w 0x1561c3830b0c12 0x16e402a877511e1 0x1a3c66f8e4f0b26 0x3eac44e405589b6))) (q (q (w 0x1a3c02a88d489b7 0x31245a8881e80ab 0x3b042dcc5710b27 0x198202ac0550db6) (w 0x20941358dff0b36 0x6644d98d47033a 0x15c428e86b9130a 0x25c43248e650d22)) (q (w 0x191c62545bb8dca 0x334a323c2bb04fa 0x141433e89c304d6 0x9ac323866084d7) (w 0x12f4427808b0fae 0x16ec34884c3033a 0x1b94302868f0c92 0x3b0402a86630416)))) (q (q (q (w 0x1742df8b7080ab 0xcc13a8e5915b2 0x39a404f83590c12 0x130e2e689c884d7) (w 0x3b04347826b10c5 0x350c2b1851a84d7 0x1a3c760860908ce 0x15c47338b568b77)) (q (w 0x14144128c690ac6 0x1d5a2dfc6090dca 0x272460584830d3e 0xb1c44e8abb0cda) (w 0x8f413a8273069e 0x202c41885f11286 0x1fa43f68795136e 0x188c5bb87f10fce))) (q (q (w 0x1b6c4b944838b9a 0x1194216848319be 0x22c446186090b46 0x240c01988fb1f42) (w 0x159636d85648907 0x337c311898f16ed 0x350c42582e10aca 0x159648184cb0a0e)) (q (w 0x16fc2b28483130d 0x103c20d841f11e2 0x22c413580550b76 0x1563478ec11f42) (w 0xd3e1a781110669 0x261a20dc5731675 0xe1407f882b0262 0x2274185841b10ea))))) (q (q (q (q (w 0x6c0eb8033069e 0x25c04e808b1096 0x22c4135805500c2 0x1563478ec11f42) (w 0x1aa21a7c2450d6d 0x10847284483878e 0xe9e1d3889c8acb 0x11121a5c34b1139)) (q (w 0x11cc40f45bb9b5e 0x188c3148ce48b7f 0x19b432782e28be3 0x385c07146478cce) (w 0x19f6578889c8cc3 0x16fa354c21b1851 0x116463c46b78ad2 0x16242d644598a32))) (q (q (w 0x45c4e6481f89a2 0x7e41838c00904b 0x3ae07c80ea860f 0x3b52415c2fd020d) (w 0x4040a749718b42 0x10ec668497380e2 0x263e6648b62930f 0x13324cec5511d25)) (q (w 0x7c37c44cd8b12 0x2714097812b1a92 0x1c240a6815314ca 0x1c14419872b0fb6) (w 0x243200fc55b01fe 0xf9c345830d0556 0xc8477385511b2e 0x26a4382891b0f26)))) (q (q (q (w 0xe1c39587290e62 0x63c0e2430d83b6 0x155c382418f838e 0x284a384c72b061a) (w 0x54a486c4dd0c52 0x287a186c1db061a 0x36a4e1c69f0aa2 0x284a1b6c1c306da)) (q (w 0x286a4e2c62d09be 0xe144eb81d50d0a 0x18fe370863e9393 0x22721a4c3491139) (w 0x89444e4a1f994e 0xd461a8889c844b 0x2272198c3311139 0xccc44e4335866a))) (q (q (w 0xe661cc889c8667 0x22721d2c3a51139 0xce444e4337866e 0x49618a81248673) (w 0x2272088c1111139 0x48c44e432b8656 0xcb6196889c8247 0x22721a3c3471139)) (q (w 0xe7c44e422b8456 0xe861d0889c873f 0x2272116c22d1139 0xc541ad42338466) (w 0xd7e18a835e86b7 0x8d21aec31506b9 0xc5411d4235862a 0xef618a83bc8477)))))) (q (q (q (q (q (w 0x2272194c3291139 0xecc44e43b5876a 0x25364a6889c8767 0x22721d8c3b11139) (w 0x295c44e4aaf960a 0x27d64fa889c94af 0x22721e0c3150781 0x26bc44e4af1968a)) (q (w 0x2c165c9889c935f 0x227258fcb1f1139 0x254c44e49399272 0x2d165f1889c92a7) (w 0x22724e0c9c11139 0x128444e495992b2 0x2b7656e889c8943 0x22725b1cb891139))) (q (q (w 0x2cc444e486790ce 0x1f8e3f1889c9663 0x22725b8cce91139 0x98444e4b899a3e) (w 0x2e005889c84c3 0x22725c9cd451139 0x377c44e4be39bba 0x30a6686889c9803)) (q (w 0x2272625c3151c15 0x45444e4c7999ce 0x32966e6889c822b 0x2272653ceb31139) (w 0xc541dc44238846 0x3346676889c8773 0x2272251c4a31139 0x34e444e4af795ee)))) (q (q (q (w 0x31ce18a8c7299a7 0x3452673c3151e59 0x1a5c44e4ce9862a 0xcbe18a832e8d2f) (w 0x2272230c31508c1 0x265c44e4bd997b2 0x226e18a889a932f 0x22725d1cba31139)) (q (w 0xc5425242318462 0x2e9e18a8ba6894b 0x26ca0d4c3150351 0x368c44e49b3862a) (w 0x2c26584889c99db 0x227218ac3151dad 0x55444e4b9b9736 0x2de65bc889c82ab))) (q (q (w 0x227241fc83f1139 0x46444e4ac5958a 0x436086889c8233 0x3920d0c1a11139) (w 0x84c114489d8a06 0x2fe603b8bf88453 0x34362b5857d0529 0x266268ac1011d71)) (q (w 0x2c9466f4d1f871a 0x34e459289049a73 0x2144c088be9a73 0x63407f89389a87) (w 0x37606e80bb014a 0x117a6a2cb391121 0x23b406e84c11e1a 0x38d442440dd90e6))))) (q (q (q (q (w 0x1cfc3f580dd0983 0x1ac441a882f0f2a 0x20042e1854f1866 0xe3447f88ed0c46) (w 0x3764568873039a 0x17446a3c78d1c69 0x21244568873071a 0x34fc06e81ef1b47)) (q (w 0x23b44008e4d11fe 0x1e3206ecd3918fa 0x23b404e8d450ba2 0x7341c688ed1b46) (w 0x368a6a2c8ad10e6 0x34fc6a280dd0a0e 0x34e447f8c7d11da 0xe6a06ec54b1932))) (q (q (w 0x1c143c6439b8f1a 0x1a3c06e4c999672 0x13b627684f881bb 0x13e61d88acf18f1) (w 0x75c170889f1f51 0xe7c19b489f870e 0x119c0298ba2959f 0x147a5d1cbd908ba)) (q (w 0x34e65ec88bf0246 0x351626584e91c51 0x288a6d1c3d5120d 0xf641d8437b86f6) (w 0x3a9c37f41a18342 0x8641b44a23848e 0x155c4864daf8722 0x151c24988049b9b)))) (q (q (q (w 0x2e4e1018b929bbb 0x54403582cf1635 0x22d43f287950e66 0x373a167c13103aa) (w 0x1a1c5a38489183a 0x3d9469384331ab6 0x23fc27188bd11ea 0x15dc62789b71236)) (q (w 0x1e543ec88e303aa 0x203c3ee87a50fca 0xb3c27185b50fbe 0x75447a88bd11fe) (w 0x32d2167c8e30a9e 0x207432088050772 0x25d466d83d30b82 0x46c54443b98d92))) (q (q (w 0x246c39689d89637 0x24c24ecc78b0f1e 0x3d2c3dd493181ee 0x1b41ba84471ed2) (w 0x23fc66b8b8d11da 0x377e12988bd11ea 0xde435d82b50ec1 0x2ce47af8d6d06ea)) (q (w 0x153c2a98ddf05ba 0x3d5c2d785b319c6 0x1f944838bc5120a 0x1cbc39989b7101e) (w 0x23d44ec8c090e52 0x1d6a15ac931117a 0x2ce46b683790792 0x24c67ab88f505ba))))))) (q (q (q (q (q (q (w 0x14b449f8d3317c5 0x1fec25487730f8a 0x2a5c6ef87b10ffa 0x338c482854f0aa6) (w 0x23d45e285af0b66 0x24c447f8883117a 0x1a0c5be42b5856a 0x26a4492897e8953)) (q (w 0x5c01f80189263 0x339c09289370a6e 0x5201fc84f18ba 0x25fe21f8937161a) (w 0x24dc00c858f007d 0x213c008869701da 0x50449c8f968023 0xfc62e8124807f))) (q (q (w 0x4f44bf40118022 0x42c009851b0816 0x3e3a01fc84f1a96 0x43c63580ed8282) (w 0x4628e803f0022 0x15bc2b1813f0031 0x206444640198022 0x22aa01fc51908be)) (q (w 0x1084076413f8f6a 0x1c442ca803f0a3e 0x158c009829509da 0x4600c80110ade) (w 0x2d1a00cc1e515bd 0xfe4db833d0d12 0x582076c28b0921 0x7a42508313023a)))) (q (q (q (w 0xb46b741418692 0x24944d08a430702 0x375c138428b8c46 0xe14648431384f2) (w 0x45c63e440b8616 0xf414e82348923 0x12862f385e30a3e 0x163e300822d0bd5)) (q (w 0x16562fc8f8308cd 0xcd2388c4290a3d 0x17fc2f347b586a2 0x96c0128a0c9033) (w 0x24de63687b4911b 0x255a4bfc4831bf5 0xf6c12986e70c0a 0x27661e389ee92af))) (q (q (w 0x160a56fc1d51931 0xe4c56f4b0d8926 0x37a43c64adf8ab6 0xb2c7014c6b954e) (w 0xe4c2ad870498db 0x35be2a98eee9adb 0x15bc6798b4b0529 0x224624841f1aaa)) (q (w 0x33ce1928cd51f1e 0xda5a5c4f11695 0x2c326ebc45f00ae 0x14dc22f857b0a8e) (w 0x22409e843f130e 0x261e0ac81be827b 0x3de47b3849313e1 0x3e3c679813d0c02))))) (q (q (q (q (w 0x1244624832519aa 0x261c611413d883e 0x144414a85470a92 0x31f425a805b00ae) (w 0xc9466a8f8f19e6 0x29ca25acc490926 0x2b7c70d88ad03fe 0xa546ee89050a92)) (q (w 0x238c249857b0a22 0x1446448887311fe 0x17c12782811a55 0x12dc25d89071c36) (w 0x118c2fe851108ee 0x31f407a8aaf096a 0x33547c78cf30112 0x107c2488c49064a))) (q (q (w 0x74c2da405f827a 0x21243ed828189d2 0x3d40f48dd71ada 0x2b7c45680890a9e) (w 0x21cc448857b120a 0x17f421e88e311fe 0x4f402f846708be 0x33547c7808919e6)) (q (w 0xc94248841f155e 0x17e6248c7d01ea 0x119c22e80890819 0x118c04f8c72827b) (w 0x3354009840d117e 0x17e4192841f155e 0x19d4625447780be 0x12d631d8e6906b2)))) (q (q (q (w 0x128225dc1590b75 0xc9409e8aaf096a 0x118c02e801319aa 0x107c02f85f90112) (w 0x22b41e289c8896b 0x3d425d83d1038e 0x12d4482887311c6 0x15a421f805b00ae)) (q (w 0x5423185470a92 0x124455784770112 0x1414624849318fa 0xc942fc813d09de) (w 0x17c009841f19aa 0x160c31b8b2a80b7 0x73c1c98a5480bf 0x2414471887311ba))) (q (q (w 0x834133896110be 0x16c4b189e30cde 0x107c28280610bf2 0xc40508ce70a6e) (w 0x17c2a3856918fa 0x124c282850909de 0x16c20f846308ba 0x1bac70240898bf2)) (q (w 0x31f401880a0827b 0x67409e85c9040a 0x1f5c282805b083e 0xc463e413d8dd6) (w 0x10fe1328234833b 0x378a23bc69112d5 0x1dcc33d88350c42 0x22b411a820904ca)))))) (q (q (q (q (q (w 0x11bc25f813d1a2e 0x39442228455033a 0x2242a785f9083e 0x21cc02d885f08ee) (w 0x19ea09ec905041a 0x12fc7288d17087e 0x18dc5d28ba9007a 0x107c09e8f0518fa)) (q (w 0x179c23b80890bf2 0x128209ec5f9083e 0x17e420f844700aa 0x18dc36c867680ab) (w 0x115425f805508de 0x11dc09e8e51088a 0x1562fc841f0112 0x16c02a89b318f9))) (q (q (w 0x21ea02ac41f0a36 0x22fa00ac01509de 0x19bc050826712f6 0x11744f185e30a12) (w 0x31f4087840d08c6 0x15ac00a805b0026 0x17e402a8c490afa 0x6742ca4089883e)) (q (w 0x154624856b0112 0x48463e4055883e 0x17a09ec0550113 0x11d422e851b0a0a) (w 0x17e4009840d08e2 0x4f420f805517b2 0x5427d8f7a80bf 0x154211841f00be)))) (q (q (q (w 0x26dc2fa40158bf2 0x217c5308d0480bf 0x238c4248891039e 0x19bc4bd887310be) (w 0x278c2f1822d065a 0x153c7bd84cb0a12 0x11ec63e851b01ea 0x4f421180151aaa)) (q (w 0x107c009805517b2 0x361a00ac5f900b6 0x19ea02ac4750116 0x1074376413d8cae) (w 0x2e3c61d8ecd052a 0x21246aa857309da 0x7340eb88e310e6 0x217c00a88ad03b6))) (q (q (w 0x3ed20cec1c900b6 0x31f2104c8e3083e 0x13b40e48091006e 0x312461980c71aaa) (w 0x21cc0e5884911c6 0xde02d885f0412 0x2147c78a9b18f9 0x388c06380370176)) (q (w 0x2124624856f1866 0x13b410488730396 0x16c42f88e31aaa 0x43c63e40378392) (w 0x8260428b4a8177 0x35c25e8d4308bd 0x8d627880c71622 0x2ec11a8d0d0a35))))) (q (q (q (q (w 0x6740e4841f0026 0x73c43981d91092 0xde02d885f006e 0x24404280bb1f1d) (w 0x6fc0c9851a833b 0x187a0c9c41f096e 0x13240c782c107aa 0x238c2748bc6846b)) (q (w 0x23fc11a85850b36 0xdc02d885f002a 0x22fc21e80cb01ea 0x13c0c9810f023e) (w 0x43c08f88bf0196 0x13e0ce884900c2 0x31f2065c60113e1 0x34344df404f809e))) (q (q (w 0x11844f1410f809e 0x64e00a841f1412 0x13a43368b3d1a09 0x244c483423585be) (w 0x1294310823511c6 0x217c20f819308b6 0x22fc045805301ea 0x34840ce884911fe)) (q (w 0x13c68689ad023e 0x16c0878121002a 0x14c5d3829480a7 0x22fc090805b083e) (w 0x34344d6810f023e 0x35fc635404f809e 0x350c4cc88490c42 0x116c30084571122)))) (q (q (q (w 0x238c48289f1070e 0x153c2b9857d0afe 0xdc00a88ff083e 0x107c28d80bb115a) (w 0x78c02740538112 0x368c0e0404f80a6 0xb2c76f40538b0a 0x84c5c283270113)) (q (w 0x13442a987010ec6 0x2f1c2d78f5f1f0a 0x94c05081ed00a6 0x246c4d488f5117a) (w 0x1ccc3f28f530e52 0x3fc03081530e56 0xb0c0e3405390be 0x16144838b491cfe))) (q (q (w 0x3bc0298bdb146a 0x26cc0928ce701ce 0x1ccc3f280130062 0x54c3958d6d120a) (w 0x21cc07f8061006e 0x217c00a88ff009e 0x2f6a029cc7d00b6 0x22b41c28b391f52)) (q (w 0x54c398879300a6 0x21cc030803701fe 0x23fc02d885f009e 0x60c5514053802a) (w 0x107c5ec40a181aa 0xb7c05040ef80a6 0x3e3c048884909d2 0x3a74397871b01de)))))))) (q (q (q (q (q (q (q (w 0x22f47a98007008a 0x23fc030803711ea 0x3f407b8053002a 0x16c42f804f10e6) (w 0x1f9439989a28143 0x217c03080370142 0xb543b040a180b6 0x2eec23682ab0622)) (q (w 0x91472189210682 0x22f40988c4f0262 0x3d4c394891f11ea 0x2840a987330fca) (w 0x21cc02d885f00c2 0x5447f8037009e 0x180411685e68143 0x107c02980a10c22))) (q (q (w 0x2e0c0a4405392da 0xb7c050c131048a 0x217c01b806111fe 0x4446e801500b6) (w 0x214424805311c6 0x3d40188d211f1e 0x2ae4419403198fa 0x217c07f8061006e)) (q (w 0xe4c28d854f00b6 0x13c4398ac7120a 0x238c20f803117b2 0x3dc003403180a6) (w 0x1f647108af51ea6 0x1bc050404f8e52 0x1c7c37b8b5305aa 0x36a41e587830f0e)))) (q (q (q (w 0xd0469686890622 0x13c48f89b70686 0xe9c199404f848a 0x3c1c02740538242) (w 0x4c40298873009f 0x217c45e801511fe 0x16c1ed803711ea 0xc40098c291122)) (q (w 0x10f469c4053975e 0x3554276845f1866 0x3124077c031083e 0x14e02988e3021f) (w 0x47e3c987e50bbd 0x34b42da84dd080d 0x1e4c2c3891f0fc2 0xb7459c8bb70f16))) (q (q (w 0xdd41994125848a 0x9145dd806f024a 0x23d409882dd1e4e 0x22b4624854f006e) (w 0x238c00a88ff00a6 0x49602d885f021e 0x18a4095872d1cd9 0x2b445db8a6f0f1e)) (q (w 0x15ec482838d1576 0x21cc45f88491696 0x4840918111140e 0x22f420f812501ea) (w 0x238c018803711ea 0x217c624854f021e 0x14c45682dd00b6 0x14e5d7801511fe))))) (q (q (q (q (w 0x163c668849f0c39 0x312402988910c02 0x14e0188015083e 0x31f2087c22d1eed) (w 0xf6c0274125865a 0x23d445e83610262 0x38c2027c85f1122 0x64e3968c0901ee)) (q (w 0xcda092c12500a5 0x13c4398121074e 0x16c00a88ff06c2 0x3bc4718053006e) (w 0x31245d78125021e 0x1b0c1e283c2809f 0x326445689070dae 0x12f425f80ff0726))) (q (q (w 0x15c46198873120a 0x2244624854f0ae6 0x119c22f88dd0c02 0x238c6aa801109da) (w 0x217c00a88ff083e 0x13c018803700b6 0x2e54486801e80a7 0x217c45e801511fe)) (q (w 0x13c01b88f500b6 0x7e2a7890500a6 0x3be00a841f0195 0x246c35686831b65) (w 0x3a743958729124a 0x43e08080f90df2 0x43c41987311c61 0x129c2c38d4908da)))) (q (q (q (w 0x43e45e88f5121a 0x84c2368d8d185d 0x224408788951386 0x1a4c46e890d01de) (w 0x21cc686857d094e 0x16c42f88bd003e 0x5447f803711ea 0x153c027890500a6)) (q (w 0x38c474e8f70803f 0x31c06b8d44821f 0x16d42c2884903c6 0x2122092c5af1546) (w 0x70c09380c7146e 0x78c1ea8d330382 0x161c2a28169033b 0x43c23685130d3e))) (q (q (w 0x71e25388f5117a 0x107c0e380cb1121 0x1f643f28733009e 0x241434988dd024a) (w 0x217c01b803100a6 0x4c00a88ff00b6 0xb7c4aa88488197 0x6740cb8a4b058e)) (q (w 0x137431480ef1122 0x4943f287330196 0x22b44398d0d0afa 0x4c00f83870726) (w 0xc401b805b10be 0x2414029801511fe 0x7e483854f009e 0x3122065c10f14c5)))))) (q (q (q (q (q (w 0x2b04296401f803e 0x193421b891b136e 0x8453c40ef8b12 0x1f147c287310fc2) (w 0x4960808916821f 0x10b47b984cb1d9d 0x4040188037024a 0x16c42f804f00a6)) (q (w 0x49602d885f0262 0x67602d813110bd 0x3e744568e81120d 0x494448806f0426) (w 0x23fc02981010afe 0x217c00f804f002a 0x1d847af412580b6 0xdf416587e5038f))) (q (q (w 0x3a345c28733071e 0x2244037821315ea 0x217c08088f5117a 0xdd44a58906846b) (w 0x1a2c49f8321115a 0x132c7b9842d0a5a 0x1f942d785b30a9e 0x1ca439989a91236)) (q (w 0x14c01880370e56 0x16c42f801f009e 0x21cc11a810118c2 0x13c029885f024a) (w 0x16c00a88ff006e 0x6264a48188824b 0x26a448f8e5b064d 0x179c3958729041a)))) (q (q (q (w 0xc2c0988e211246 0x47a11ac8f507b6 0x47e71087310e66 0x26a40c38027064d) (w 0x47c4564027928e 0x40447a88bd030f 0xaf4448426591fe 0x180418581311c42)) (q (w 0x5420f8265046a 0x217c0278101006e 0x4942c3858900b6 0x34c424423580a6) (w 0x15424682c709e2 0xa542da860104ee 0x11fc26e8891017a 0x3db411e82450e32))) (q (q (w 0x248c1e483411ba6 0x4c1af830b0262 0xc447a88bd083e 0x161c2c48001003a) (w 0x16142b6857f135a 0x1cbc38d8729123e 0x26a477387330fca 0x1cc43c980370e56)) (q (w 0x8d44398c41115a 0x14c00f8125120e 0x217c080801511fe 0x318a02ac04f00b6) (w 0x310445680550262 0x14c483823510e6 0x16c42f8101003e 0x339c0204055809e))))) (q (q (q (q (w 0x31245d2857f0876 0x7402a88dd18fa 0x13c018805b083e 0x2d240c34041803e) (w 0x23d445e84bf120e 0x224334405581fe 0x2c74055864b031a 0x11b43b186350e2e)) (q (w 0x203c3f28dcb1ea6 0x1cbc39989471352 0x281c0a688490e56 0x22f42e78f731122) (w 0x104352803111ea 0x21cc627805501fe 0x390c2a78ba50afe 0x14c00f896b11ba))) (q (q (w 0x16c42f8037009e 0x291a02ac01511fe 0x21cc07f80550996 0x14c01b854f0afe) (w 0x16c42f801f009e 0x1bf439b816c80ab 0xf1c6c08dd30a2a 0x390c1858923023e)) (q (w 0x1ca448d8a3d123e 0x26a439887931dce 0x26fa044c14d0e56 0x36340a640ab81ea) (w 0x310448340bd9ebe 0x252c1ba8f1081a7 0x4c402a8907023f 0x13c02980d310e6)))) (q (q (q (w 0x237402d885f003e 0x310c10f40d392d6 0x26a43f283271ea6 0x1cac39982dd05b2) (w 0x3fc1c28eb514de 0x1540558088824b 0x10401b88f5117a 0x237400a88ff00a6)) (q (w 0x13c06988ad12d6 0x2374098805b10be 0x15602d885f12d6 0x2264b5819d11b9) (w 0x3d4439857f137d 0x224721814d024a 0x2bcc2d987e50e66 0x23fc01b88f50b9e))) (q (q (w 0x1046918701002a 0x161400f8f85117a 0x14c4b588dd00aa 0x16c42f804f115a) (w 0x2240988a3c8113 0x14c4b588dd1236 0x3182044c05b10be 0x3d7c055c7e50e66)) (q (w 0x2244838c4110e6 0x246c7c28d230e02 0x10401b88f5117a 0x13c00a88ff00a6) (w 0x237402d885f003e 0x22602a858512d6 0x310443980ff0179 0x7c02788f5117a))))))) (q (q (q (q (q (q (w 0x2243ec87290082 0x25ac46e801511fe 0x1542c2805b10be 0x34ca05ec03700a6) (w 0x212415a8873083a 0x34e4568585146a 0x10742b085390529 0x3d7a092c6a502fe)) (q (w 0x21cc07f8eb51b1a 0x22447b984bd024a 0x22f405e88ad01a6 0x13c020803111ea) (w 0x16bc394878b003e 0x132c51a884919c6 0x2243ec85b309a2 0x25ac46e805b10be))) (q (q (w 0x23fc02a8585006e 0xc64838053002a 0x36e201bc6d318dd 0x2b45c5404189ca) (w 0x2340d4405396e2 0x15f45ee4055816a 0x2f626786668113 0x112a069c2a91b3d)) (q (w 0x364c6d8412589ae 0xe1c4c741878956 0x15c474b419d8956 0x355479d41a98dc6) (w 0x13b40f885ca843f 0x3a8c2b886e30d6e 0x6a62b881a9043e 0x1b8c2b881f107e1)))) (q (q (q (w 0x234461e88dc843f 0x9961a98610846b 0x1b2133c3550541 0x6a45f285711c5a) (w 0xaa64418b5e84ef 0xf3c54b8e4d18c9 0x2a7c48388830dc6 0x18fc13b82671106)) (q (w 0x18f435a42678ae2 0x1b8c2ba8e9f100a 0x99c3488267043e 0x9de79d8ec684cf) (w 0x9dc4a783ef0541 0x87c37183db0b46 0x9de57d847304ce 0x132c3258e1f0ccd))) (q (q (w 0x241c72685c70d86 0x4c447f83ef07d2 0x184415488d10866 0x6a4468885f1e52) (w 0x1ae435a862117ca 0x99c371857104ee 0xa841f78d028553 0x9dc14a86b90552)) (q (w 0x9de2b8821f0dc6 0x3a7c79d81f11d8d 0x99c10f86e304ee 0x2c9408580c084ef) (w 0x143c14f829513e6 0x3b1c2e58b1b197a 0x2bec1ce83af164e 0x4c13b82030ae2))))) (q (q (q (q (w 0x6a4371821f04ce 0x32e4511875e8183 0x87e71c82a08353 0x241a133c85115f1) (w 0x15c410f8883194e 0xaae10f885e8553 0xaa6154821f11fd 0x1e2c3c787a50825)) (q (w 0x7bc71242b58b46 0x241c15a8fa91092 0xaa43318571043e 0x99e13383750556) (w 0x304133821f1159 0x99c10f88dc84cf 0x15c43f9421f9662 0x245a133c447115a))) (q (q (w 0x111c3f942a98262 0x20dc48342ab8ae2 0x4c47c48872856b 0x217c27f8ae9057b) (w 0x1edc650847d100a 0xad42b884470dbe 0x1fcc46e42ab8556 0x111c2b882ab056b)) (q (w 0x87e0608267043e 0x111c2b8806d0569 0xfc4738421f843e 0x15c43648cdb07a6) (w 0x39341dc894c84cf 0x336c133864103ee 0xa8c35d42678ae2 0x38c06d8501053e)))) (q (q (q (w 0x98c2208ee4853f 0x308c05f835d053e 0x21242b88fb90102 0x7240ea81d111c6) (w 0x42c45f83db088e 0x45c439898d1c36 0x87a131c5250236 0xe1450d426784ce)) (q (w 0xe144e7429f8616 0x153c39d42a38616 0x3afc054828719ae 0x3524236899311fe) (w 0x1dc43f08f490bbe 0xc2c2c485870642 0xf9c14f83c70792 0xe1445e88f50546))) (q (q (w 0xcec47e40a99236 0x149448d80a9046a 0x3a4a054c29f088e 0x3d2426689930aa6) (w 0x2a43b487d91dce 0xa7c1e483c70546 0x2a647a88bd0866 0x212414fc1e706e1)) (q (w 0xa8e47f82c705c2 0x22fc02280f50151 0x21cc4c6811b0216 0x99c4718263022e) (w 0x2a629283db120e 0x2a5c40285390561 0xa8c33186c71906 0x1e347a484cd07ce)))))) (q (q (q (q (q (w 0x1dc44d489b70fc2 0x286c19083c50ed2 0x99c47180a911da 0x111c1858263120e) (w 0x22fc07a83db117a 0x21cc1c2811b0216 0x2a64c68525022e 0x3b842904263964a)) (q (w 0xbac68980db015a 0x37e4062806d0132 0x22fa133c57f1106 0x2a2413342a3857e) (w 0x386c05484470afe 0x1274291426783ce 0x1b401c8f948557 0x13dc5498035151a))) (q (q (w 0x111c5d282cf018e 0xaaa01ac1e704c6 0x19cc2f142ab815e 0x1b460b84290c6e) (w 0x153400742b5860a 0x2e2c0d981bb0a06 0xad415580db01ca 0xaae1558e1a856b)) (q (w 0x327435d836f06d9 0x10a40368e7505ee 0x2a3406d84b70a42 0x2340f38883018e) (w 0x6cc0dd854c8583 0x109c007850d151a 0xaac16081e70a42 0x99c4398035056a)))) (q (q (q (w 0x111c0f3808d04c6 0x3e70d81270152 0x9431287011f31 0x1b201ac5d70baa) (w 0x69a054c0990136 0x15fc64281731a22 0x23c04188be8377 0x3c46e42638c22)) (q (w 0x29d4356400f8276 0xaae0e98a1284cf 0xad631b85f70bc9 0x3b52160cd6b15e5) (w 0x9e430842cf83ce 0xb561d3833884f3 0x9a2116c22d0c21 0x21c7c7426994ba))) (q (q (w 0xd4e05f88be865b 0x31e20ffc1ff1af1 0xd7e7488b71186a 0xdb645f8e1b0f01) (w 0x30ac5c98b1f1f1d 0xdc61a48203154a 0x28a1d7c3490231 0xd2460d8ab11856)) (q (w 0xebe1b883af0406 0x306c0058ab10659 0x2e1d783710692 0xbf4196c3491335) (w 0xbf643b8a1f0732 0x156c358881f1e65 0x3a0c2588f3286e3 0x23b402d88d11492))))) (q (q (q (q (w 0x24943d286b10c46 0x74c4e987db0fba 0x212447f855b09d2 0x32e40d288e310e6) (w 0xea46f683a706ea 0x184416382a70016 0xe644be89f305fa 0xcb415d86c30b0a)) (q (w 0xe9443b83cf148a 0x69448342fd943e 0x69617e800b04c2 0x98217ec03111d9) (w 0x2ac4051400b8016 0x50408c8c2b02ce 0x69450f83f50692 0x7a40da400b8016))) (q (q (w 0x50604386108147 0x1842005c11d0015 0x28c20d2c30b1432 0x1b444724261848a) (w 0x5f40de432d8dd2 0xeb41ce810b079a 0x49c0f4864302c2 0x235476c8b57034a)) (q (w 0xd5c009800b0066 0x1b45968ca90d1e 0x1b74660869117ca 0x4c645406d99be) (w 0x1b60368cdf0dba 0xc9467d80a31f1d 0x330422c835700da 0x1b4607805b105a)))) (q (q (q (w 0x1b666f86dd06ae 0x1d545b682e70351 0x4cc039807906fe 0x34a453f860f0ffa) (w 0x91418584331e36 0x5f6704862f042a 0x26a449282671945 0x9ac40b86108353)) (q (w 0x17dc0be88f0837b 0x1b9c4ab8cc10c22 0x2c1ed819b1206 0x5f634788fb00da) (w 0x21d40f483930571 0x9141a081271b5a 0x1a3c036800b0616 0x18443b7877906ae))) (q (q (w 0x9f417a83128337 0x206421285e50c8a 0x1b4352819b0bfe 0x198c1ab868f0066) (w 0x369c43a426782fa 0x147c28d81170a9e 0x239471e840f04d7 0x1734418800b192a)) (q (w 0x99c478806d0c46 0xae6347843302fa 0x188c418826b0015 0x1a3c13388f100da) (w 0x14642e5426b82fa 0x80c5778bab1dc2 0x38f447242e786ae 0x1a54135840f05ce))))))))) (q (q (q (q (q (q (q (q (w 0x99c47885cd00da 0x1a3c219844702fa 0x156c35842678572 0x32b472c426b8726) (w 0x18244b0809f07ee 0xcc13388d519fa 0x66e0cd83570d1e 0x97400d81ff161d)) (q (w 0x2bac0b080610216 0x66c3a8866307a2 0xd5c347824502fa 0x6920ffc1e90c22) (w 0x16c46a81ff024e 0x2c0368cff11e2 0x1a3c0be819b0fda 0x46c729406d8c22))) (q (q (w 0xd5c347816707a2 0x42c63b417d83d2 0x21c049801b1ca6 0x2624347806d02fa) (w 0x1b67c387b68037 0x1d8a043c2750c21 0xa4074417d8d3e 0x2b8c436885681d3)) (q (w 0x6960e6885e8337 0x7fe41c81db1081 0x99e0eb81dd10ad 0x18420d2c1a510e5) (w 0x1b2c5bc42758c0e 0x7fe13381fe8573 0x44a133c61b1135 0x7cc61c411383e6)))) (q (q (q (w 0xc4e0f0836485cf 0x5521a4c6d31c19 0x140c183415582ae 0xd5e00a8774860f) (w 0xaa1b2c4050d45 0x7844d8402b880a 0x35e0f180d6873b 0x4320fdc1fb0e85)) (q (w 0xe1c4984017802e 0x9e0818026821b 0x2c221d6c5511255 0x7b417743af87ea) (w 0xee62748ad685df 0x14a0d0c1e10341 0x78427c400d801a 0xf2e109888080a7))) (q (q (w 0x1842068c30b01a1 0xf4e34e835986b2 0x18421f4c6050c21 0xbdc30842f585ea) (w 0xbe617c861085ef 0x1842113c2270c21 0xba43084225844a 0xc06180861085d3)) (q (w 0x1842181c3030c21 0x182430843ef8bfe 0xfde2fd861087eb 0x18421aac3550c21) (w 0xc143084347868e 0xbb61768610860b 0x1842175c2eb0c21 0x264308426d84da))))) (q (q (q (q (w 0x27604e86108133 0x184204fc09f0c21 0x23c30840938126 0x20e0418610811f) (w 0x1842045c08b0c21 0x934308422b8456 0x8be1178610849b 0x184204bc0970c21)) (q (w 0x9c430844059c72 0x9be137861084e3 0x93a139c2730c21 0x94c11b424f84a6) (w 0xd861298360846f 0x1832206c2530c25 0x94c1ad441384a6 0x94e129835c86b7))) (q (q (w 0xaaa1aec3870e11 0x38ba155c3930ab6 0x284a20ec35907d2 0x108e26b85570c62) (w 0x10ee37f846d1ba6 0x4040a780230645 0xbdc04780e48647 0xc1444e443f815e)) (q (w 0x69407f8f0a8883 0x11561c3885f10e6 0xa0a1fdc34707f5 0x3a9217cc2f905da) (w 0x238c47f86bb09c6 0x11664e78f5088af 0x119222dc0090ac9 0x17aa22ec09f04ea)))) (q (q (q (w 0x2b2a22fc639084a 0x118646888491e2e 0x21242308cbf1f51 0x2f632680bc88e3) (w 0x355a16ac12105a9 0x4e417d44738126 0x11d6034825c85f7 0x11ee3b18da501a1)) (q (w 0x1a7c314847d8f62 0x12361c386ad0d62 0x148a248c3c70795 0xd3a24ec57d084a) (w 0xcf46968bf70922 0x1da43b7891f0ea2 0x2d1a19ec2450616 0x1dcc4db8835196e))) (q (q (w 0x4c432c44918ed2 0x1a7c1088968893f 0x2a4456d8b431b6e 0x1e3449282dd0c46) (w 0x73459c8791101e 0x33145d144a1871a 0x223a252c41f0bfa 0x1a72132c14104ca)) (q (w 0x12ae1a8811d126e 0x2f5a258c6b31299 0xa6c11d44b585ba 0x15c02e827301be) (w 0x242848bd5060a 0x8ee34788e480af 0xa6e13c82b7010d 0x5c40b980c91f1d)))))) (q (q (q (q (q (w 0x2842064c1c1038a 0x183c1ee87fd0eaa 0x10cc1228f8b1e36 0xade11d88e282e7) (w 0x363c1eec71f1b69 0x2f9a25bc6231bca 0xbdc05984bb8106 0x12fe5da8a6a897b)) (q (w 0x144141822504f1 0x20841934225849a 0x1ff43fa87730f72 0x81456244f9842a) (w 0x8961128270840b 0x13ee681859b0529 0x13fe2e2856309d9 0x1722281c5990529))) (q (q (w 0x16642c844ff89fe 0x1722288cae109fe 0x3e3a28ccad509f6 0x23320a0c1410126) (w 0x3b0c236451b94b6 0x1516014897e8a6f 0xa522a3ccc30529 0x38407180b50186)) (q (w 0x3866128d528187 0x31e22a4c0c70529 0x78c1fc82f505d2 0x1a9c79a456587aa) (w 0xa522b4c5510aae 0x15ae0f38ccf12e2 0x2a446f1869f12d1 0xf1c1c3897f0c46)))) (q (q (q (w 0x1ec431486b08aeb 0x21c02e829a8b07 0xc0404e827880bb 0xe9c1a385648b1f) (w 0x10041748f3c8acb 0x2cfc5fd459183fa 0xc2c31184b71b1e 0x16660e78f528b2b)) (q (w 0x319455f859f0529 0x309c52283bf0caa 0xefe1d383a90daa 0x23dc15284950a19) (w 0x50224ac0b301ca 0x3922cdc167026e 0x16ee0f080b305ee 0xb122e3c2f716b9))) (q (q (w 0x2f722e4c0c505d6 0x190466c45d583e6 0x177e36489c08baf 0x6822f1c55716c1) (w 0xf720bac59f02ea 0x6861a183410622 0x60008dc30fa9 0x2f2a111c4830445)) (q (w 0xdfc5b245eb8616 0x17de1c389e48beb 0x151a2fcca871071 0x3a62006c00d011a) (w 0xe1c12a45478b12 0x20c0478f8e84ab 0x17fe40785688bf7 0x3e3a300cde70f91))))) (q (q (q (q (w 0x23c0d1860582e2 0x330c2be80b50106 0xfdc1394607860a 0xa344c94609845a) (w 0x45c2ea460d8eae 0x184608d8f8e8bab 0x2faa309c1f31985 0x38a30ec275013e)) (q (w 0x15260f08cc30a92 0x18e604c861f860a 0x152431dc4f70529 0x32231ec3051986) (w 0x4c05680b31bc2 0x18f60f0863c8c7f 0x381c0a9884900c2 0x139431c884882a7))) (q (q (w 0x187c42446398996 0x1e3230fcba917b6 0x293c0a94641804e 0xa46be41539a32) (w 0x280c68c83c705b2 0x1dcc6cb83e717ee 0xc2c1c387950efa 0x2fec39a816a8c87)) (q (w 0xa4124891f13ee 0x1dac50d878b0252 0xc2c6708faf1172 0x45c4374129870e) (w 0xfb4431416b90b2 0x1f7c407845687db 0x168c4b385b306ea 0x36ea22bc8ff09c6)))) (q (q (q (w 0x1fc41c183770eaa 0x191616e8a0d0dea 0x17ec7c7803d0929 0x37e40d384bb02e2) (w 0xbdc1db827d03c2 0x63a01ec0130166 0xcbc1418de1018a 0x63e00981e11306)) (q (w 0x69e27a85010529 0xd2436980190529 0xd5434e401983ca 0xd2637383e904fb) (w 0x1cba1dbc2eb1be9 0x3c2c0a6837f0bfe 0x13d67c38c16892b 0x3b4c056808f05dd))) (q (q (w 0x3c5a177c01303c6 0x23b2183c061060e 0x34c4c94501902e 0x26dc4078c25145e) (w 0x1a0434f86a10c56 0x280450987d90fbe 0x23442718a1d124e 0xbf2069c8bd11ea)) (q (w 0x287413588d10c46 0x1c143b987db106a 0xe4c07f81cf1946 0x17fe26e899285fb) (w 0xfdc31b8cc71749 0xf6c7c3830309ea 0x195e4e58ca289eb 0x16d2334cb8b1009))))))) (q (q (q (q (q (q (w 0x1e4c3f285af033a 0x1cac3988733124a 0x19be26985b0833b 0xe4c07f86991945) (w 0x19de62e8ee08ce7 0xa0a1e7c013079d 0x4c1e642838026 0x19ee0098a32879b)) (q (w 0xec21d1c0130745 0x4c52243b18026 0x1a560098ad28d13 0x2c9a34cc0131641) (w 0x4c4fa46a38026 0x1ace0098b448d4f 0x2d8a371c01315b9 0x4c61f46e78026))) (q (q (w 0x1bde0098cf88deb 0x2f8a37ec01316e1 0x4c60047098026 0x1c660098c788e2f) (w 0x1862386c0130e19 0x4c73e46198026 0x1cd60098a9e8e5f 0x32c239dc0131bf1)) (q (w 0x4c6f047438026 0xbce00982f28eeb 0xbc21d7c013075d 0x4c06b42f18026) (w 0x36600980d881af 0x20aa3c0c01312b1 0x4c5d147838026 0x14e00980528f0f)))) (q (q (q (w 0xd7a3dcc0131d5d 0x4c747435f8026 0x32600980c88f93 0x16422b2c0130ac9) (w 0x4c1df45918026 0x129600984a4877f 0x89217cc01305f1 0x4c10242258026)) (q (w 0x4e0098174840b 0x130a0bac5670529 0x16c47644c3881e 0xc04137456795fe) (w 0x1f5e00a88ec8fab 0x5021e6c3cd07f9 0x4260b281610212 0x5963ae82e7117d))) (q (q (w 0x143402a84930545 0xbdc31f85bb11ee 0xbd41e6405599ee 0x2ada151c67b03c6) (w 0x90663682cb0482 0xf8a165c3751e1d 0x1e543828de90a8a 0x2f4c2da87e50fb6)) (q (w 0x3c646f142e7870e 0x1fd441a8bf7184a 0x1c143b986810eee 0xe1c1858d190cae) (w 0x124e2b78294879b 0x3c022a2c0c106b5 0x276c1bbc74b06ee 0x914478862714a6))))) (q (q (q (q (w 0x9e22b7c30b1df2 0x52a313c2711616 0x1fce4248f170396 0x11dc40ccf2911b9) (w 0x217c410c8d1103f 0x20b601683649057 0x47a420c01f11d9 0x310443988dd0a9e)) (q (w 0x47e06088e308ee 0x73c08f80ab1439 0x3104060887311c6 0x241c47f88dd120a) (w 0x217c23b88d1115a 0x3dc45358d368157 0x3524791846d01f2 0x4c427185a70aee))) (q (q (w 0x1da448d8c3c823f 0x3fc428c1311946 0x3dc2436c47711ba 0x1f3c29988511652) (w 0x1d5c2af842f099e 0x4c447a88bd10da 0x397a217c47711ba 0x238a2afc1310616)) (q (w 0x1f0460c47578a96 0x1f3e09887050cae 0x21463f2877d0abd 0x161c2ab8d4f023d) (w 0x1f14298411f8b12 0x195e09886571936 0x11443148c5b0f45 0x195c7b8814708da)))) (q (q (q (w 0x10cc47a88bd01a6 0x138c23b88dd1e0e 0x1f1424c40d391a2 0x354c3bb877b124a) (w 0x34c1bf83910abe 0x22f42c38589023e 0x304c124813111ea 0x234423b88dd0866)) (q (w 0x12ec0ca83c081a7 0x3c40a183ff08c2 0x267c0e182e90f42 0x192c161865f1586) (w 0xf542cb8c81196a 0x10cc05586a5129e 0x217c794813111fe 0x1b5c23b88dd11a2))) (q (q (w 0x3c6456890711c6 0x2ac06985850a9e 0x3baa08fc85f11fe 0x23d407886570ae6) (w 0x234423b88dd0866 0x2ac06988e30b0a 0x47e08f885f11fe 0xe4c439857301e1)) (q (w 0x161406988e3023e 0x34e47f885f0156 0x3e4422881471935 0x3c6098843309c6) (w 0x1aac707853f085d 0x328c07c8ec90d62 0x238c36b83ff06ea 0x21cc18081f901e2)))))) (q (q (q (q (q (w 0x353449e8461078a 0x1df43b989250f4e 0x1f1c3e087c30f8a 0x23d445e80d3046a) (w 0x10cc05588ad120e 0x3c1c79481310616 0x23fc42f847711ba 0xabc25b40ab91a2)) (q (w 0x1dcc4928d5d19ea 0x34e409880b1012 0x157a08fc6950739 0x3c3c394838f123e) (w 0x238c07f81cf1c42 0x241462080c110e6 0x4c418588ad11ea 0x12520cac47711ba))) (q (q (w 0x169c2d2846d1ee2 0x155c2a881310b12 0xdfc517439d9e0e 0x1a0c333876d0783) (w 0x1f140a6852f0b56 0x4c40698c9b0e62 0xe742ab85510c46 0x193448a442f9b5e)) (q (w 0x3dc45b58af308da 0x155c783842f01f2 0x10be2e686230aa2 0x1b5c24ac94f0a21) (w 0x23b421788e30933 0x23fc47a88bd003e 0x6543528447115a 0x241c055847711ba)))) (q (q (q (w 0x105c354442f90be 0x3524389879700fe 0x11fc739880480ff 0x184424830100fe) (w 0x1cc43f0814f1546 0x22b447a88bd1936 0x2374098830b088e 0xb8c583407f88ee)) (q (w 0xf7450986a103b2 0xd046a6855f0492 0x1bfc5798767055a 0x40407c8f71166e) (w 0x23d445e858700fe 0x19642e686230616 0x23746d78f070262 0x1a9400f88ed08ee))) (q (q (w 0xbf443988ad03c6 0x1ddc55e870e80ff 0x157c0a78d65146a 0x1f3c39887c50fc2) (w 0xab631181311936 0x13a40ec8c2d1251 0x1a7c289868c85c7 0xb8c3238af316ea)) (q (w 0x3dc459b879f0ece 0x1fc06982ad0202 0x111c47a88bd149a 0x19642e686230616) (w 0x23b46d78f070262 0xbf443986a5003e 0x7e23b88dd032a 0x3d4791839310e5))))) (q (q (q (q (w 0x144406e81c903fa 0x23fc00f88e30dae 0x11dc46e8195115a 0x10bc42f89070156) (w 0x2af41b2896e803f 0x188c0a6872b0fd2 0x20c43508d9080ff 0x24543f6864f145e)) (q (w 0x2ae2e6862316ee 0x2dda03fce4300fd 0x3e4015810f0fde 0xae721862300fe) (w 0x284c3ed831b1341 0x34e26e86230bc6 0x1eac3998ab518c5 0x43e09885611c1e))) (q (q (w 0x2b0c39d864b0b91 0x22d452387d901ea 0x15fc01e8775021e 0x304c4398f17047a) (w 0x10cc7c48a590b0e 0x23442718f911432 0x168c48388f5117a 0x76c0988e430616)) (q (w 0x241446e885f003e 0x1c3a087c8ff08ee 0xc8c0a88c1d01f2 0x1ccc3b9880b18c6) (w 0x121c5bb87f10fd2 0x196418581db0916 0x14f43d98a3c855b 0xc2c15685610a7e)))) (q (q (q (w 0x4c473d85cd1e0e 0x291c1e482c0855b 0xc2c0ed89231e1e 0xbf63878b9c8583) (w 0x18942da8c1f0fca 0x3e47b8846d15e6 0xb060ed82c10202 0x23b432c82ad18a2)) (q (w 0x3c1c08784470062 0x4c472188f5117a 0x217c47f801f03b6 0x298a087c47711ba) (w 0x1ff408080f91c6e 0x190c78587c70fca 0x22f4098810f070e 0x11dc46e88ff11ea))) (q (q (w 0x43e42f801f03b6 0x3dc418dc35d0299 0x15dc52c846d00d6 0x1ae21981db133a) (w 0x11b45358f710619 0x76c4ce85891a92 0xe14789430d8866 0x19941f3435d83b6)) (q (w 0xc6418b85b3189a 0x1fa43bf87d9029a 0x1f0448d87950e66 0x14fc29e8a3d0f8e) (w 0x76c72185cd0ac2 0x1dcc191431786ba 0x14543f284070e66 0x1efc2d7868b0a26)))))))) (q (q (q (q (q (q (w 0xc5e0ed8317132a 0x3be07784d11321 0x25fa18cc5570055 0x17dc5e988350f9a) (w 0x349434f853b1992 0x23b439e8805094e 0x11dc46e88f5117a 0xc8e1c3830b11c6)) (q (w 0x2494306891b1b11 0x29643958729099e 0x1bfc535843502a2 0xc7c10c8dd30eb6) (w 0x23d445e83230c46 0x3e408080f51a36 0xf2418583871e1e 0x11dc46e81311f5e))) (q (q (w 0x2cdc72e8f508647 0xc8a1aec7d10f3a 0x4c4787835d08d2 0x11dc46e83870616) (w 0x3b32191c8bd11ea 0x2934756435d89da 0x87c43986190bae 0x11dc46e81311f12)) (q (w 0x15c440e87751902 0x16e446843dd8d92 0x3d421eec6c907ba 0x1bfc3e3842f8f2a) (w 0x40407c8235086b 0x23d445e8f0f0646 0x3c1c1c381310616 0xc8e468847711ba)))) (q (q (q (w 0x144c66487031a4d 0x4343d18e0e88d3 0x1f443148b37079a 0x4c4234858b1a4a) (w 0xf362198f07070e 0x75c42481a70b85 0x15cc0bf88ff0646 0xd74471890503ca)) (q (w 0x16740988455149a 0x7c42f83dd120a 0x238c483847711ba 0x3d14619401f821e) (w 0x35ca087c1ef0b86 0xf9a191c7290d16 0x1674087435d8e16 0x31d454b8804821f))) (q (q (w 0x22b400f806d120e 0x29f450b8ca280db 0x53c39587291352 0x1fcc1918dfc87bb) (w 0x11dc46888dd1e2e 0x30cc28b432381fe 0xc8c79181cf11c6 0x7c46e80ff0726)) (q (w 0x389a191c85f08ee 0x3d447189190c0e 0x376c1ee8c810b0a 0x201434a83070caa) (w 0x21cc0f18a4d020e 0x217c79483030646 0x234423b88dd0866 0xf5400f8c750daa))))) (q (q (q (q (w 0xc1e5618828820f 0x1b44828107120d 0x237442f8131115a 0x654483406d88ee) (w 0x41e23b88dd1d7a 0x7c1ff870d120d 0x7c36a8906832b 0xc8c6d181948647)) (q (w 0x54083887303c6 0xc0c036827510be 0x23b2083c01f115a 0x7c00a81070cb2) (w 0x237442f813100da 0x141428c410788ee 0x238c4a7801f0dd6 0x1b603688ad020e))) (q (q (w 0x19e433f8cbd1ced 0x4c47c441078f6e 0x217c468806d032b 0x1ee20f1c47711ba) (w 0x241c191ca971a66 0x10ea1eec9050afe 0x40407c8f710aee 0x54c0988faf025a)) (q (w 0x29341c3801f0616 0x76c219899d120e 0x23d423b88dd11a2 0x21cc42f806d117a) (w 0x76c18d415383c6 0x18431e8f168637 0x21cc0a983dc87ff 0x54e471801f03c6)))) (q (q (q (w 0x5443b185570339 0x22f40988faf1ba6 0x76c23b88dd11ea 0x23420f1c06d10be) (w 0x20ac0a943dd9032 0x4c41698a6c82a7 0xe1c42f81db03c6 0x23742c4858700da)) (q (w 0xaf403641e388ee 0x234423b88dd10be 0x15cc5268018857b 0x54c00f89070033) (w 0x246c79f832085a7 0x53c39587291352 0x241c2ce82d2829f 0x23720a9c2bd02a6))) (q (q (w 0x1b41c284771e46 0x21cc0d2885f01fe 0x1ee448342bd80da 0xb4e2c289050afe) (w 0x10ee0ed83871e45 0xaf442f82d300da 0x115600f847711ba 0x101c166880717e9)) (q (w 0x1e4c2ab83e70ec6 0x1ca4398819d136e 0x11a62e681db070e 0x11b4243c5571389) (w 0x11a40a88d8d0917 0x198c47a88bd0c3e 0x16242c381db070e 0x23b446e8907149a)))))) (q (q (q (q (q (w 0xaf4169806d002a 0x40400f815308ee 0x78c42f845501f2 0x78e00f82bd05a6) (w 0x18e0318f710915 0x11b43c685571bd1 0x8541638f7107ce 0x212430f854900d2)) (q (w 0x11540f1806100c6 0x5452688ed1752 0x22f40ed85870b12 0xe1c42f88dd11ea) (w 0x7c0a982bd05a6 0x1a6483806d08ee 0x238c0f1c5731c65 0x161415e890700d2))) (q (q (w 0x24ca034c153003e 0x241c5c683750262 0x217c036801f03b6 0x24142bf88dd00d2) (w 0x3aea169c2bd08ee 0x238c28286df16a2 0x7c482857f05a6 0x1b421d82bd02a6)) (q (w 0xb4e42f847711ba 0x54c00f85051d99 0x241c16988e3057a 0x26ac269806285a7) (w 0xc8e2bf83228877 0x115648382bd003e 0x542245c4d31c81 0x22f4245806308d2)))) (q (q (q (w 0x3e4080866311ea 0x23740ed80691386 0xe1c00a88ed08ee 0x187c0368455120a) (w 0x217c1698a4d02a6 0x4c400f82bd120e 0x18e42f847711ba 0x231403082c70a91)) (q (w 0x29345d4830b14aa 0x18c10a8907057a 0x7c0a9801511da 0x24141c3847711ba) (w 0x217c03681db08aa 0x212403a8a5480d3 0x23b4031821500d2 0xe1c00f8153002a))) (q (q (w 0x217c0ed847711ba 0x18e0368455120a 0x1a64e1843b1231 0x238c4008e4d03c5) (w 0xb4c07a890700c6 0x7e00f8153057a 0xf5417486a307f9 0x18e365899b03d2)) (q (w 0x22b400f888b120e 0xc2c50c406d920a 0x11dc46e88d102a7 0x59a15ec06d03c7) (w 0xb4e0f483d11c32 0x22b41e8c09f1116 0x1fda21dc2bd003e 0x3bec22ac769123e))))) (q (q (q (w 0x10ec15e803111da 0xa8c1748694857b 0x32bc2f442a38cf6 0x8be11784290086) (w 0x173414d8bed04d5 0x8bc476860b0c46 0x1a9400f80090236 0xa02004c87311fe)) (q (w 0x2fc42481d30312 0x3d408581691f1e 0x386c0ae81c1038a 0x7c439855b0012) (w 0x1454082400991fe 0x1f0439181059a4e 0x104456d827f1a92 0x173414d8a51041a))) (q (w 0x8bc476860b0c46 0x57470d8139003a 0x22f4004817f022e 0x1a9400f814511ea) (w 0x10cc47f858509c6 0x76468847711ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,419277059632539073082280557641188797390853),(1,178279083316243392578520743945),(2,1148554809278431389),(3,32154296157679423409373186054131757113508085415940),(4,185597556901943666988937319519498510086513885486424104),(5,12953264180),(6,42374030966153729269535117724626231348),(7,76473708364819621084733505),(8,15101255881),(9,9408825852231861542964),(10,16175112393),(11,77077212075463598836686900),(12,1148550411231936669),(13,16711688345),(14,185597556656621857513015793324400029553621958087999510),(15,16644243509),(16,1261025489527685125),(19,126032730542822310992363525),(21,766332336755248512893345355439781248627061353054143193110),(23,515044718533180521813973803150),(24,16644874441),(25,2080933),(26,59152937974807478257833098148273266694),(27,1148550411231813822),(30,5132043908650692966417315908427816),(31,15238406759255642546214),(32,12986944728737325260817),(35,2535563673064448460008581669003281),(36,1153054010859167904),(38,1612459097478021127),(39,136354811420724),(41,77077138351537698848776244),(42,859451979257779085799053105471927689186932617131368901925533051691048),(43,4888635187574468950867056771113000),(44,1026907036435193956),(45,15369576601),(46,8560185567693155401768),(47,1860047125820784678),(49,9408978994412817424424),(52,766327098276616451696430407000642457771246723877839216657),(53,1393940870750392640875492086915047693471653910),(54,1116960881604206632),(61,2292152471877090238220027570757657),(63,93546427826568421983969809639578135894088230520406036),(65,79723788034088),(67,8560118003803140194344),(68,7564011834922329342097),(69,110510113611816),(71,79723788017704),(73,84121834528808),(75,110510113595432),(76,84122371432488),(78,110510650499112),(79,110511187370024),(80,26295907648714439252934664),(81,905329640322834567),(84,9335079406134445023319),(85,1393950400152331900904960437846472497981464620),(92,108313439240333),(93,125907571548307),(94,1657386792527716425),(96,16980385985),(97,539804727765020336780639010951),(100,67102393526067036201074820),(101,3925312291963820732886496538083335138504343577),(102,986391683225854100),(104,1000287590675154024491785748502),(105,2535581005434293326928720399958037),(107,8191223660772439761038),(108,9408771817283475685518),(110,9408920465210988494996),(112,59485488392382837494296002676308525102),(116,1365185175439756402694),(117,1062177338641738441851440119827),(118,1603336999258169389),(119,4169401061505099227168),(120,4772805943722433232449839058717603395996655641),(121,84672462872628),(130,6937267453647386742268635583258628),(131,633901773822875883871728631984),(132,6789122481387425939496),(134,15385147566805177770004),(135,77078171598917445193179272),(136,10000425012),(137,707149264204210309),(138,77078356079875578777509940),(140,828746454008995892),(142,10268876852),(143,8117436682828334112902),(144,10537312308),(145,10000310324),(146,12101501003853417988164),(148,170158797556993673928171491228807847968793),(150,328790262736429063),(158,72846488539933675336630447),(159,131948912115776),(160,84122438541352),(167,215423631945712128185654738952),(169,391853303312752662),(170,689133765310586932),(178,614073875866217661653094383761),(181,1026902635367858200),(185,3726634156193447583785),(186,123708884222109),(190,122408351476000664844861506),(194,1020090702294815356998461366294),(195,13577312605487638372397),(199,347129889444464141245380699551218879529013),(200,93695662009124756369096708),(201,8539907198078586317027548869140505),(202,3210062267335944937497),(205,1008892088639037473),(206,695760084589329389408634708000),(208,93695662018133055336923158),(210,1116978479695929377),(211,123709689569425),(212,1878069772278005813),(214,7674638251220450508936),(218,905324690909896839),(219,67404108418090684514402440),(221,76473413554704757569093789),(222,5050877102110045638707539054338072),(227,479136350120297425260026634645980542402589),(241,1117002662307766294),(253,9445881507354093265041),(255,1008889889078911009),(256,8302034753246343667857),(258,77380661308229890432180276),(259,10773348927599102173188),(260,932355636938809479),(261,136902150586440),(270,10773132750418941878276),(271,1139536065151549513),(272,7674552683927042113669),(273,262473513872351468957003456516),(274,574460400068223070638363279400),(275,95118829854760),(276,309517048606306346713332621330),(277,90718635196456),(278,125905154768936),(280,1085495068914458676),(281,125905155432500),(282,12618689956786087903254),(283,1026915284114505769),(284,14020088508101261893661),(285,16711942240),(288,508950741512429576),(289,3468379744108309454855),(291,262463237744544753136515039236),(294,96218475716648),(295,11678310441),(296,117661167575174),(297,1116998273119723561),(298,15975443353524182097961),(304,2951807853052454838280),(305,1116972981668618280),(306,58336316175706580385792040),(307,1711473419906539573),(308,1080973871396167761),(309,14020088505352818434077),(310,128105521225768),(311,6789194543930004275240),(312,8560118009300832780328),(313,8560081975006121230376),(314,132506789158952),(315,139103321989272),(316,8560118009300698333224),(317,3910998008641286946860),(318,1153058409375342632),(320,12987016787981905403921),(321,12483674284),(324,1400675013006532637),(325,567611759503734255397161606097245829398557),(326,15385147558008279416877),(327,126034501461787381667758092),(328,96718677764131257546350633),(330,14631420108),(333,8560118002701749501992),(335,594278926082371299975776837767),(336,139104932864184),(337,1153027619828244520),(340,3468379737510031597588),(341,37782916796570230849773585),(342,11327897825714721641834761991533546993123594772505),(344,7261379967204795688013401380429890),(345,1860040527677186086),(346,1139547611097505956),(347,1835104),(348,1148557009039663156),(350,9150143542102130597910),(351,999920074092650643),(352,692767312315053783773469437102473176219223132634790150150),(353,16108085391),(356,122113314174702018139258909),(357,57123700556860616949809172),(359,8191286718313780134033),(361,1116998822809247880),(362,869295894159401012),(369,20771479613848891558049950345520660497),(370,277330607474187983474303238160),(371,170159960956092728983171897872026945519648),(372,106114751782952),(373,97318524297256),(374,132503030849576),(375,8117436673481679872040),(376,8892321541560777023636),(377,132503634845841),(378,106114751766568),(379,97318390079528),(380,132503634845736),(381,10268893316),(382,589381023897765561677903025947682935980036),(384,106114751537192),(385,132504104607784),(386,132503030603816),(387,1715931937006731286),(388,39881545949709296881284768027238563976),(390,11419163613188545884024683317442667479610828144646),(391,3209972179399069605907),(393,923348435066822791),(394,614076293828537355353701097525),(395,11327897825714721641837237871538303755230229241878),(396,766332336755248512893345416294441024363788846775522238486),(397,20771337609743961784390296084672593940),(398,8117288054694178087052),(399,37782916814576383022219300),(401,1148557009845362845),(402,13490135173),(404,103916265316404),(405,103916265185332),(406,141303955857504),(407,5111711971772292256281481385705525),(408,103366442385460),(409,103366442254388),(410,101166076821556),(411,103365100077108),(412,846777896022474804),(414,93393689006820155724308521),(418,29319661174411294348271641),(419,106115287646248),(420,136905372475432),(421,136902151184436),(422,101715093651496),(423,1333127616471048228),(424,136901614051380),(425,1116972981668667524),(426,136902151184424),(427,1135044010664796361),(428,136901614051368),(429,864792843481686057),(430,34156139261156903793066016),(431,631422265490741918531276832820),(432,1116998273120534569),(433,170428396429334),(434,32039854985043498058162180),(435,1711436585126035507),(436,4612194980714644938788),(437,4612122919274396909628),(438,614085361879020636341609308292),(440,63145469517483154905729446549880422429),(443,89766468641456619992219689),(445,15089999660526313381934),(448,1711436584052023325),(458,93695662018141302076833814),(459,307041168527758110209454997532),(460,106115557187636),(461,15348254055017117622289),(462,170159960956085300738510200796957529964569),(463,103916399468596),(464,139100906020916),(465,139100905914525),(466,106115557072948),(467,106115556941876),(468,139101174472756),(470,4612172460519565484064),(471,77681158625073229311574068),(472,103915527053364),(473,139100905906228),(474,139100905775156),(475,6457081081462711713832),(476,4169401061503622676497),(477,1121528813736173752),(478,1135012671898484789),(479,631422266376370301448219918388),(480,2535581008456349549484620588163116),(481,3210012724991264759828),(485,6287809446716622969688733140688914),(486,1393950400152230501238458192518969213311164441),(487,140200686117036),(488,9150490390198179332136),(489,1153058409375014952),(491,71115989949248703876587916558055243805),(492,9408839372927153684625),(494,1117010368754163737),(500,136905372803112),(502,139647976177688),(503,136904835899432),(504,1153045214430617760),(506,136904835670056),(507,132506789388328),(509,77378373754336014173110312),(511,614091105309861620134927605769),(514,136901613223976),(515,32039855025575894636969988),(516,7379206589574336405571),(517,2398355981898344538134),(518,1117024664621219881),(521,1117024664621449257),(523,1459208065542299657),(524,1459221259950268420),(525,15100780691),(526,1121528813467148328),(529,37782510878124768871424032),(533,1026932878649892996),(535,130881125451460201851355168),(538,56992942494026718692379856562190073860),(543,7674624745369370665000),(544,72845344517507293060857896),(545,633897844408075202315341512864),(546,117661570228358),(548,11363649242107861958661),(553,34155733401252737667211269),(554,169878103597078),(555,42041865998557383451001102557035962400),(556,8194373286363085913979190149120020),(557,1044952774784123013),(558,8892267502764704342056),(559,1085495068914720932),(560,99141067694259250158682137),(566,15053020595190753755202),(567,1135030266232430748),(568,614078711089700586282214195225),(569,8301904129062719234088),(570,10920688686960707051527),(571,215),(572,77078319244940828349309135),(573,36264691438284659809163575032249951851341561561092),(574,1182062011631151234645120477179426128735338500),(577,1751958533525987372),(578,114860939934234693262360653),(579,37782658542151550118395921),(581,29319919505397215320522769),(582,34712057837009096456689305059443140879224660131844),(583,126035128835749417312296977),(584,11400650838088157200425),(585,123709890969806),(586,77380661411830275188195392),(587,8855513638850856026253),(588,77078171598913599854870592),(589,1932092070642745363),(590,125907839983764),(591,454911394677334041),(592,309519165702288758200581988377),(593,9408979013652660330548),(594,9298280541413594177588),(596,4612122919273859915805),(597,1153058407227531316),(598,1657386792527716400),(599,93394131737687874263891990),(600,1157564205139959860),(601,255944016192933683448195731963161951149980252639535126),(602,4169256928721749934102),(604,120959769223302),(605,6493974569610130808872),(606,6383294111765278810152),(607,119998505561551667107930121),(608,96723215802817967316017181),(609,59544208811001203646799925),(614,12986944724889437282336),(621,15100780596),(630,123709689569481),(633,72846562295392469364818062),(634,9335169526511141658664),(636,1616847795590176809),(637,1153045214631919776),(639,1153045214564786336),(640,74961813094416700242567209),(641,1148541615004664012),(645,9187564039927376380049),(648,1153061707440529568),(651,1148550411231920273),(653,1657456617690325089),(664,1540298698364862486),(666,15237433991083321770006),(667,2292174755704676234238833057022001),(672,20771459314105104266954791054062305288),(673,101709120864280),(674,9335065912928218030121),(675,12986944724889436946449),(676,72845824349043035194138760),(677,1148554260529291457),(690,1148524018388074536),(691,5030535279846988989314553597992989),(692,61147023387110355373454437032139374636),(693,77076548127784934516637841),(694,139103120875677),(695,9371972872286262173737),(698,284383374490709482684449560471124306729651076319191044),(699,3579060206902842753046),(701,16980353230),(704,9408979024647776108616),(705,65804493416521889230372855713733558332),(710,32040039506532928642973762),(711,70125113998062017532010536),(712,77379554359468630515884072),(713,1153060608935690441),(714,284378078587808678544421176438907558502955178176749572),(716,12987016787980898770969),(717,6789122479188268449832),(731,14905446628856175140881),(732,1153060608935731401),(733,7674624743720103247912),(735,9445872508401713119451),(739,62568294459168825069862952),(744,15385251158945677746236),(746,8117490733720444018833),(747,9408979014206778736845),(749,14698127508),(750,29319845655362830996938769),(751,1148557008301170740),(753,12987070839973862809632),(757,1387177408263987241),(758,508965587604021296),(760,812186593374793230411010482246),(761,1860047125082587199),(762,1711436584052023349),(764,77380661308234286330216464),(765,80274080735272),(767,18777495616067495222860172621615841324),(768,549947482372173121937183028115564302221316),(770,86322065752196),(772,72846230033291969760231464),(775,3726571104149061410857),(776,84122639941766),(777,72845344589571485041041544),(780,1153060607928680605),(782,1085480223628271656),(787,8560118009301369651240),(793,13429734148748914237484),(794,307042076661112988414421516332),(796,5030634334696799954171929255551016),(797,1085487370991141009),(798,8892312514568165326888),(799,77077212075463599038013581),(800,97018510872071210799415301),(801,71947000852865517071402903957160591385),(802,153825244167900085384597161623052617924612),(804,1121528813467541688),(808,1648379043718479918),(812,454892702174224406),(813,1143998422354206773),(814,123708212748441),(816,4340950691436439894696506841768078),(820,614091105309879644986851598476),(823,106389051217826614836723729),(825,37780887361960107594399752),(827,1026941675346919621),(830,103366442295348),(836,106115557081140),(842,106115557081245),(843,14765154356),(844,9445746381770670342316),(849,139101174472878),(851,139100905914420),(855,15385147562958698979373),(857,101166747983924),(859,1153060608935755995),(862,1139534413132136472),(866,68457533957671618096112140413527310342),(881,9408924951217289035828),(883,9408979020801700782132),(889,1751936540138848260),(890,9445881505703014105245),(891,1153060607593275566),(892,1787965337157812228),(893,227053312294950),(894,9408924942419383951412),(895,1823994134176776196),(896,1842008532686258180),(898,15385147558008749203476),(899,423386198627917846),(900,9408979020803647176756),(903,178283314408939000453610389508),(904,15369142405),(906,3350793),(907,77078356138423475256852532),(908,1148513574035103796),(909,3481873),(910,1751958533056086060),(911,1769972931565568044),(912,1033125766064871882756),(913,3252501),(914,88514981232656),(915,421967749281364226408571249602037341683733),(918,3449113),(919,1153060607593136285),(920,3514649),(921,3547417),(922,1139543211641413806),(923,3318043),(924,2629917),(925,9335043388883103547537),(926,125909182554260),(927,3547421),(929,517521505343009488080813162653),(930,3252517),(932,3350821),(935,3449129),(936,3481897),(938,3547433),(939,1148554260529029216),(940,14499618272979467206722),(941,1783483730447679532),(942,828746454008995975),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,1638472),(949,4611978786491584528416),(950,4612235516959581970452),(953,3547445),(954,17114325164),(958,3547447),(960,1153027619828146228),(961,9408924951217557684381),(962,1802261),(963,8560320688878599569460),(964,10537312390),(970,3547457),(971,3252549),(972,139651466821732),(973,1463728157374275628),(978,3449161),(979,3481929),(980,3514697),(982,1715938534814793778),(983,16711680064),(984,14610298737421724516418),(986,1121486477437599796),(989,2271892346101135253292025345753104),(994,3514711),(996,1153061708514320556),(997,51177306242105847302383458256748167174),(998,71946615422697772792056404920250810372),(1002,58337459945912690623447080),(1003,136355616727140),(1008,3514721),(1009,68916188137897948341239860),(1012,3416421),(1013,3449189),(1014,3481957),(1019,170427859410966),(1020,3481959),(1024,123708817088660),(1026,136354073264332),(1030,4169459615997574381606),(1031,3481969),(1032,1396163716797767705),(1034,1010270297401675909507230244912),(1035,4612194980714644938793),(1037,1148541615004549255),(1038,140754468700333),(1039,136344341127193),(1040,136352863952921),(1041,37783101282021518969380881),(1042,112713432015001),(1043,14508622630536774728990728),(1046,32039854985043498058162213),(1049,15790975927630359339028),(1051,1148557009308385505),(1055,1013422629590343732),(1056,138555109744740),(1063,15101173961),(1064,874017707479719994492186886169),(1074,86321931657268),(1075,14765236276),(1080,623994321104874625787826085913),(1084,366468034729754582889110405137),(1086,144295842390971137499199812168315419279364),(1087,37782916774043986040168465),(1090,1135037413527888044),(1091,114859390407724804742627350),(1092,17114595424),(1093,101715093749800),(1094,881502772208323254499223568389),(1097,9298280511169976664088),(1098,309514329740872973494287368224),(1099,250093206785087918140614320157),(1100,6789090951241090170896),(1103,309519165960538665034744758289),(1111,141303955292224),(1114,106389641527147772022104089),(1116,37781330218939061262123040),(1119,136349240836228),(1122,19647258416744840498020384),(1140,3468379737511440883719),(1147,7637744768020833730696),(1152,141303955292272),(1157,34155733495852522185310281),(1159,10367579129515149041681),(1160,2924897),(1165,3383639),(1166,14765236377),(1167,3383607),(1168,2287567419519688425480),(1169,2287634973514098982932),(1170,3416445),(1171,37783101264009320020279328),(1174,486444288314777636),(1175,26297162157915840696205332),(1178,170428463489046),(1180,13489971252),(1181,3121521),(1184,1013411081497002120),(1185,1612350795784314959),(1186,17247993920),(1188,2892061),(1190,14765203508),(1191,136350247157824),(1192,3121473),(1193,1148557007965921332),(1197,29319919527919614859722784),(1198,391853304453603350),(1199,9445872431974513549353),(1202,2892097),(1203,279803768797938281253037219872),(1204,7464206541237121841307667608764460),(1205,2031831),(1206,2031702),(1207,1603350194404761668),(1208,9408771827179080302737),(1209,10330505473188882989061),(1210,140204712927420),(1211,37783433377478384651042854),(1212,2629943),(1215,262473513872351464558688509956),(1216,936859236700397701),(1217,9408839379524223475862),(1218,9445818456959310438560),(1220,2039894),(1221,3023207),(1222,136349710721076),(1225,262470492037476332793191841836),(1226,29319919527919614054105110),(1227,103366442246196),(1228,309519165960660268824102510624),(1230,4612122917624860950560),(1232,15385147566807594008612),(1234,707149264069992583),(1235,16979828884),(1236,3416373),(1237,29319919505397767626555414),(1239,77380587588826831726772276),(1242,1013396238090027144),(1243,3383655),(1244,563012082606710825),(1245,14942159957622517809158),(1246,1153061707440586905),(1249,4612122919274396745760),(1250,309515538777373061912037949457),(1251,26296534932603932594405401),(1252,37782510824075525559132180),(1254,112713432014996),(1256,905307647808536721),(1258,1855518784765788192),(1259,4612235510912603635741),(1260,108202587390580814418116649),(1262,7416419867934143488133),(1263,2629929),(1264,19647258416744840497987604),(1265,127558718398628),(1267,37783433305389451108974621),(1268,2892105),(1269,29319845686892427106058248),(1270,900803498021822473),(1271,13208323652227797712937),(1276,9932873797),(1277,37783433377471237355864141),(1278,1589839394113216572),(1279,8437762201607201129485884954189846),(1280,37783433305410893599178784),(1281,169328817643556),(1282,11990861078954968186946),(1285,1072088114281993257530836820006),(1287,2810167),(1289,37782916796576829731733536),(1290,29319919527907518889558048),(1292,391853303111426070),(1293,19647332235247982129446932),(1294,12987016787981905764384),(1296,9445818464106941382829),(1298,633901471333153050184327495884),(1299,37783433354935644281241632),(1300,3468379744108309430294),(1301,15385147562956551528489),(1302,14020088513050473668653),(1303,34156249986663390040768556),(1308,13577366650331427348521),(1309,12101573072442572193800),(1310,1540284404982276118),(1311,24181209932196912868540433),(1312,12101573072442572193860),(1313,15385147569556373078084),(1315,29319845686869884097708052),(1317,34156139337732942207516704),(1318,17114554525),(1323,101166680801332),(1324,24181209932196912868540424),(1325,1657456611449118793),(1327,8117414155484079988869),(1329,8276094665860639745236720230613024),(1330,12987070831177568067609),(1331,391851653843959830),(1332,1261030437799796743),(1333,14647043593583743614985),(1334,19647258394216945212899336),(1335,19647258394216945212899348),(1336,7895913613911538196614),(1339,9482761497898112516288),(1340,479138344104290253687573984152316280881156),(1341,127558718095493),(1342,1860034479557951510),(1344,72845455256526777952116878),(1345,990895282853224595),(1346,126035128835757662777286697),(1349,86321730322579),(1351,4868332964281059952614886513688712),(1354,3925312291963820732886496538083328540830539796),(1355,140204713058509),(1356,12987070831176427577376),(1358,76773578668008140660080656),(1360,14020088513050473570349),(1361,12987016787981905371153),(1363,11806353092076122742801),(1364,2398355979149968146454),(1365,1144044063294783588),(1366,1144024262353690649),(1367,13154590772),(1369,139653078032412),(1373,11806479192864883712025),(1375,9445818464106941358256),(1377,1860047125082587158),(1380,96718677764131256136867865),(1382,7674638264415596716168),(1383,842263300809064500),(1384,309519165960682786820964196377),(1388,828754151395762311),(1389,15385147569556372815908),(1392,1153045213423935648),(1394,11364347410004689985577),(1395,9445818456959444705440),(1398,986376289861664908),(1399,101165808427141),(1400,16979828788),(1401,123314603042287727034376258),(1402,10330361346456203501573),(1403,129757741097012),(1404,140754468741308),(1406,104466222637213),(1408,15385147566807593812028),(1409,1080981571735781447),(1410,1148557009375043636),(1415,1144046256411516969),(1417,1135012671898640540),(1418,14508622639543973983731729),(1419,1080969473349263401),(1420,196819964174377),(1421,125908846583941),(1422,8781650092015966797969),(1425,13577312604387119865903),(1426,16980385940),(1431,9298059818841827450941),(1433,1121502421094473780),(1434,9187491980684071280797),(1436,11806425149670160670752),(1437,14765236371),(1438,3023129),(1440,9445872508401712857260),(1441,309519165960660268822827343897),(1443,196819158614057),(1446,140754468577468),(1447,1153060609472446652),(1449,14942159953224739758086),(1450,1396163716596441095),(1452,62871559003799854209179781),(1453,9408924951217557602464),(1459,1148557009039663292),(1460,3468379719917845553172),(1463,10367633169960086642720),(1465,1148550409084174481),(1469,168797668150216573936684183442075429158916),(1470,4612235510914549817373),(1471,1333088032240345093),(1472,693269394247027544480156811270),(1474,14508622630536774728974344),(1475,1148557009375166637),(1476,136900204765236),(1477,8892262985418631422092),(1478,1148557009375428796),(1480,122113314174702019414401056),(1482,17114792022),(1483,1445681871416770568),(1484,1116978477883990077),(1485,103365100068916),(1487,1932097572630560800),(1488,71946615422696261560994911438455848964),(1490,139104865722574),(1492,1117025213370474697),(1493,125357748551812),(1494,623994625845600194305648066696),(1495,86),(1496,11806479192864413949969),(1497,2941239),(1499,29319919527907518755242016),(1500,1153045214564819104),(1501,14508622639543973983731720),(1502,13577366650332836921392),(1503,123709756670112),(1504,8855446076609772716231),(1505,12987070831176427241489),(1506,12987070831177568362525),(1508,1000287590675154022842249773078),(1509,11363757328498919055401),(1510,37782510824075524149846038),(1511,1711436585126076507),(1512,37782658519626953905217568),(1513,4612194975767178092576),(1515,2398355979150169473046),(1517,1117003217700716560),(1519,136349710721158),(1520,2089046),(1522,1753174),(1524,16711860310),(1527,13209309964186497179680),(1528,13134644785966536564809),(1529,1153060608130384072),(1531,170428664791087),(1532,10330505473189151449105),(1534,196819158704207),(1535,1765472634030112814),(1537,7674638256168252850309),(1538,1117012568382750917),(1539,11806479192864682352657),(1541,14020088513050138124341),(1542,12101519019901194911749),(1544,905324690909896837),(1545,47833453740057),(1546,828750302635278483),(1547,1153060609002873052),(1550,13577312604388260847633),(1551,4169450602750603173905),(1552,10330568530181004402708),(1553,101165338599559),(1559,309514329740872988338164072470),(1560,9408924951217289167001),(1561,136354543149262),(1563,34156213124698791014170662),(1568,140204712665245),(1570,63145470000283397004500115044417675293),(1571,1802309),(1572,15369732297),(1575,3579078225696647258134),(1577,4612122917624860639254),(1578,8191210155471317213326),(1579,279804977834402324929709416477),(1580,4612194980714980483113),(1583,12987070831176628543513),(1584,10330568523584135995417),(1585,10330613566177009647636),(1587,9445881505701805949078),(1588,9445818456959444811977),(1590,1657386790648406057),(1592,1148550411231821977),(1594,140203907473601),(1597,1013423728363749521),(1598,15369576596),(1599,139104932864188),(1600,1153061708313141438),(1601,1153061708514320574),(1602,139104060145821),(1603,1148557008569901229),(1604,139104932602013),(1606,2039875),(1607,309519165702428384634585186336),(1608,2398355985747843219478),(1609,8449347462419258081413),(1611,77380661375799826956157078),(1612,2535581002713029497046704324870164),(1615,1153061707440685213),(1617,169328817643540),(1618,139100570230836),(1620,16979828889),(1621,11806208975238779346969),(1625,1148541614803345562),(1626,1153061706366836926),(1628,67),(1629,1135039063399170237),(1630,1712333),(1633,72845344589573134576918664),(1637,1117020815994978345),(1638,11806353092076257116189),(1641,127558717841460),(1643,1148557009375502556),(1646,887310291930628229),(1647,16913473660),(1648,11806479192865823432736),(1650,99143871148963304418385990),(1652,614079015092254635833548767285),(1653,51509734935511209227198982651962769412),(1654,123709756219444),(1655,8818588620008420090052),(1656,34714098371530974360876913147404806476809793323014),(1657,125909182521497),(1658,1860038328989499417),(1664,6789090952341408063624),(1665,140752589643936),(1667,15100780697),(1668,106390084321065883868069917),(1669,12986944727637813633041),(1670,14832746653),(1671,19646815640837277326950417),(1672,131957302001805),(1674,11363433067675876794373),(1676,1387177409069359124),(1677,562985691508899862),(1678,1148554809278275729),(1679,309519165960660268822827368477),(1683,1540278906820042774),(1686,170430141087763),(1687,119988322697587809748828164),(1688,1116971878934913053),(1689,140204377366732),(1690,13577312605487772540976),(1693,12101501009351378804804),(1694,1860157077788606486),(1695,17114005528),(1696,123708548292741),(1699,15348254081406537539601),(1700,119687567288493311217205314),(1701,120959769190533),(1702,1396163717401845785),(1704,170428463489065),(1705,309519165997544756919495245870),(1706,125909182669001),(1708,6789122481387425939592),(1709,1477228511902638148),(1710,1860038328989302809),(1711,1950163646374445088),(1712,7563885732483294199948),(1713,130870131137938629264220189),(1714,188022797295635),(1715,1013431975908999325),(1716,10773132750418941878293),(1718,15385147560757058314260),(1719,2150175606465101724096830399414301),(1720,1072075721021279122924192833544),(1722,3726557590600124866568),(1723,828750302903738518),(1725,11363649245956354228265),(1728,51509734987504993662127755057839620100),(1729,10920927390935567114248),(1730,486444288314810409),(1733,1148550411231764633),(1734,15089828501747556081668),(1738,17613731421256547063769279142847102980),(1740,122105677222655503525879852),(1741,9408911458013143376062),(1742,125908846616709),(1744,1860038328989589545),(1746,1787976885251268612),(1748,196819158556719),(1749,12987016787982040137801),(1751,563012082606710829),(1758,1010191111911895880212456988738),(1759,1711436585125814331),(1760,1245208),(1762,11363487112520941248532),(1763,7305658333200229924999),(1764,13577312604387119996969),(1766,4612194978516762591264),(1767,7261949488229296514077669797855248),(1768,196819963920425),(1769,1819512527936544812),(1770,1121506265894813760),(1772,9445881522749135691999),(1773,1153061708514443439),(1777,14020088505352482988085),(1780,15385147558008749203492),(1781,195719848296484),(1782,2064508),(1783,1022615853111018767876459323414),(1784,37783101282034713646080029),(1785,8560226112736668483719),(1787,160944597998847164221300547592),(1792,11363649248705133297709),(1796,59380406329385),(1800,5111761501465224958596606862622853),(1801,1010196854899879905402200621122),(1802,1148557009912299708),(1805,136349710737540),(1806,1117016417277452433),(1808,10330613578271906013204),(1809,136354543165644),(1813,1116984526607818884),(1817,9408924968812025708745),(1818,11806479219254303629329),(1822,309519165702432890982991708228),(1823,1139547611097530552),(1825,4169401057656271274006),(1826,196820165476399),(1827,1540282755446284295),(1828,16711352344),(1829,122113314206249757129834525),(1830,1148554259522642124),(1831,16712073328),(1832,8560253131035562279046),(1834,4612122911576070422557),(1835,16020111946448387969302548),(1838,1445703311289425927),(1840,9150670551779823460556),(1841,279796514357392208362425425928),(1847,761925),(1849,7637857366808617689224),(1852,11363464594521126412293),(1853,3578961113414436593686),(1857,99136086609449551411879953),(1858,51177427936563469212387985891740778502),(1860,1117003218775326857),(1861,8818480529768602697864),(1864,8892267488468502978696),(1866,7637857358011517993096),(1867,1153045214430617801),(1869,1153060608197370013),(1870,10330568516987066195975),(1876,9150274191577006022788),(1877,1391667813751791620),(1882,10330469431197724491796),(1883,106390084321065883868045337),(1886,4612122915423555657753),(1888,16711745608),(1890,1013430876330598560),(1891,9445872508401713160352),(1893,16979828883),(1896,9445881516150522241184),(1902,2150098845719558013830939430526982),(1904,1026935627428962436),(1905,96717644530288697423372305),(1908,1080994217999040589),(1910,125908712800453),(1913,7674566190327542120583),(1915,122406174444905658178486278),(1917,1387164214594281513),(1918,238048428597289),(1921,11363649242107862032389),(1922,16980336836),(1923,5838675975),(1924,10773348923201055662093),(1927,18135842874288826065534996),(1928,3579060196456140087321),(1930,10330613578272711319569),(1931,1117002668414541833),(1933,1612344197774909481),(1934,26297088384450344740110344),(1935,1153061708514320559),(1937,3210003713942310035476),(1938,26297088384471235930824712),(1939,47833453764633),(1940,47833655091225),(1943,1117002664589467673),(1947,552147553871704218008820039700),(1948,1153060609002873057),(1952,123314344747334449559576642),(1953,973052910991602402545413726274),(1956,12986944719391476154397),(1958,168797668150216573936684183444274720972806),(1959,8560226109437798195345),(1960,122113314206249757130063904),(1961,12987016787980898795549),(1963,11806208965891655467037),(1965,1144034166146932881),(1967,8276094662233603991441753449431069),(1968,1010191112170163810792387452994),(1969,1365185175439622160390),(1970,53171412006152339592386521244270592029),(1973,446468079699696563647250176208109058965570),(1974,435580207154399965940830382033066099327008),(1976,15089733919008555704326),(1981,1044949476249731207),(1982,139647976374296),(1986,1540282755445891079),(1987,141304224686144),(1988,26296830094016060927975446),(1991,9798992004),(1992,34155733495849772466307094),(1993,1148557009375502524),(1997,20771337609745775394498664061647290372),(2002,140204444491933),(2004,11806425149670160539665),(2007,4611978786491584479254),(2010,15101100189),(2011,13577312604388260651025),(2012,1013423726082072711),(2015,767549120781034768296862334980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743053 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c4327837110e5 0x7044928ac30fbe 0x4dc3d187a10f4e 0x22f4030814108a2) (w 0x237421984e3003e 0x23fc00e88d108ee 0x241c1ea81e90b0a 0x22b415e801f1116)) (q (w 0x17c43268a04803b 0x386a09bc66d0cd6 0x4dc067884905de 0x156c439811702ba) (w 0x16b4030854f0aae 0x1e9c40787d908a2 0x8d40e487c31236 0x23d445e8f910866))) (q (q (w 0x2344271836b003e 0x7423b88dd11fe 0x7c44582bd115a 0x27c169801e803b) (w 0x7c44588ad003a 0x68c1d580b8803b 0x2e60b88a830a42 0x33e1818c31120d)) (q (w 0x27c1694137803e 0x222c09b801c8313 0x237200ec8ad003e 0x7209bc47702a6) (w 0xc428041d383c6 0x9fe40b8840845f 0xaf447f822f03a5 0x3bec3eb41d3803a)))) (q (q (q (w 0x78c3fb87771352 0x386c60a88be845f 0x7a416980a3012a 0x7411781d28147) (w 0x18e0318904803b 0xff420082e90d45 0xa7c5ef815c83a7 0x34c44f5422f8132)) (q (w 0x156c00480610132 0x138c00f81e910e6 0x10cc47f890707aa 0x11dc46e858511a2) (w 0x5c40a08d588013 0x7a42c281c10012 0x2648383d5003e 0x138c2d689fd1215))) (q (q (w 0x50404c80b8857b 0x156c439811702ba 0x2e600f81e90a9e 0x2e446880090579) (w 0x1b423b88dd11fe 0x22b4093801f1116 0x7c44580cf003a 0x62400f4009915a)) (q (w 0x22b400f888b0012 0x321c6ec8c968013 0x1ff478d406d8d96 0x21cc03688ed1ac6) (w 0x49c47a89071882 0x22b400e81e90012 0x11dc46e8905003e 0x376c39a40b991a2))))) (q (q (q (q (w 0x2a5c63a8d33174a 0x22b405c8f87120e 0x223475540b9920a 0x1dbc3a887ed048a) (w 0xc447682151df6 0xf2a05cc0090172 0x97c678823f0d42 0x1d543b9892504ba)) (q (w 0x3a0c3d587a30efa 0x4cc18585890a56 0x33e16f8079026a 0x10cc6d087a11d05) (w 0x234447a88bd019e 0x33e23b88dd11fe 0x179c7c781791dd9 0x1244501820d14f6))) (q (q (w 0x23fc40b88ed081a 0x47a0c4c0bf0ab6 0x3140c488731a1a 0x14ac0e081c5017e) (w 0x33c42489710b0a 0x23740f4812707aa 0x14b208fc01f08ee 0x1a0c31487011b7a)) (q (w 0x246c35686b10206 0x1f6c3ec89251ada 0x138c1b5855b1b56 0x45c24e856a8313) (w 0x212408f818910e6 0x49c47a88bd019e 0x23b446881350266 0x7c1ea88ff102e)))) (q (q (q (w 0x24483847711ba 0x33e05c88ad003a 0x195455f849d1995 0xbc44028b5b0d2a) (w 0x156c4398117149a 0x31d436a81e90a9e 0x11b43198124823f 0x1bcc38086b10ffe)) (q (w 0x1fec10989250f52 0x37442f58a030fea 0x1b0c307864b0922 0x16142c385890a56) (w 0x4d409988f5117a 0x23741ea86d50cc6 0x1c047a0412588ee 0x1ab45bf85ad0d3e))) (q (q (w 0x20a43a587d91946 0x10cc1228da10922 0x22f4483811f024a 0x7c09a813311ea) (w 0x33c23b88dd11a2 0x2e4456801d0012 0x2413f88fe819f 0x47e06780b90d4a)) (q (w 0x21cc4128a4d1009 0x124477d41258ab6 0x14a415989ee8313 0x6243b487f50c5e) (w 0x3bec5428e090b9a 0x31d409287d7048a 0x7c23b88dd120e 0x22b405c80cf023e)))))) (q (q (q (q (q (w 0x328a004c009003a 0x1d543b9825b01d2 0x10cc12284510f56 0x37a43d1401d826a) (w 0x1e5c6d28ce50426 0x21ca05cc52b1a92 0x386c06440cf9952 0x47e38388d08193)) (q (w 0x110c0368127026d 0x1b600f81e907aa 0x2d9c5a6801f1116 0x24140048375128a) (w 0x4964688907115a 0x7c092806d00c5 0x25145b38b4d11a2 0x22b4482800906ea))) (q (q (w 0x25145a78c75120e 0x241ba88ad120a 0x2bf41414063920e 0xf541fc82e905ea) (w 0x21cc0fa890706ea 0x22b400480630726 0xdb2036c01f1116 0x1b2092c2bf14be)) (q (w 0x8a412f413783c6 0x3a0c3d5875504ba 0x34320c4c07905be 0x624424812512e2) (w 0x4dc09381330a56 0x23441ba88f50b0a 0x21cc0fa847711ba 0x23fc00480630726)))) (q (q (q (w 0x241c1ea801f00da 0x47c46e4125915a 0x47e092847700da 0x22f46d088090ad1) (w 0x24031839106fe 0x1b4271847711ba 0x4de09288ff11a2 0x97c12e823f0795)) (q (w 0x17520c4c07905be 0x25c42b581e99a1a 0x1df43aa81891092 0x4cc09b8dab0fca) (w 0xf54092811f024e 0xdfc483837511ea 0x18c1c9887303ea 0x1b423b88dd0012))) (q (q (w 0x7c45688ff11a2 0xf5457e878280db 0xe4c439806d023f 0xdd4456890700c6) (w 0x46c1a940638012 0x1b64e881c50216 0x23d46b187fd13dd 0x222c01888ed071e)) (q (w 0xdf445688dd0146 0x18c00f8ca910e6 0x28e0048477120a 0x31c27882211c35) (w 0x7c1e880628237 0x2ecc3fb4125915a 0x2a2c744413793de 0x4dc093818982be))))) (q (q (q (q (w 0x7d4018811711da 0x21cc03188ad003e 0xdfc1c881250726 0x1842004c0090146) (w 0x259455340638216 0x23475440418082 0x4965d68d0c8147 0xcbc17f8cc30cd1)) (q (w 0x4de00f811715da 0x4da0fac57f0e75 0x241ed85a3024a 0x75417089e0824b) (w 0x4de004830b070a 0xa0c402836f0a99 0x2e3437b881d1906 0x8a63638ddb152e))) (q (q (w 0x342c6418d5f0fc9 0x1b1c114854f174a 0x35403386f884ff 0xa047a481831a92) (w 0x1e443c9871b0fc2 0x4dc1f380fb0206 0x22f413f88ff05c2 0x11dc46e890711ea)) (q (w 0x1614004838503aa 0x25fa033c8d109ca 0x37a42478ce10206 0x1a844c987950e0a) (w 0xb5c16687e50fb6 0x156c72a8d0b1402 0x23d445e8067120a 0x161c004838503aa)))) (q (q (q (w 0x139423b88dd0b12 0xbdc3ba406791a2 0x79c05f829f038a 0x102c7008dd281ab) (w 0x1d8c3c68da51352 0xc2c0ea8f651a92 0xa0a09bc5890b0e 0x2014286817b087e)) (q (w 0x7040628521084e 0xa7e0f382cf038a 0x23dc02184270a19 0xbdc21f80af044e) (w 0xb3c5d2829e8087 0x2640f380430eea 0x212400780d500c6 0x241c0bf858500ce))) (q (q (w 0x7c46880090b46 0xbdc05b80e4853f 0xa0c4028eed1dc2 0x3140bb81790a42) (w 0xb3c0e281c1174a 0x1132159c09903ce 0x1be420781031cf2 0x3d242a78d490a42)) (q (w 0x26a43d287e10b6a 0x14ac3c6878f0f26 0xf1464883e3026a 0xa7c45f80e70566) (w 0x23fc27180d500c6 0x168c48388f5117a 0xc2c1c281d502fe 0x212400f800f0b0a))))))) (q (q (q (q (q (q (w 0x2374468800900ce 0xbc5c3400f88ee 0x1f2427b80c7005f 0x1b1c54b8229174a) (w 0x5fc483800f060a 0x19c42481e70b0a 0x37c4173400f803e 0x3562ad81d509c6)) (q (w 0x284a058c0b10881 0x89c26582a50c42 0xa0a057c43f015e 0x70440280c502f6) (w 0x89e0f382cf038a 0x2942da89490315 0x6cc60180db0996 0xdcc14141b382d2))) (q (q (w 0x1dd411381b307b2 0x2640f380b1015e 0x2be18289050ab6 0x5a40c5873907c5) (w 0x7140df80a5078a 0x1102052c0bf0976 0x5e41418805016e 0x7140e080c502ee)) (q (w 0x2c604c81e7059e 0x1fa46a48bf10f95 0x1e3408186f91352 0x27241428681026a) (w 0x1dd44eb8c9107c6 0x3e3c07380b1078a 0xc140578e1b014a 0xef42ad80d511fe)))) (q (q (q (w 0x21240f3800f120a 0x23d445e858500ce 0x5fc48383db003e 0x24185838503aa) (w 0x3e23b88dd11a2 0x3c240b785530319 0x11240138745064e 0xb6437f875b0206)) (q (w 0x391c39b83c9078e 0x3d4466683e71aca 0x1e543b9873f1236 0x16cc3f287db0fb2) (w 0xc2c1c281d509c6 0x28541e28c82804f 0x34cc114854f174a 0x1f2a033c6c7152e))) (q (q (w 0xcec14387731416 0x22543f28133026a 0x2f146178a15176e 0x23fc03389050ab6) (w 0x23d445e800f004e 0xc2c1c281d5120e 0x11dc46e88d10012 0x18d4107834e801f)) (q (w 0xd743a787e11e92 0xb743c787931caa 0x7542718b3918ae 0xba052c30b070a) (w 0x1f2427b80c705fe 0x8a44248ba503ce 0xbe3638a9704fe 0x1d8c6d286410591))))) (q (q (q (q (w 0x5e4402847f1a92 0x5a4031815d0146 0xb3c0e281c1017e 0xe140ea88f5117a) (w 0x16242c385850012 0x7c0f3847711ba 0x84c12340b1824e 0x22e43b582850d42)) (q (w 0x2c41e2877513ae 0x177442481e30266 0x23fc01789050ab6 0x16142c38589014a) (w 0x241c00f88f5117a 0xc2c1c281d502fe 0x94c23b88dd11a2 0xbe00483db001e))) (q (q (w 0x4cc1e482131741 0x285444a86a10fca 0x156c5be8bc5185e 0x259c47f8067120a) (w 0x241c47a800f005e 0x75423b88dd11a2 0x256a007c009070a 0xbe0ea855b0952)) (q (w 0x19e00f800f019d 0x1e2c3ec85e31ed9 0x49c6488ac30792 0x22f41618433038a) (w 0x23440ef830b11ea 0x7c007887311fe 0x23742c485870b0a 0x192c004838708ee)))) (q (q (q (w 0x1bc42c289070d86 0x2448283db0b46 0x286c02580e88163 0xf143b588b91f5e) (w 0x19c48283870162 0xc2c007801f028a 0xedc141404b8012 0x71470d8043015a)) (q (w 0x45c04c81df18aa 0xf6c37886c30586 0x241c00788731952 0x2de004801f0b46) (w 0x12ec06d81b900a9 0x2dc3ba80b305ee 0x212404c8ca900ab 0x168c2c2804b03ba))) (q (q (w 0x240ef890707b6 0x12e00f800f10e6 0x346450189bb1ea1 0x391c0338905070e) (w 0x1e543b9891b1aca 0x22f42d987e50fb2 0x138c23b88dd11ea 0x12c00488d111fe)) (q (w 0x77c1ed80548097 0x7744248ca90132 0x241c00788730096 0x15600f85a30012) (w 0x68c1978293036d 0x77c08b857d03d2 0x15469985a1016a 0x77442480991952)))))) (q (q (q (q (q (w 0x241c1ed801f0096 0x12e00788730012 0xf1448f8da50321 0x18a431582130f62) (w 0x161c2c480b10f16 0x259c59c835d118a 0x138c46e88f5117a 0x23fc468804b05ba)) (q (w 0x240338905070e 0x123202ac30b08ee 0x249414683c90002 0x202c3aa877304aa) (w 0xc2c1c382dd1026 0x1d8c05c80d08003 0x46e48a390c52 0x138c2c385890b4e))) (q (q (w 0x662c838705ba 0x374c6b284530dfd 0x246c5aa85eb1a32 0x20243be877304aa) (w 0x2c618582dd1026 0xcfc68c80e91405 0x1e34723891f1352 0x95414887c70f16)) (q (w 0x28ba05bc30b070e 0x28e431480b7078e 0xdac0588dc91a6a 0x51447a88bd0002) (w 0xb74271800f003e 0x12c0338905070e 0x237447f800911a2 0xf9a000c05508ee)))) (q (q (q (w 0x12e1c38ce10b6e 0x280c0148da50209 0x1e3448d89a91a32 0x1d8c391804b0f16) (w 0x16242c383871a92 0x1c143938de88053 0x1f6c31686310efa 0x155c54c8a130fca)) (q (w 0x26431e4055870e 0x35947238f6280cf 0x246c68c8a030163 0x16cc3f287d90ee6) (w 0x15403388490052 0x23d445e8a4d0c72 0x2344483801f028a 0xe1c000800f10e6))) (q (q (w 0xa6004847711ba 0x83c109847b1a91 0xb6c2ee88c50aae 0x16242c383870616) (w 0x280c0748bc880ab 0x26a45aa85eb1a32 0x2e443c5878d123e 0x32205bc3870616)) (q (w 0x9541108a81078a 0x20143f284f7018e 0x21243b1847f1532 0x16142c3858900aa) (w 0x29340ef88d1117a 0xc8c4828029016e 0x3c48388730002 0x237400f81450012))))) (q (q (q (q (w 0x59202ac8f508ee 0x343409380b5063a 0x77c2538577100a 0x3a438240b9822e) (w 0x30bc44a87db026a 0x2e43b185571532 0x15402089c31092 0x23d445e8a4d016e)) (q (w 0xe1c468801f028a 0xc8c482802904a6 0x237400788730002 0x241ed8477120e) (w 0x7c52680668053 0x40078873120e 0x2401481dd1092 0xbcc5c58d0c8083))) (q (q (w 0x18fc0b28983057e 0x2b40924055822e 0x21240e4801f011a 0x4004832303ba) (w 0x19e483800f10e6 0x5c469980b51ac1 0x19c70d88bf00aa 0x241c00f81170eba)) (q (w 0x724000800f10e6 0x94c01481dd1092 0x600483db0082 0x86c3f08f53026d) (w 0xc2c1f388c50f26 0x40c22c400f870a 0xe1418581370ec6 0x3602014c5890b0e)))) (q (q (q (w 0x156781804181f6 0x1df43b98ccd0642 0xa47a987e50f2a 0x23d445e800f05b2) (w 0xe14185847711ba 0x3d422c40678012 0x154c268851d0ec6 0x16bc7a985b30a9e)) (q (w 0x3602046c3850616 0x33347008f031aca 0x1e543be87731236 0x23d445e87e50fb2) (w 0xe14185847711ba 0x22f4033808d0012 0x401888ed11ea 0x3a2a033c8ff0012))) (q (q (w 0x10841e286c3196a 0x20140938e1b1f5e 0x33a448286f11a66 0x32a441281df149a) (w 0x27c0338873022e 0x2448383db0b46 0x2412033c01f0002 0x159c62c88731952)) (q (w 0x23b4004801f00ce 0x19e47f80010062 0x194c2778a210f91 0x2363638229174a) (w 0x264c6e986a113ad 0x369420540ad8ec6 0x26a41468f031ba6 0x35243b1804b0f1a)))))))) (q (q (q (q (q (q (q (w 0x156c1c2830b138a 0xc52025c5890b0e 0x79c02b8e1b00c6 0x22f40258849015e) (w 0x11dc46e83db11ea 0x241c2803111da 0x34cc0468905013e 0x19c13a801f0c3a)) (q (w 0x5ba02bc9070002 0x1cfc190818b01f6 0x1cdc13588350ee6 0x2b46e9862d014e) (w 0xf242ad83850616 0xa3416b839a814f 0x156c18580a7015f 0x3d3c01d8e1a814f))) (q (q (w 0xc14284806d035a 0x1d7a036c84903ce 0x1a8437f891f17ee 0x4d43c582190436) (w 0x333445c89d70266 0x237447a88bd0816 0xc4476830b08ee 0x24140048873070a)) (q (w 0x7c30e8d33011a 0x241c000806704ea 0x10b46d28534816b 0x1ab422e821b1052) (w 0x1a7c2898ba913ce 0x11dc46e88bd0a72 0xc4476801f0616 0x156c00483850002)))) (q (q (q (w 0x1dcc02a87048173 0x16c43f287db0efa 0x1d6c05c80a709a6 0x11dc46e88f5117a) (w 0xe1401888ed0616 0x24142ad800100ce 0x2bc00483c70792 0x24142ad80090616)) (q (w 0x15c05a83c500da 0x9d4699808d077a 0x241ed809f0c3a 0x19c00f8001120e) (w 0x18c0b3405590e6 0x26c0f380579846 0x94c44b82db1092 0x241ed887300aa))) (q (q (w 0xc4476801f0616 0x9d423340318002 0x2544ee842104a6 0x29346748ba91c36) (w 0xf6c018811703be 0x7c00089070012 0x46c402403180ce 0x45c4128a4d19d2)) (q (w 0x7740ea884910e6 0xf6c00f80310392 0x600089070012 0xe1c1f389510919) (w 0x260423784448013 0x582018c5091a96 0x80c70d826500c6 0x22b444588e308e6))))) (q (q (q (q (w 0x50456c826e80ab 0x7a033c10b00c6 0xf3a02ac00100aa 0x3874287406d85ea) (w 0x15c42e583f1197a 0x2f4c0818008811b 0x74417083c51436 0x241442484a7196a)) (q (w 0x23470e88050a9e 0x340c5dc85c5137a 0x23fc18588f5117a 0x23742ce81eb070a) (w 0x7c00088e308ee 0x2fc35f81c4811b 0x26a43c68e351092 0x57c07a80631a32))) (q (q (w 0x1674364890500aa 0x238c58d8e1b03d6 0x147204ac01f0002 0x29e00f809502b6) (w 0x2be0af87111c35 0x1e3400481030e09 0x7441708e3517a6 0x18c05780991092)) (q (w 0x153c61984a71f72 0x23fc47a88bd014e 0x7c46e81eb070a 0x21cc04686c9120a) (w 0x238c483847700aa 0x36fc6cc40098002 0x126c41a866d0dfe 0x1143b887731016)))) (q (q (q (w 0x3d40318d19021a 0x69c2a681690a3a 0x16740f585c30996 0x188c18f821b0432) (w 0x1041f040a78616 0x1df43b982c71a32 0x31c41a80e30f2a 0x153c61985bd1bc6)) (q (w 0x86410d8099014e 0x188c411831f1092 0xc2c47a88bd11da 0x7c0f5838511fe) (w 0x1b2448288dd11a2 0x11dc02a8873011a 0x10600088e3120e 0x25470d8c150281))) (q (q (w 0x447181eb1636 0x24c70d4095803e 0x18c057809382c2 0x2404a8c331f72) (w 0x7ac47f808d0082 0x238c00f805510e6 0x1e32004c9070002 0x33a471a80f5021a)) (q (w 0x352c1008e1b1092 0x23b431183db03d6 0x7c00088e319e6 0x9b4233404191fe) (w 0x386c42484211ce6 0x1e5467481671c6a 0x378c7dc883500c6 0x1042a78c330b7a)))))) (q (q (q (q (q (w 0x144467988ed0c46 0x241404f859d11fe 0x7ac00484470b02 0x238c02a83db10e6) (w 0x2600f8001120e 0x340c2e583f11809 0x18e70d89b48083 0x87c7658d9d0282)) (q (w 0xf6c23b80410dda 0x19742b981f700aa 0x7c00088e30012 0x212443c88ec8083) (w 0x50470e8387015e 0x1b2415f85c3120a 0x23fc5268c9f0b3a 0x238c2b988d103ee))) (q (q (w 0x10400f81170002 0x106468800900aa 0x238c00f8d4100c5 0x24020809f0002) (w 0x340c7304009803e 0x7ac3698c710092 0x238c00489070083 0x35da004c01f0002)) (q (w 0x152c129405583ee 0x447189070012 0x256000875680c7 0x28c4d48d471091) (w 0x58407a810b1a32 0x1b240f58941120a 0x447188ff011a 0x18c04a88ad003e)))) (q (q (q (w 0x154439408d920e 0x238c00f8063011a 0x10cc13040558002 0x23604a890680c7) (w 0x1540f58aef1c35 0x238c004808d04a6 0x238a02ac01f0002 0x241c00f80010082)) (q (w 0x33cc476405580aa 0x1604456890518b2 0x15422381eb0a96 0x241c00088e3003e) (w 0x241a004c00911fe 0x7c02a80091b16 0x22c2000c00111c6 0x21d443188d5032a))) (q (q (w 0x26000847717d2 0x9a403b84331e49 0x7b443188d51096 0x423b8be90392) (w 0x242200fc2b70012 0x237c43a88631d7a 0xfbc2f2405588ee 0x294046c62111e2)) (q (w 0x161c2c4835d001e 0x79c42583b905c2 0x138c47d8cb90392 0x240c23b8be5056e) (w 0x6c458838511aa 0x7c43a80330002 0xd541e281d2803f 0x1b7479481311246))))) (q (q (q (q (w 0x3fc46a801f0012 0x2fa443a8863039e 0x15415b800108ee 0x3c0464009856e) (w 0x3e1c288fb06ba 0xb1c17080671539 0x16240528359001e 0x6c4588cb90b0e)) (q (w 0x259c013400f89c6 0xe1447d8cb9001e 0x240c019801b1162 0x11dc5f2800110ea) (w 0x6c45881d511aa 0x2415b800110ea 0x1e946e74009803e 0x22007c91b136e))) (q (q (w 0x2004c0010d1e 0xd6402b401f8d1e 0x323c17340278132 0x79c013405589c6) (w 0x15e23b88de804f 0x9f2033c9890001 0xfd47b288b1115e 0x1e4c3f287f71ea6)) (q (w 0x1ca43988733123e 0x23ec65c813118c2 0x9e4163835c812b 0xfd404f84dd0c4a) (w 0x15bc1c2802906b2 0x6c02d88b111e2 0x240c019809510c6 0x32e42c3858911f6)))) (q (q (q (w 0x1f9447d81c68053 0x2da44918733055e 0x4c4630837d071e 0x25665c80ff1e22) (w 0xfd42a188af0d39 0x9c42540a38002 0x28c1dc802790c6 0x6c45440a38002)) (q (w 0x6c43140a590b6 0x16c43140a79162 0x29a057c0a70ade 0x405780a3070a) (w 0xa404a80010052 0x240c00480670002 0x73c0ea80a68053 0x229a014c0010052))) (q (q (w 0x23ba04ac8590036 0xa2051c86100b6 0x3af40534029803e 0xf4a057c0010d1e) (w 0x3d43cc40b587ea 0x156c1c98c9918b2 0x1bbc43180b51206 0x7c1ed86a51d7a)) (q (w 0x19c0148009015e 0x1a3c05340098002 0x754014c001003f 0x9f2004c009039e) (w 0x1a3c43a40af87ea 0x3263f080ca8173 0x2405cc0b90001 0xd543d74009856e))))))) (q (q (q (q (q (q (w 0x40048cdf0542 0x337c15081450a8a 0x212a065c0010012 0x3c3c0e484010602) (w 0xd5434788d517f2 0xf14098830b0dd2 0x328c3b887310786 0x162a067c39301fe)) (q (w 0x14cc3e985130c9a 0x53c25f8d270be6 0xf0c09888a10866 0x3fc65187691236) (w 0x32e42d180cf0726 0x4c422a8ca2819f 0xe4c03380d581fe 0x1004180884681b7))) (q (q (w 0x3c8c1e281c90396 0x22ac1e186e906aa 0x32c1c980db019e 0x2403380ff0002) (w 0x337c00d82768197 0xa60658028819f 0x32e455801b10b9 0x17142e58cbd09f5)) (q (w 0x19c0ca8ec081b7 0x3922071c0010052 0x36a073c2a106b2 0xa84592835b02b2) (w 0x39c36d83db0ae2 0xd7206dc00119be 0xb840e88823011a 0x1a3c013803309ce)))) (q (q (q (w 0xf1c3b5408d870a 0x302c2aa81811aa6 0x1a04326864f0d5a 0x1ff441a8b471ba2) (w 0xc8407d81030f9a 0xc2c122833d1796 0x17b465c8433070a 0x406d808d05ba)) (q (w 0x38c5f280290012 0xa60008ec108ee 0xa4046ce4f0001 0x337c36d85b88053) (w 0x36e01480090002 0x1ebc057c6e9015d 0xe4c06a40e38002 0x26e41ab809481ab))) (q (q (w 0x38c03380d50d4a 0xa4223813f0002 0x52206ac0db0012 0x20cc03087310262) (w 0x107c276854f08ce 0x19ca071cd551892 0xf1c02688fb1b2a 0x2fbc0e6830b0262)) (q (w 0x1e343bb87f507c6 0x36bc44f810d0436 0x23c42e6862306d2 0x111c07f81cd01c6) (w 0x33cc6e0404d8726 0x15c02681bd11e2 0xe4c00484470d1e 0x36c014800107ea))))) (q (q (q (q (w 0x1360008e4f01aa 0x2aec3c689a91a31 0x144202bc2dd01fe 0x23c442c86cf03d6) (w 0x15e0008c5900ae 0x18bc6a887fd13b1 0x91470482891416 0x15c47988db11d6)) (q (w 0x24000847706ae 0x36c1c986a50052 0x2605c804d01aa 0xa52014c3550545) (w 0x22026cf050412 0x466f80011912 0x103c189804c80af 0x15c3d780008173))) (q (q (w 0x1cbc175827280af 0x1d0c54740d587de 0x248c06180bf078a 0x9b428e80f50f12) (w 0x36e2bf803d03c2 0x9ca071c2eb0e5d 0x15fc071826f01b6 0x173c1c1897e81b7)) (q (w 0x6ec4918e5714de 0x1cec1d1828301ea 0x76c2bf82c705d6 0x38e0f081310616) (w 0x38c137869b04e5 0x15b4425803d01b6 0xcc030807100ee 0x296411e858511f6)))) (q (q (q (w 0x4c46098f910d1e 0x15c21981db0afe 0x4004847717d2 0x8ec0008ec109c6) (w 0x125c162403d8002 0xa0c17583b70186 0x2fc0f0877518aa 0x63a038c1e1097a)) (q (w 0x50c291803b0086 0x1e240f08b3b1f1e 0xf466f403b80e2 0x11ac18b403d8002) (w 0x23c415682c10b0e 0x23ec0988e431892 0x1a3c0ed8cb9088e 0x10e2bf84b9008a))) (q (q (w 0x239205fc4f10529 0x11dc5f4868f0086 0x132c7bd40438002 0x31f407a8789148e) (w 0x10c66f40c3883e 0x40048057007a 0x1a3c6548862807b 0xf4021c0010012)) (q (w 0x77c2cd810881b7 0x224c073c11701c7 0x2401e80db10c2 0x10cc03d403d8002) (w 0x105c23f804c80f7 0x1c04322879f081e 0x209c03a806f1096 0x23ec4788215061e)))))) (q (q (q (q (q (w 0x1ec0ed82dd1186 0x3d4537404d808a 0x13470a851d06ea 0xb7476084b91892) (w 0x13603d857f03b6 0x3dc440988150c89 0xb745c28d710202 0x205206dc21503b6)) (q (w 0x363432287e91016 0x162406d806f006a 0x1ec0ed82dd0b0e 0x8542e6812f0256) (w 0x19143988b8081f7 0x36c080875308d6 0x76c16e8b8504be 0x2e432240db842a))) (q (q (w 0x36c03a806f1096 0x23ec47880fb01de 0x4ac03d81db1186 0x12e4624868f025e) (w 0x15fc03d804d1d82 0x423b8be90012 0x2052026c057007a 0x1fa448d880b147a)) (q (w 0xd438086450fce 0x854187882700de 0x11462488ef0b9a 0x23e446082dd0972) (w 0x76c721807b11a6 0x2e62fe80c2806b 0x153c05c865911dd 0x234c0ed8009006a)))) (q (q (q (w 0x423b8be900f6 0x45f4804d0262 0xd602b803d08ee 0xd601a823b0001) (w 0x1c8437f8dc50c01 0xcf461b80730c9e 0x91409a80630266 0x138c2198cb905ba)) (q (w 0x10e01a8042809b 0x1360bf804d02a5 0x38041bb407b91f2 0xc2c19e834f1af6) (w 0x1ec46980a3042a 0xd415b804311f2 0x45f48009007a 0x4727805708ee))) (q (q (w 0x45c1ac80e2806b 0x2be40cc8ec6807b 0x17842fd80d48087 0x172c74d8fb50a1e) (w 0x66412686b507e2 0x164c0218c7f0c32 0x1e2476586db0af2 0x45c1ad4043964a)) (q (w 0xa845928043019e 0x24000803519be 0x10e36882a2806b 0x17ea02bc1d9147d) (w 0x212c180826f1676 0x1ee1aa86d10066 0x23c21587890a3d 0x9c413783ef0106))))) (q (q (q (q (w 0xcc425857d0602 0x15c15186d100f6 0x4c42198a67047a 0x10c46a407b86aa) (w 0x138c03d408386aa 0x17ec01d407b8106 0x2423b8a4d1676 0xee0a280350d4a)) (q (w 0x1dd406c8a710389 0x1c606380710b8e 0x1e840e183c514f9 0x1842fd845102e2) (w 0xea038c0c700e2 0x20f439280711a1a 0x138c5338057047a 0x22c44508a4d0866))) (q (q (w 0x11dc185813100f6 0x4004814502fe 0x3c201dc0670b0a 0x1f143d3880f14b6) (w 0x10cc09885330f86 0xd4033803b00e3 0x1ee00080090106 0xec03d80711141)) (q (w 0x284a01dc03500ce 0x36bc1ce8aa310a2 0x23c40ec84e90c46 0xcc2c789e31096) (w 0xfd41aa868f11f6 0x34c52340719972 0x103c6d780ab073a 0x22c6248463114e)))) (q (q (q (w 0x161c65c83f50972 0x1ee09888a90b12 0x3e445380d3080d 0x153c52380c30202) (w 0x161c1fa842d00f6 0x1fa041c1311152 0x1474453847f01ea 0x1ec21e8c49052a)) (q (w 0x22a42c384470972 0xa342ca407b8262 0x229c3be8773124a 0x30c3f287db0202) (w 0x1ec2a78aa3148e 0xfd40418c130492 0x4c418588a91972 0x76403888b1149a))) (q (q (w 0x25c0458f8e80f7 0x394421e8d0c80ff 0x2ec03f8c4908c6 0x37ca041c3f5083e) (w 0x23e189829509e2 0x171c74a819701b1 0x23c25c8d0d018e 0x5fc41e8725013a)) (q (w 0x13a403d4097949a 0xfd403888b1012e 0x155c2a8802a80e3 0x188c42582e303b2) (w 0xcc47881310b1e 0x111c1aa868f11f6 0xb8a015ccb907ea 0x25c31181d90632))))))))) (q (q (q (q (q (q (q (w 0x1ee09888a9088e 0x1a7c28987ad179d 0xc2c2e6862300f6 0x1c401588b1114e) (w 0xec1fa8cb90106 0x4004803508ee 0xcb4014402b80ce 0x4004802b114a)) (q (w 0x17c43cd81288053 0x10c432680bd030e 0x1eac40985510b1a 0x236445b864300aa) (w 0x76c1c3892709c6 0x5fc01a8029118e 0x1f92015c4770012 0x138c01585b30c86))) (q (q (w 0xd445b88d9118e 0xae23b802903b6 0x3c8c7a88e5d1ee1 0xee3b1846d070e) (w 0x1ac095812f0619 0x99c49d851a80ab 0x1ac65c805480d7 0xe1c1ed84e3124e)) (q (w 0xd202ac1db006a 0x16242c381db0076 0xac02a88b3119a 0xa41c381db1b9a) (w 0x4c47c84055806a 0x3e47c28a7880e3 0x3c8c3e387e50202 0x1ee0ed83870c86)))) (q (q (q (w 0x1542048071119a 0xa40ed80350056 0x25bc7228f9a8057 0x20d46df8de30436) (w 0xda46d787f10ffa 0x235c32185cd0c46 0x76c1c3847711b2 0x32e401d40559972)) (q (w 0x161c1c381db1b9a 0x1c3c0a8403b8b12 0x40407c82fc812f 0x20d4098824b05c2) (w 0x239c4bb8a270eda 0x185430d861704ce 0x28e65c838707b6 0x154051803b00f5))) (q (q (w 0xac22380831972 0x24000847703b6 0x2f2014c0350052 0x1142015c9431316) (w 0x1da43d08d19028e 0xf34267864d1586 0x10d201dc4330262 0x3c8c299810101f2)) (q (w 0x36bc26c841880ab 0x15d4228844f0f3e 0x280c1ef81471ee2 0x203c49a89731a32) (w 0x1ccc3b989250f4e 0x1f1c3e087c30efa 0xe1c0988f070a66 0xa415b407b8866))))) (q (q (q (q (w 0xd5402189028053 0x26ac7b88f608087 0x4c4154812d0aee 0x10c45540a38616) (w 0xc34211875a8087 0x346c08080f90df2 0x4c4791812d068a 0x2ae0ed83870616)) (q (w 0x2401a8b030086 0x11dc46d800111e6 0x267405188bb119e 0x2c0c467804303b6) (w 0x23cc45d80350012 0x238423b88db0002 0x67404b40438052 0x10e42038557138a))) (q (q (w 0x25e0ed8c53070e 0x92c328805f0ed1 0x264c37c88031c02 0x17341858d490eb2) (w 0x20d43be8d8080bf 0x18b42578de31c02 0x1c0205cc30b0aae 0x2e4236805f11d2)) (q (w 0x273414a84a7012e 0x40407c83c9149a 0x240c6298d1b01ea 0x76c0988f23138e) (w 0x20c09f88eb070e 0x236c4708043088e 0x11dc01488bb11e6 0xa601a80090002)))) (q (q (q (w 0x322021c6d10de9 0x1dec40840bb8e62 0x3aa05dcc8d0176 0x1d7c39b86ff02da) (w 0x203c68a85f518da 0x1dec4d48925051a 0x204429387770ef2 0xc2c0988f271e0e)) (q (w 0x5fc2c385a90b4e 0x2401a80670176 0x12141e040bb8002 0x1fe40d485ef1542) (w 0x1a1c28988290fb2 0x35743bb87790d06 0x4c412288111452 0xa403380bb0616))) (q (q (w 0x1a3c47d4029806a 0x8ec0008cb90052 0x135c4f540298002 0xa404640bb8aae) (w 0x39c02188528053 0x10e0008543014e 0xa345fb85f51325 0x1eac3d1877d124a)) (q (w 0x161c6a4879719ca 0x23618584330b12 0x378c414800f105d 0x32e40468629001f) (w 0x169c007408d89c6 0x3e31184e303ba 0x10cc672842f0f55 0x35243cb8763070e)))))) (q (q (q (q (q (w 0xe1c2c485871b9a 0x169c04640bd89c6 0x32e476080bd03ba 0x38f47378c8e811b) (w 0x2f61c385cd0866 0x2f2061c03d10a9 0x38a007c08d001e 0x2360bf886307da)) (q (w 0x5fc42c816b01c5 0x30c035800e817b 0xadc02183db0002 0xa42c2847717ca) (w 0xc82007c0350012 0x1dcc48d8a030162 0x10e18587ab0f42 0x1e7c012871500f9))) (q (q (w 0x1145208ce508a2 0x21646ce8f8f0086 0x9659d84e302fe 0x45c1ac81411131) (w 0x2cec0bf83b9004a 0x17346238e3c804b 0x10cc2a78557004a 0x7c0618387057a)) (q (w 0xd45f280090002 0x3c23b8029056e 0x2f41ac8858801f 0xd64347808c804b) (w 0x4014801e8087 0x39442a784c2803f 0x11dc04e808f0972 0x41fa80350012)))) (q (q (q (w 0x13a4170835c80fb 0x293403e81ff1072 0x94311804310c6 0x3c00f83870106) (w 0x240148477056e 0x3922007c0350002 0x1eaa012c0010052 0x9041c8827b1dfa)) (q (w 0x57c030801d1476 0x77c1858a19024e 0x10cc27180a502fe 0x9400d81171142) (w 0xadc01a8be50012 0x400784770052 0x37343b180b68037 0x2367248000804b))) (q (q (w 0x2f941ed806b0099 0xadc007801b006a 0x136004802908ee 0x961c38cb90049) (w 0x20d43be8b5519d5 0x84c01285a7091a 0xcf42f58d191406 0x5fc2c3830b048a)) (q (w 0x23e16e83871972 0x29612180e91451 0x144c23e84dd13f5 0x280c10980a50d06) (w 0x91419e85eb1a32 0xa54253808f0616 0x5fc02688cb093a 0x316416e83871972))))) (q (q (q (q (w 0x1ac04681170bb6 0x6c01a8be507b6 0x3c0148477056e 0x16474a401b8012) (w 0x940ee88430136 0x176c473829503be 0x23408b805b104a 0x7c62c800902fe)) (q (w 0x161c00d800f006a 0xa45f282b70b12 0x1f3441a402588ee 0x84c052848d0a2a) (w 0x153c2f58d191406 0xa5428e833d094e 0x16c41285db11ce 0xc2c122808d022e))) (q (q (w 0xe1c65c800902fe 0xd400f8c5905ba 0xa45f2801b001e 0x2172007c02508ee) (w 0x3c0008009007a 0x18140df401b8052 0x9a44d280c70226 0x18414a801d0b42)) (q (w 0x23ac0ef815f093a 0x28640b98903024e 0x45c1c3817f0616 0x2f9400d88cf10ba) (w 0x11dc15b80350196 0x3c42e81170bb6 0x6e00480290002 0x1fda00eca770169)))) (q (q (q (w 0x26c0f9815f024e 0x1e343bb8aa7108e 0x16c475801d1456 0xf6c1c381170036) (w 0xadc00780cb10ba 0x1a9400480010052 0x132c51f400f806a 0x7ec2e081c9107a)) (q (w 0x10cc45886cf0b8a 0x2cd445188a10262 0x3c2b9800108ee 0xd542c8401b8012) (w 0x35341e287af0dd2 0x10cc29987c70efa 0x2400780670262 0xfbc34e401d8002))) (q (q (w 0x232c3748355003f 0x4007801d1142 0x3ed200dc01b0b0a 0x7f437485cb0cee) (w 0x3e94458401d8ae6 0x400d85cf003a 0x7200dc009001e 0x763748355003e)) (q (w 0x7400d8d0710a5 0x6e0008009001e 0x423b8fa511bd 0x3c3a00fc009001e) (w 0x1447d803b0f0a 0x4c465c830b0b46 0x99a012c573070e 0x152014c617060e))))))) (q (q (q (q (q (q (w 0x3c1c014802500f6 0xe1c0988cb90866 0x9400288d4804b 0x3c00f801d0ae6) (w 0xd400d80010012 0x341c7d28862800b 0x2400080050037 0x1a3c5564005801e)) (q (w 0x14000801f003b 0x2400780010036 0x138426a817c800b 0xb841ae8a2701a2) (w 0x1f200dc38703ae 0x6c4258507177e 0x23ec3118daf03ca 0x32e400f813111e2))) (q (q (w 0x20c057868f1162 0x24007800508ee 0x23c200dc0350002 0x229c0fe86e90a22) (w 0x6c62480351372 0x240078573000a 0x1a3c478401f8002 0x6c624801f18b2)) (q (w 0x15cc0008005006a 0x214a00dc009001e 0x25200fcd07015e 0xd400f8c491372) (w 0x2400785730002 0x216200fc01b000a 0xe1c0de8c49123a 0x14223801b003e)))) (q (q (q (w 0x3c2b98001006a 0x3e9448140058012 0x4004800f000a 0x141a48000800b) (w 0xb2a004c0010f5e 0x15fc4d386b901ea 0x23940ed8e7b10ea 0x19c098830b1212)) (q (w 0x3e00080090d1e 0x2ac0ed8c530145 0x32e447d88e50866 0x19c347801b8262) (w 0x17a00fc0090002 0x343405c8995094e 0xf2428e80970a9e 0x3d408080f911e2))) (q (q (w 0x3ebc68d8c5310ea 0x76c75e831b002a 0x198c47d88e511aa 0x4c465c8009000a) (w 0x4347801f00ce 0x3ce410f400f801e 0x212a00fc00508ee 0x3c8c0e481d70a16)) (q (w 0x21d42b9851d01ea 0x4002868f1f12 0x241c380670262 0x3c000801f19be) (w 0x31a40e48f36803f 0x2fcc1ba80f5130a 0x15c460b86b9164a 0x466f800500ce))))) (q (q (q (q (w 0x960338131001e 0x3d407f8ab30a39 0x72427d84fe8053 0x235442780291e46) (w 0xe1c00080670d1e 0x3c00f80250012 0x26ac03484ea801f 0x2e43ac805f0f7a)) (q (w 0x23c414a8097094e 0x541e489cd0bb6 0x21d407a810101f2 0x314c46a8d1b1922) (w 0x6c0ed8e7b0636 0x23ec1c3830b0262 0x198c65c890111ca 0x3c37286cd0012))) (q (q (w 0x2603380050002 0xa52007c0671e52 0x12468184fb15ce 0x235400a88f08037) (w 0x19c24f868f003f 0x240008005001e 0x3e2c389c28013 0x9600480a70001)) (q (w 0xc2c1908f631405 0xfa41e988628053 0xd60048001000a 0x1400086631201) (w 0x18840258aaa8077 0x139443a82ab005e 0xcc013804303ba 0xfa465c886311f6)))) (q (q (q (w 0xec0008433000a 0x245f28025006a 0xad4478402788ee 0x2f94002890902e6) (w 0xd6000803308ee 0x17ac7428ef71ba5 0x156c3b584910792 0xee122838703aa)) (q (w 0x155c6d085a51ed5 0x1da43b784910f4e 0x4cc09a803b0052 0x32e418581731432) (w 0x245f2843311f6 0x9c01a838708ee 0x37bc53e4027804a 0x434780268053))) (q (q (w 0xd60048862804f 0x9e402e867508b9 0xf4c01988d5013e 0x141f4803506b2) (w 0x434780270002 0x1b641ad869c806b 0x2442a88610c06 0x400286630416)) (q (w 0x14013801e8077 0x1e340ea8f56807b 0x26a41e3887513de 0x257c32d8ca909f2) (w 0x1436c803d15ca 0xd401d8001004a 0x223201dc909004e 0x28ac75587f10e9a)))))) (q (q (q (q (q (w 0x7c10a8efb1416 0x941c3824511f6 0xec23b8be5000a 0x43478035004e) (w 0x1420e8e48803f 0x960008009056e 0x6c0f581f110a5 0x1400086e50012)) (q (w 0xd6c1dd8858804f 0xd600480050002 0xd401dc1eb0035 0x2f9401383db02e6) (w 0x400286e508ee 0xd6372803a804f 0x7c15b80270049 0xadc20e8862804b))) (q (q (w 0x9e00080050012 0x2442a835b0c91 0x400286630416 0x140008027006a) (w 0x1a3c012801f056e 0xc1413840018002 0x1ac2002c23d1096 0x135c2ab844b0912)) (q (w 0x7e00888ce8013 0x2b32012c4fd017d 0x7d4012802785d6 0xd604e8a4d03c2) (w 0xee27f8ae109f5 0xea01ec5571c25 0x3b140ba403b83e2 0x10e0f285731002)))) (q (q (q (w 0x124a00cc59d0031 0x5471984790ac6 0x3b4414a404b84ea 0x1b4c0f58d030092) (w 0x13604c8d008093 0x15606680890529 0x474116834d0669 0x3c7c2bd40598002)) (q (w 0x1b1c7c98cd70d4e 0x41da8c8480bf 0x436c84aa80cf 0x1a402f890680d3) (w 0x35ba02fc00100b6 0xd74525838906f2 0x2bdc70d406983aa 0x1a9c3ba80c5038a))) (q (q (w 0x115c2c286bb0766 0x7540f3805b11a2 0x1ae0008ca910e6 0xf947ab8223069d) (w 0x16d43f287950eaa 0x1a4310806b0a9e 0x2124654887303aa 0x1cc03c864d0c9e)) (q (w 0x10cc1228063186e 0xb7447a8cb90b9e 0x16c468805909c6 0x4483805f11fe) (w 0x12c419c405f97ca 0xd44255868f0066 0x402d811d00be 0x17c59282b680bf))))) (q (q (q (q (w 0x12aa02fc001023a 0x11dc02f88ad115e 0x40058ded00b6 0x1a60008af080bf) (w 0xbe2035c0010665 0x1b1c7c981070742 0x4027863707ee 0x22d44f48d5a80e7)) (q (w 0x147428f854f081e 0x402788d109c6 0x1cc42ac83d680f7 0x76c0988e21148e) (w 0x161c03d80f500fb 0x22f447a80710b12 0x138c034887303b6 0x13c468807311fe))) (q (q (w 0x237402f885f0002 0x22b4483890508ee 0x3c1c01486c480e3 0x393415381310866) (w 0x175c353887311fe 0x25d436485df19ae 0x241c03888e30ae2 0x13c46888bd11ea)) (q (w 0x11dc46e805f10be 0x1c600088ad120a 0x217c000804f1e5d 0x1c423b88dd00be) (w 0x153c4a9890680e3 0x138c09881cf148e 0xce447f887301ea 0x8b41a384f500d2)))) (q (q (q (w 0x238c1d4804f11a2 0x1c479480010182 0x241402788d111ba 0x423b805f10be) (w 0x8f4030808680e3 0x1c2039cc1314b2 0x101471f407b99be 0x31fa041c00107de)) (q (w 0x459282a10656 0x17e02f8dc0811b 0x41f7822d13c5 0x5400e8082811f) (w 0x23e0478ec08107 0x73c5878b151095 0x3c1434788751eb6 0x107c2fe878700d2))) (q (q (w 0x4c41228ec10002 0x8ea047c08f0106 0x1ca047c08f011a 0x21d448181cf09c6) (w 0x10141f78ca50d1e 0x20c0988f29045a 0x17c04780010866 0x1c423b8be900f6)) (w 0x1c403d808d0476 0xbf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,178279083316243392578520743945),(2,628946386297722963751837425680),(3,32154296157679423409373186054131757113508085415940),(4,940933566386220318443000348732),(5,12953264180),(6,42374030966153729269535117724626231348),(7,4612122917624860868640),(8,15101255881),(9,9408825852231861542964),(10,16175112393),(11,77077212075463598836686900),(12,140203907621021),(13,140753663434912),(14,1121506264216838169),(15,1080987620056367176),(16,1261025489527685125),(18,119860794826897),(19,7674633752568625430568),(20,124831036756716158188044310),(21,4169450604949290999881),(23,37782510954693659789369373),(24,41875570482601152596535602797526171781),(25,2080933),(26,77078355958243753618186280),(27,1148550411231813822),(29,140752589496513),(30,123315045764145496264917058),(31,15238406759255642546214),(32,1148554260596400281),(33,123708548292756),(35,2535563673064448460008581669003281),(36,140203907621017),(37,77078319244936979655761960),(38,6789090952341408063528),(39,136354811420724),(41,77077138351537698848776244),(42,7600905323069748445329),(43,29319402933507808397803537),(44,15369183272),(45,15369576601),(46,8560185567693155401768),(47,1876092),(49,3210093796931047596040),(51,16980476061),(52,2072733),(53,12617973908),(54,1148524020670799912),(62,1260136399559269766587458392572808579436978196),(63,110510717607976),(67,8560118003803140194344),(68,7564011834922329342097),(69,110510113611816),(73,74960189938586196898816040),(79,110511187370024),(80,26295907648714439252934664),(83,139654687359000),(84,9335079406134445023319),(86,170158797699029966205144363589583417737245),(93,37782510878124769542406152),(107,8191223660772439761038),(110,9408920465210988494996),(112,59485488392382837494296002676308525102),(118,1603336999258169389),(121,84672462872628),(135,77078171598917445193179272),(136,10000425012),(138,77078356079875578777509940),(140,828746454008995892),(142,10268876852),(143,1148550409084174493),(144,10537312308),(145,10000310324),(158,72846488539933675336630447),(159,131948912115776),(170,689133765310586932),(194,1020090702294815356998461366294),(196,74960817127886902382477460),(201,8539907198078586317027548869140505),(205,1008892088639037473),(208,93695662018133055336923158),(210,1116978479695929377),(211,123709689569425),(218,905324690909896839),(244,7600981899656576573585),(258,77380661308229890432180276),(259,10773348927599102173188),(261,136902150586440),(270,10773132750418941878276),(271,1139536065151549513),(274,574460400068223070638363279400),(277,90718635196456),(278,125905154768936),(279,2765619112912482189988861777566652560529563688),(280,1085495068914458676),(281,125905155432500),(282,12618689956786087903254),(283,1026915284114505769),(284,14020088508101261893661),(294,96218475716648),(295,11678310441),(296,117661167575174),(305,1116972981668618280),(311,6789194543930004275240),(312,8560118009300832780328),(314,132506789158952),(316,8560118009300698333224),(320,12987016787981905403921),(321,12483674284),(325,567611759503734255397161606097245829398557),(327,126034501461787381667758092),(330,14631420108),(333,8560118002701749501992),(336,139104932864184),(344,7261379967204795688013401380429890),(347,1835104),(348,1148557009039663156),(362,869295894159401012),(370,277330607474187983474303238160),(372,106114751782952),(373,97318524297256),(374,132503030849576),(377,132503634845841),(379,97318390079528),(381,10268893316),(384,106114751537192),(385,132504104607784),(386,132503030603816),(388,39881545949709296881284768027238563976),(393,923348435066822791),(402,13490135173),(404,103916265316404),(405,103916265185332),(408,103366442385460),(410,101166076821556),(411,103365100077108),(412,846777896022474804),(419,106115287646248),(421,136902151184436),(422,101715093651496),(423,1333127616471048228),(424,136901614051380),(430,34156139261156903793066016),(431,631422265490741918531276832820),(432,1116998273120534569),(433,170428396429334),(434,32039854985043498058162180),(435,1711436585126035507),(445,15089999660526313381934),(448,1711436584052023325),(458,93695662018141302076833814),(459,307041168527758110209454997532),(460,106115557187636),(463,103916399468596),(464,139100906020916),(466,106115557072948),(467,106115556941876),(468,139101174472756),(470,4612172460519565484064),(471,77681158625073229311574068),(472,103915527053364),(475,6457081081462711713832),(479,631422266376370301448219918388),(494,1117010368754163737),(500,136905372803112),(503,136904835899432),(506,136904835670056),(507,132506789388328),(509,77378373754336014173110312),(511,614091105309861620134927605769),(514,136901613223976),(518,1117024664621219881),(521,1117024664621449257),(523,1459208065542299657),(525,15100780691),(557,1044952774784123013),(559,1085495068914720932),(560,99141067694259250158682137),(566,15053020595190753755202),(568,614078711089700586282214195225),(570,10920688686960707051527),(577,1751958533525987372),(579,37782658542151550118395921),(581,29319919505397215320522769),(586,77380661411830275188195392),(588,77078171598913599854870592),(592,309519165702288758200581988377),(593,9408979013652660330548),(594,9298280541413594177588),(598,1657386792527716400),(601,255944016192933683448195731963161951149980252639535126),(602,4169256928721749934102),(607,119998505561551667107930121),(608,96723215802817967316017181),(614,12986944724889437282336),(621,15100780596),(630,123709689569481),(633,72846562295392469364818062),(641,1148541615004664012),(648,1153061707440529568),(651,1148550411231920273),(664,1540298698364862486),(667,2292174755704676234238833057022001),(672,20771459314105104266954791054062305288),(675,12986944724889436946449),(676,72845824349043035194138760),(690,1148524018388074536),(699,3579060206902842753046),(701,16980353230),(705,65804493416521889230372855713733558332),(712,77379554359468630515884072),(716,12987016787980898770969),(717,6789122479188268449832),(733,7674624743720103247912),(735,9445872508401713119451),(744,15385251158945677746236),(749,14698127508),(761,1860047125082587199),(764,77380661308234286330216464),(765,80274080735272),(767,18777495616067495222860172621615841324),(772,72846230033291969760231464),(777,72845344589571485041041544),(787,8560118009301369651240),(797,1085487370991141009),(799,77077212075463599038013581),(804,1121528813467541688),(808,1648379043718479918),(816,4340950691436439894696506841768078),(823,106389051217826614836723729),(830,103366442295348),(836,106115557081140),(843,14765154356),(844,9445746381770670342316),(851,139100905914420),(855,15385147562958698979373),(857,101166747983924),(859,1153060608935755995),(862,1139534413132136472),(881,9408924951217289035828),(883,9408979020801700782132),(889,1751936540138848260),(892,1787965337157812228),(893,227053312294950),(894,9408924942419383951412),(895,1823994134176776196),(896,1842008532686258180),(900,9408979020803647176756),(907,77078356138423475256852532),(908,1148513574035103796),(910,1751958533056086060),(911,1769972931565568044),(918,3449113),(920,3514649),(921,3547417),(926,125909182554260),(932,3350821),(938,3547433),(941,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(946,1638472),(958,3547447),(960,1153027619828146228),(970,3547457),(971,3252549),(978,3449161),(983,16711680064),(984,14610298737421724516418),(986,1121486477437599796),(989,2271892346101135253292025345753104),(994,3514711),(996,1153061708514320556),(1002,58337459945912690623447080),(1008,3514721),(1009,68916188137897948341239860),(1012,3416421),(1013,3449189),(1024,123708817088660),(1026,136354073264332),(1030,4169459615997574381606),(1031,3481969),(1037,1148541615004549255),(1039,136344341127193),(1040,136352863952921),(1042,112713432015001),(1046,32039854985043498058162213),(1051,1148557009308385505),(1055,1013422629590343732),(1063,15101173961),(1074,86321931657268),(1075,14765236276),(1080,623994321104874625787826085913),(1086,144295842390971137499199812168315419279364),(1087,37782916774043986040168465),(1090,1135037413527888044),(1091,114859390407724804742627350),(1092,17114595424),(1111,141303955292224),(1114,106389641527147772022104089),(1159,10367579129515149041681),(1160,2924897),(1165,3383639),(1167,3383607),(1168,2287567419519688425480),(1170,3416445),(1174,486444288314777636),(1175,26297162157915840696205332),(1180,13489971252),(1186,17247993920),(1190,14765203508),(1191,136350247157824),(1193,1148557007965921332),(1198,391853304453603350),(1204,7464206541237121841307667608764460),(1205,2031831),(1206,2031702),(1207,1603350194404761668),(1208,9408771827179080302737),(1210,140204712927420),(1212,2629943),(1220,2039894),(1222,136349710721076),(1225,262470492037476332793191841836),(1227,103366442246196),(1228,309519165960660268824102510624),(1230,4612122917624860950560),(1232,15385147566807594008612),(1239,77380587588826831726772276),(1243,3383655),(1246,1153061707440586905),(1254,112713432014996),(1256,905307647808536721),(1258,1855518784765788192),(1259,4612235510912603635741),(1263,2629929),(1270,900803498021822473),(1276,9932873797),(1279,8437762201607201129485884954189846),(1280,37783433305410893599178784),(1287,2810167),(1289,37782916796576829731733536),(1294,12987016787981905764384),(1298,633901471333153050184327495884),(1302,14020088513050473668653),(1310,1540284404982276118),(1313,15385147569556373078084),(1315,29319845686869884097708052),(1317,34156139337732942207516704),(1318,17114554525),(1323,101166680801332),(1329,8276094665860639745236720230613024),(1330,12987070831177568067609),(1332,1261030437799796743),(1333,14647043593583743614985),(1334,19647258394216945212899336),(1335,19647258394216945212899348),(1342,1860034479557951510),(1349,86321730322579),(1354,3925312291963820732886496538083328540830539796),(1355,140204713058509),(1356,12987070831176427577376),(1364,2398355979149968146454),(1366,1144024262353690649),(1367,13154590772),(1377,1860047125082587158),(1380,96718677764131256136867865),(1383,842263300809064500),(1384,309519165960682786820964196377),(1389,15385147569556372815908),(1401,123314603042287727034376258),(1402,10330361346456203501573),(1408,15385147566807593812028),(1410,1148557009375043636),(1417,1135012671898640540),(1419,1080969473349263401),(1420,196819964174377),(1422,8781650092015966797969),(1425,13577312604387119865903),(1426,16980385940),(1431,9298059818841827450941),(1433,1121502421094473780),(1436,11806425149670160670752),(1438,3023129),(1440,9445872508401712857260),(1441,309519165960660268822827343897),(1443,196819158614057),(1447,1153060609472446652),(1449,14942159953224739758086),(1452,62871559003799854209179781),(1463,10367633169960086642720),(1465,1148550409084174481),(1469,168797668150216573936684183442075429158916),(1476,136900204765236),(1477,8892262985418631422092),(1482,17114792022),(1483,1445681871416770568),(1484,1116978477883990077),(1485,103365100068916),(1487,1932097572630560800),(1492,1117025213370474697),(1493,125357748551812),(1495,86),(1496,11806479192864413949969),(1501,14508622639543973983731720),(1502,13577366650332836921392),(1504,8855446076609772716231),(1505,12987070831176427241489),(1510,37782510824075524149846038),(1512,37782658519626953905217568),(1513,4612194975767178092576),(1515,2398355979150169473046),(1517,1117003217700716560),(1520,2089046),(1522,1753174),(1528,13134644785966536564809),(1534,196819158704207),(1535,1765472634030112814),(1539,11806479192864682352657),(1542,12101519019901194911749),(1544,905324690909896837),(1545,47833453740057),(1546,828750302635278483),(1550,13577312604388260847633),(1551,4169450602750603173905),(1552,10330568530181004402708),(1559,309514329740872988338164072470),(1561,136354543149262),(1570,63145470000283397004500115044417675293),(1571,1802309),(1575,3579078225696647258134),(1577,4612122917624860639254),(1583,12987070831176628543513),(1585,10330613566177009647636),(1587,9445881505701805949078),(1597,1013423728363749521),(1600,1153061708313141438),(1609,8449347462419258081413),(1618,139100570230836),(1620,16979828889),(1621,11806208975238779346969),(1625,1148541614803345562),(1628,67),(1629,1135039063399170237),(1638,11806353092076257116189),(1641,127558717841460),(1646,887310291930628229),(1647,16913473660),(1654,123709756219444),(1655,8818588620008420090052),(1658,1860038328989499417),(1667,15100780697),(1668,106390084321065883868069917),(1669,12986944727637813633041),(1670,14832746653),(1671,19646815640837277326950417),(1672,131957302001805),(1677,562985691508899862),(1678,1148554809278275729),(1679,309519165960660268822827368477),(1686,170430141087763),(1687,119988322697587809748828164),(1689,140204377366732),(1693,12101501009351378804804),(1694,1860157077788606486),(1695,17114005528),(1696,123708548292741),(1700,119687567288493311217205314),(1705,309519165997544756919495245870),(1709,1477228511902638148),(1710,1860038328989302809),(1715,1013431975908999325),(1716,10773132750418941878293),(1722,3726557590600124866568),(1729,10920927390935567114248),(1730,486444288314810409),(1733,1148550411231764633),(1741,9408911458013143376062),(1748,196819158556719),(1763,7305658333200229924999),(1766,4612194978516762591264),(1769,1819512527936544812),(1770,1121506265894813760),(1773,1153061708514443439),(1781,195719848296484),(1782,2064508),(1784,37783101282034713646080029),(1787,160944597998847164221300547592),(1800,5111761501465224958596606862622853),(1805,136349710737540),(1806,1117016417277452433),(1809,136354543165644),(1813,1116984526607818884),(1817,9408924968812025708745),(1818,11806479219254303629329),(1825,4169401057656271274006),(1826,196820165476399),(1829,122113314206249757129834525),(1830,1148554259522642124),(1834,4612122911576070422557),(1838,1445703311289425927),(1841,279796514357392208362425425928),(1849,7637857366808617689224),(1864,8892267488468502978696),(1867,1153045214430617801),(1870,10330568516987066195975),(1882,10330469431197724491796),(1883,106390084321065883868045337),(1902,2150098845719558013830939430526982),(1905,96717644530288697423372305),(1908,1080994217999040589),(1913,7674566190327542120583),(1923,5838675975),(1930,10330613578272711319569),(1931,1117002668414541833),(1933,1612344197774909481),(1934,26297088384450344740110344),(1939,47833453764633),(1940,47833655091225),(1953,973052910991602402545413726274),(1958,168797668150216573936684183444274720972806),(1961,12987016787980898795549),(1963,11806208965891655467037),(1967,8276094662233603991441753449431069),(1970,53171412006152339592386521244270592029),(1973,446468079699696563647250176208109058965570),(1982,139647976374296),(1991,9798992004),(1992,34155733495849772466307094),(2002,140204444491933),(2004,11806425149670160539665),(2011,13577312604388260651025),(2012,1013423726082072711),(2015,767549120781034768296862334980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743053 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c600082331925 0x15600083a700a9 0x2041af86130c75 0x3417d8a8b1f1e) (w 0x29340ef811d0dfa 0x10a4708400d8002 0x1e416d806280e7 0x247c01f407b89ca)) (q (w 0xfe1228ccd0f16 0x1a044018f431401 0x26dc2f98b470ca2 0x206219899d1972) (w 0x1e847ab80091325 0xf1c040878b1052 0x26742c4803f0792 0xe340ea855b005e))) (q (q (w 0x1ec424800d10e6 0x241c47a8cb90866 0x4331800b115a 0xadc468805f0013) (w 0x2f046e3403f80b6 0xec41278ef30112 0x2060008c670c7e 0x7a421283290bcd)) (q (w 0x3e3c0408d330b42 0x1c470d8a8b02ba 0x18c206884900c2 0x1a94378811d00f6) (w 0x138c72a887303be 0x17c15b805b11a2 0x2c45688ff05ba 0xfe483803f0002)))) (q (q (q (w 0xb7471a8079172d 0x55c119807280c7 0x13243608c7b1c36 0x387408c80c7137a) (w 0x103412880631092 0x234402f86a5048a 0x388c00588ad00b6 0x3ee4439804111fe)) (q (w 0x47439e88051a0e 0x149401f800119da 0xfe02c890717c2 0x5c02985fb004d) (w 0x7bc2ce81210ae6 0x5c33040418002 0x1684063897101ae 0x7e45268055004a))) (q (q (w 0x14e00083d50242 0x1ec43ad869f1459 0xfe01f885e80ab 0xb5202cc1110669) (w 0x236a02dc001068e 0x69c020401f803e 0x3c5c182860880c7 0x2dba038c00100c2)) (q (w 0x2a644c988670a9e 0x1ccc53e87e50792 0x176c1ff81510e52 0x23d465c88730242) (w 0x76c2bb8c531a36 0x447188d10262 0x2ec5b7899280e7 0x8f4124807102a2))))) (q (q (q (q (w 0x346c47a8cb91826 0x4c40ed857718a6 0x1cc2ad88d10866 0x25b402f88ff0866) (w 0x238c02788d1007e 0x2a647b540718002 0x161401487a10fb2 0x23d465c84331f22)) (q (w 0x1c433186f109c6 0x173c1ed81db120e 0x4c4468805f0d4a 0x238c01f804f12da) (w 0x402c40298002 0x9e4715827080b3 0x1641fb830319a6 0x1c6000822d068e))) (q (q (w 0x5441ba8a6b0b05 0x3dc39989250672 0x291c3f287db01ea 0x138c50e8c530aee) (w 0x73c2ad807111fe 0x22b41a3805b10e6 0x32e402f88e30052 0x4c446888f5045a)) (q (w 0x401f804f12da 0x6600c89068053 0xa0a03cca7d13a9 0x2014659817b0462) (w 0x393401b8ddb1866 0x41e289070da6 0x645cc80788103 0x640d240838262)))) (q (q (q (w 0x234421981450106 0xfc027896d00be 0xfdc116845f0102 0xcda00cc0010052) (w 0x283c25f40818242 0x840a6875b1f7e 0x1e4394838b02a2 0x4c468d8cb914fa)) (q (w 0x404040838866 0x10670e80408103 0x2934040837508e2 0x241c014822d10e6) (w 0x23fc4b6803f0866 0x402788d10032 0x26dc07086aa8103 0x1ca434186870a26))) (q (q (w 0x346c65c8c21125e 0x2261c684330262 0x8e43158183051d 0x1d1c3af820705b2) (w 0x249404480fd16a6 0x924040838d13fe 0x173c78384331826 0x13c46888f51972)) (q (w 0x17c00c8d1b11fe 0x401f896d0262 0x241c52680408033 0x640eb81a51092) (w 0x66014803f028a 0x54423080610fa9 0x41a387290f42 0x241c2c28d9a8083)))))) (q (q (q (q (q (w 0x2b0c11a83c50c96 0x8f4020891b14fa 0x149446884331826 0x98c13740418262) (w 0x304c424823d0602 0x23fc02084330396 0x16c038805910e6 0xa400c88ad068e)) (q (w 0x8b402788d112da 0x34b200cc001007e 0xa665c86f9048a 0x234400c881f007d) (w 0x81200cc001009e 0x2a5201fc0010dae 0x166457a8e9d10fa 0x3e3a020c1cf14ca))) (q (q (w 0x9e41388cd300a2 0x8b402c83f70606 0x262400c404f8002 0x32ec338862680a3) (w 0x179409084251626 0xcc434e83350bce 0x1a94116840507de 0x16e000801900be)) (q (w 0x6402f86a50949 0xe6411240718002 0x101434e833107e6 0xf6c02d40818002) (w 0x23e00084da811b 0x2cbc1a189791955 0x4c4794824510d2 0x218c0198b88812b)))) (q (q (q (w 0x25e00080190d1e 0x7204cc43312b9 0x25c0468019002a 0xe2c4b4409d80a2) (w 0x1f644048b390b5e 0xb741228d5d0f16 0x390c25a83c91aa6 0xd72051c1db0262)) (q (w 0x2962d2803d06f6 0x2664525837b15e5 0xf246a980a3014a 0x233416e8e43096a) (w 0x314c68d8071119e 0x4c465c805f03b6 0x23404b8f29013a 0x247c69e40ab80a2))) (q (q (w 0x32043c5864b015f 0x25443483c51592 0x233c46486cf1f4a 0x1a940558071155a) (w 0x274098801900be 0x91402880971e52 0x13c02d405f811a 0x13e0008019080a)) (q (w 0x540278f291ba9 0x25c02f80190cc6 0x20402d401580a2 0x334c11680591f1e) (w 0x400c83ef080a 0x64038801c809f 0x13c00a8051012e 0x1e2c34286fa802b))))) (q (q (q (q (w 0x7541c689d707c6 0x40f0835e8033 0x1464878f14809f 0x16e000839f0661) (w 0x17e04280911f1d 0x10f458e82bb0e31 0xc4c77982950166 0x40f0801700be)) (q (w 0x216000833080e3 0xd2a046c0010669 0x41d240918002 0x25e0008336812b) (w 0x48204ec0010671 0x408840ab8002 0x2ce000832a8163 0x87205ac0010245))) (q (q (w 0x41d040b78002 0x2ee00083a88173 0x263205ec0011299 0x434440bf8002) (w 0x30e0008aae8183 0x1a9a062c00114ad 0x44d740c78002 0x32e0008b048193)) (q (w 0x24e2066c001072d 0x44a940cf8002 0x34e00086b281a3 0x1b9a06ac0010dc5) (w 0x443340d78002 0x36e00087e281b3 0x1bf2070c00101e5 0x45c440e38002)))) (q (q (q (w 0x3a6000870881cf 0x1c62075c0010e2d 0x408a40ef8002 0x3ce00084a281e3) (w 0x19f207cc0011ef9 0x434b40fb8002 0x3fe000899681fb 0x1a001c0010005)) (q (w 0x459940078002 0x40e00083ae8203 0x552082c0011735 0x415c41078002) (w 0x42e000883e8213 0x33b2086c0011949 0x408e41118002 0x45600083508227))) (q (q (w 0x219208bc0010f01 0x41d341198002 0x5e00080168237 0x1ed208ec0010515) (w 0x456741218002 0x49600084048247 0xd32005c0010015 0x41a341298002)) (q (w 0x4b6000822a8257 0xb52097c00107f5 0x42b241378002 0x51e00083be8283) (w 0x35a20a7c0010449 0x400941538002 0xbec60a8f8e8003 0x1aa009c1b51822))))))) (q (q (q (q (q (q (w 0x1b420141558236 0x1b5c08d81fd0b22 0x337406d8baa80db 0x5408980c30276) (w 0x2c405a8f8e8187 0x2d4096808c8163 0xc0c370812e81b7 0x4b404e413b8176)) (q (w 0x55205acf8f016a 0x3fc05a412d8156 0x3fe095812c816b 0x4b65f889111531) (w 0x217a0aac01511d9 0x10f47c741578252 0x2214277813c82b3 0x3145d582ed1a1a))) (q (q (w 0x36c05580d301b2 0x34e1f48125002a 0x1aa062c0c5046d 0x33c11b406b822a) (w 0x44c073806b0532 0x2c42f406b802a 0x92476e8c2081b3 0x304c03c8f070e52)) (q (w 0x1e6098843314fa 0x4c453480210051 0x1ae40598b2481b7 0x166c0b0413d8ae2) (w 0x10e055804282b7 0x56e0f5811302b5 0x4c0b081071755 0x5408981eb02ce)))) (q (q (q (w 0x96c20b8dea8027 0x1d7c3cf86ff042e 0x31404641078ec2 0x277c7ab40c5802a) (w 0x24c0b3415d9b06 0x36606c88ac8127 0x2da08ac1150025 0x55a0afc71d0e82)) (q (w 0x3e45924157824a 0x2f94061885e82c3 0x2a5c69940c382ae 0x386a075c90701d6) (w 0x4a404f8163064a 0x4a407d409f817e 0x9e401c8e1a81f7 0x79c054822f076e))) (q (q (w 0x4c16382e11092 0x4a405f80eb021a 0x16d201cc015013e 0x1e943f08d5b13f2) (w 0x2a6271878f0f26 0x31c01c816387ce 0x234430580fb06ea 0x75407588ff013e)) (q (w 0x4c08688e310e6 0x30c42f8129017e 0x3a2009c0151bda 0x1f242bd82950b3e) (w 0xe654b86c70196 0xa1477440bf920e 0x28f472280cd16f6 0x26dc1b18c630042))))) (q (q (q (q (w 0x20243be87331236 0x307c60e835d1026 0x212431082e109d2 0x21cc055803500ce) (w 0x390c48388f50b9a 0x23fc783813103b6 0x25b44828155017e 0xd600a8cb90026)) (q (w 0x3d945a984dd00f9 0x1a033c1db1c96 0x3ad40108f5301ee 0x1e3c3c9872d0fc2) (w 0x3c1c01a8c4f00ce 0x23d465c81db1c86 0x241405f88ff0262 0x238a003c96d0026))) (q (q (w 0x241c05f8007106e 0x3ca003c015120a 0x2a201ac01503c2 0x21cc033807d01ea) (w 0x161c02b8849006a 0xe447f8f9109c6 0x3c1c47181db0aee 0x1c468821f0866)) (q (w 0x24144b685250262 0x32e400988f5120e 0xf247714007802a 0xd60ad88e28027) (w 0x15e2c48437005d 0x217c08c81df0125 0x1f84622409382ae 0x1fd43fd8795124a)))) (q (q (q (w 0x161c09682b10ffa 0xbc0ea80571be2 0x217a017c4330b9a 0x49c026409f813e) (w 0x1ab468585311092 0x1fec49287c50fc2 0x3c09682b10fea 0x156c02b81d51be2)) (q (w 0x24c07d887306ea 0x55c00385cd1972 0x27c468843302aa 0xd442f811312da) (w 0x12a007c85f02ae 0x3e3c40080dd1036 0xd66a0841b0156 0x13845fe85551059))) (q (q (w 0x21fc4db8adb1602 0xb843c5878d06ba 0x188c1c685cd1f52 0x2124283810e809b) (w 0x374058808b009a 0x12e2ce804b11fe 0x1f6c52381531341 0x1d043168bc309be)) (q (w 0xdec2418993007a 0xf61e481db0716 0x2c02026c5890915 0x1e5c3c68a6d082e) (w 0x1ec43178c0705ae 0x76c01e84871326 0x4c4023804d0792 0x9c077403d83b6)))))) (q (q (q (q (q (w 0x2f6c0f080250b76 0x346c526803d1092 0xd447181db18a6 0x1c35281551972) (w 0x4c40a2890711ea 0x9e223896d001e 0x2b43dd862f1425 0xb9201ac55b071a)) (q (w 0x1fac1f385d9050e 0x120441a882f0f2a 0xd43168a130d62 0x2b2023c55b071a) (w 0xf240238dcd17a6 0x314c68d803d179a 0x4c42e6855b00ae 0x12c471403d871a))) (q (q (w 0x9c43981a5007a 0x1c35281551972 0x3c0a2890711ea 0x20a013c44712da) (w 0x304c1248f0700f2 0x398c2a040478866 0x12e21981d700ee 0x23fc1c582d902c5)) (q (w 0x4b42bb80731326 0x9242e685a318a6 0x23d468d84331826 0x2ac0bf8cb9000e) (w 0x4c40aa802711a2 0x238a026c96d001e 0x241c526804d00c6 0x9c468804b1092)))) (q (q (q (w 0x1c4b6800f0262 0x30ca026ccb902aa 0x15e4838517006e 0x154044802d1a5d) (w 0x249456d8b0117e2 0x188c4ff802b0fd2 0xbc471805711fe 0xf140268873071a)) (q (w 0x23d42e68d1b008e 0x10cc60982491e0e 0x9c468804b1092 0x1c4b6800f0262) (w 0x18a015ccb902aa 0x76c0d288e3149a 0x21240158145120e 0x4c401388d10096))) (q (q (w 0x554003896d001e 0x1e9469d40079972 0x1bfc26684150fba 0x4d40ea8e4b1eca) (w 0x3e2a985590266 0x11b42958c0d0e01 0x1e943f084cd0b66 0x154c007878f0f26)) (q (w 0x4d40ea84e30ab2 0x33d40c2400f8266 0x246c25940278262 0x1f643ca877d0e66) (w 0x3d32015c1310fca 0xe2453780479cba 0x13443b085371eca 0xf1c01585b31ebe))))) (q (q (q (q (w 0x4c462780270792 0x1f2013c55903b6 0x16942c48f65008e 0x4c46278559004e) (w 0xf2467a402783b6 0x76c2d787d90056 0x13601980e6808f 0x1c3478863000e)) (q (w 0x21412680c680ab 0xfd403f829b010e 0x53a02bc12500b2 0x2c406380b905da) (w 0x4941f4808d010a 0x9c01588b480c7 0x1a4406388df054e 0x66c43a88fb013a))) (q (q (w 0xa844728145021a 0x9c52340739212 0x1cc07a89890262 0x2354031890309c6) (w 0x239443a819b00ae 0x49448482a1021a 0x1540a28cb9000e 0x66c01e405791f6)) (q (w 0x192406988e510ea 0x23ec0a28cb911aa 0xcc02b86a500aa 0x49434888df11e2) (w 0x1201ec015000e 0xf42198c130096 0xfa434888df0262 0x23c40038cb9024a)))) (q (q (q (w 0x54019805700aa 0xa4c5898308800b 0x17413c86ef0156 0x1fc34e808d010a) (w 0x49402c83db07ea 0xf602b86a5000e 0x29ba02ec691000d 0x21d407a8375039a)) (q (w 0xa0c02d808d010a 0x9bc16382eb05ee 0x304c425823d0bf6 0x237c09884330096) (w 0x1401e88d500ba 0x23c4019805900ae 0x15465c8007024a 0x16003868f002a))) (q (q (w 0x1e47286491205 0x8e435883670729 0x51c1ea812e807b 0x234418186d504ea) (w 0x241c002813f115a 0x15605d80c88097 0x22b40958945120a 0x241a02bc015000a)) (q (w 0x16600288ad0282 0x1ccc16880030295 0x3d43f28a4b0de6 0x2745318af3008a) (w 0xdd43a08749016a 0xb410680b702be 0x26841c082390d62 0xeb42ad89251486)))))))) (q (q (q (q (q (q (q (w 0xfe2001c623039e 0x7b408b83d50206 0x132c4248bdb0602 0x4ac4838c5f0502) (w 0x156c00280d9115a 0x11400187da808b 0x4c402b805910e6 0x2344095896b11ba)) (q (w 0x23d447680d9115a 0x32e4002804b0cc6 0x35c09d4003802a 0x111c78b8540808b) (w 0x7b400a88ed0262 0x237402289050392 0x23fc09580d512d6 0x241c00280d9115a))) (q (q (w 0x2c8c08e40459972 0x1f6c3ef86af101e 0x188c75b855b1496 0x3fc43981cf00ae) (w 0x23d447680d9115a 0xc022866309c6 0x352001c015000a 0x22b447f812b129e)) (q (w 0x1160018907000a 0x12e49282390239 0x234202bcc4712dd 0xc47186d70076) (w 0x1664838005115a 0x1dc27381cb1e39 0x1a4c46e81311092 0xfc036887300b2)))) (q (q (q (w 0x36445688e30256 0x241c0028003008a 0xfe00287af0007 0xcc04680810161) (w 0xfc1fa868f024a 0x93405840458006 0xc0c046862704e2 0xfc001812507d2)) (q (w 0x22bc02a890880b3 0xc092800500ab 0x391202dc015007e 0x1f6c3ec804b136e) (w 0x240c02d855b1a12 0x23c42e688fb00b2 0xcc0808875039e 0xc00280a7007e))) (q (q (w 0x11447288d5002a 0x143478002800b 0x2541748698800b 0x49401980850182) (w 0xc01f80050dd2 0x241a001c0030d1e 0xc43188d500d6 0x37b401c88fe800b)) (q (w 0xfe002868f000a 0x9141a18da90341 0x19437f40458006 0x97469682170097) (w 0x1ff43a5877d04b2 0x200c3288b19015e 0x153c5e88dd30e3e 0x2aa468d83c90a3a))))) (q (q (q (q (w 0xb6c47a82450156 0x77c0c440598006 0x16202dc0ab024e 0x34424405983ba) (w 0xa54253805b00b2 0x36446885db104a 0x5545ca80ab1972 0x1202cc8ff10be)) (q (w 0x4e4018405b972a 0x62018c9d105f6 0x6600183c9047e 0x1a7c4c985890cdd) (w 0x1f8431683810d5a 0x1e343c9887f124a 0x2f441c68bb105b6 0x176001855b03aa))) (q (q (w 0x6402e80311091 0x36447f88d110e6 0x1a9465c811311ea 0x16c29288e302aa) (w 0x1401f805910be 0x46c08f403191c6 0x143478030807f 0x13b42818d668063)) (q (w 0x1660fb81110216 0x1d943478d8b11fd 0x17e2018c0050062 0x34fa02dc0031762) (w 0x412002c0050062 0x17c5c580fd033e 0x176c4e68549052a 0x48c17981e10a12)))) (q (q (q (w 0x37dc42540318156 0x13bc232803100c2 0x3c9c0ed8295085a 0x22c42ed89cd048a) (w 0x2ac483820b0c06 0x4c4481803311aa 0xc60018005175e 0x18e00182db1a1d)) (q (w 0xf1c38f8bff015d 0x24840ae87290792 0x1424232806102a2 0x10b421b80631096) (w 0x180c45882451e4e 0x21d40e789070416 0x145d781310062 0x240c46a88f111f6))) (q (q (w 0x41a018c0150006 0xc441e482c708ea 0x34b41a083430cfe 0x1df410886210c5a) (w 0x1d2c3f38deb0ba6 0x2c64057840f0ffa 0x337c512864b19de 0x1734122813d109e)) (q (w 0x1c37286031162 0x1409889070416 0x141447888c311f6 0x239400888df1206) (w 0x5400188d50062 0x7b474880c0800f 0x184027403196e6 0x4c478a81511092)))))) (q (q (q (q (q (w 0x151c4c9404f8006 0x346c5e18013180e 0x1e4c09881db18a6 0x4e39987e50e62) (w 0x38c0f08b590189 0x2ea402780131092 0x76c47a80ab149a 0xc3478039120a)) (q (w 0x1df439980da8027 0xd431686b1106a 0x30bc02e875b0b12 0x156c00c838d17a2) (w 0x346c629801310e6 0x76c1b08039120a 0x23d465c814507b6 0x2ebc098868f11da))) (q (q (w 0x540018005000e 0x18428480308027 0x4c478a81511092 0x22b401f8873039e) (w 0xc00280070d1e 0x3b43178d848033 0xe448285cd008a 0x1ca43f4891f136e)) (q (w 0x4c400980190e56 0x23b447a8005175e 0x5400180070d1e 0x6634788fe8027) (w 0x1c44480070026 0xc634788d08027 0x4e0098035800e 0x13cc07080cf02b1)))) (q (q (q (w 0x194c0d781b10356 0x16747198c33006e 0x1c36985110d1e 0x1d405040378026) (w 0x34740018b17108e 0x1b3c07a85110392 0xdc00f88ff01ba 0x1c002814507b6)) (q (w 0x1a3c24a40058026 0x1c002813f0da6 0x1601a80130b46 0x1e431804d120d) (w 0x1c009caad175d 0x7e0028003088e 0x2124471807b17c9 0xc006868f0d26))) (q (q (w 0x245f2400d9a7e 0x37b4347869311c6 0x2f92004c0030072 0x213442f8691005e) (w 0x34004885910ae 0x7c00280391bda 0x2eba004c0151972 0xbe001800d9e52)) (q (w 0x362004c0050012 0x2400f80358d1e 0x1a3c41080028013 0x140048037888e) (w 0x644814009803e 0x35d2004c0090033 0x6c0f7883913da 0x2f8402488590866))))) (q (q (q (q (w 0x1422380070da6 0x1e00a80030012 0x26431800b1161 0x4a003c007006a) (w 0x1c0028003088e 0x111c34783dc8017 0xdc00540138006 0x1600c8007000a)) (q (w 0xcc43180f90241 0x2bcc0c9878e800f 0x16d403385991a92 0x9c627802b008e) (w 0x23ec484806910ea 0x12d41e48f071c86 0xc5d7813103b6 0x161458e82948017))) (q (q (w 0x2ac2ed89cd0c96 0x314c43a880d0146 0x10b400584a10c46 0x18c79383c71096) (w 0x2ebc0ed8131096a 0x241c2e68245000e 0xb7447888d511ca 0x540018cb9000a)) (q (w 0x6622d82fa8017 0xd3c12e80230095 0x1df43aa8e4b1a5a 0xc12282dd0f2a) (w 0x26c00c89d08037 0x153c05e40198226 0x212400d87e50502 0x32a443981d50032)))) (q (q (q (w 0xc47a86630826 0xdd404b401b802a 0x212427481dd06ba 0x104c496820d0032) (w 0x188c08982dd0cc6 0x37b400a800311da 0x1a3c5f282b70036 0xc43498cb91a7e)) (q (w 0x1ec200dc00b000a 0xac48f8f530052 0x19c1e4806f0f16 0x9147838bd71776) (w 0x9c62780470b12 0xd84482810d10e6 0x32e416e83db11ea 0x2ebc09881db028a))) (q (q (w 0x1c40a1401f8006 0x16844b88e73002e 0x7844e68025052a 0x7a000c0ab0002) (w 0x17fc52540178d1e 0x211400fc0a517a2 0xc6a982dd1086 0x5140004023802a)) (q (w 0xb745eb83c50a4a 0xc0ed8baf0262 0x21c400f886e8003 0x354c56880230002) (w 0x343c5dd83c900c2 0x9147218bd70146 0x1a9465c82dd0cc6 0x4c40ed8c531a36))))))) (q (q (q (q (q (w 0x5c00a8003175e 0xc400d80050016 0x45448340018016 0x2cc35e401790c6) (w 0x37b44ba8b250226 0x1e3400c84c0803f 0x21cc209838d0ba2 0x44c347805911da)) (q (w 0x5400180110cc6 0x1fa42a780568033 0x16c0e4878d1a3e 0x2ac367884d0a22) (w 0x216406e885f0c46 0x1d9400b801f0032 0xc00286630036 0x44444017802a))) (q (q (w 0x20dc6f640018016 0x2e3318015120e 0x16fc4278e970529 0x2c66f85710db6) (w 0x43b280150cc6 0x12b41b2400b800a 0x2c0456d880f005a 0x15542ae878d0f22)) (q (w 0x21cc1c68b431592 0x23b406e86230156 0xb74331890711ea 0x140058017028a) (w 0x6600a80030002 0x37425080ab10d5 0x51433188df11ae 0x4600a80030022)))) (q (q (q (w 0x23c4250804310e9 0x6e00a80031972 0x28403a8d1d1075 0x3474421401f8006) (w 0x52403a84a1002a 0x2b243c7872d0262 0x3d405581c9003e 0x6c36780dd0a22)) (q (w 0x198c65c80190022 0x400b814505ba 0x1d9400180050016 0x542bf80f08003) (w 0x1fec0078b9e8017 0xc2718f1b0132 0x2c43981d511ea 0x241c5ca885f02aa))) (q (q (w 0x32e4000800511c6 0x1a3c003400b9bda 0x4006800b000f 0x26dc78d400b8006) (w 0x25b44768bbd1012 0x238c271800b05ba 0x540018001000a 0x2e000802f000e)) (q (w 0x582006c015043d 0x366f6800d0d26 0xe342e887f51e35 0x217c089808f10e6) (w 0x14006896d02aa 0x2084001800b0002 0x2e0018001088e 0x26240054007800e))))) (q (q (q (q (w 0x3e00e8002801b 0x111c0058007001a 0x1e06c80018002 0x131c36183eb0191) (w 0x17c06f80e5098a 0x4140288849004a 0x344414e82970a9e 0x4240688b4f1682)) (q (w 0x251448286b70176 0x22b448388e311a2 0x40028663175e 0x2e0018015000e) (w 0xc78a8b3d1f6d 0x14940298872801b 0x23444838001115a 0x188c0068849028a))) (q (q (w 0x54002800711da 0x2bcc12b8bbc801b 0x1f7c38089a1101e 0x53402080f70fb6) (w 0x156c0a88e9d0042 0xc31181cf075a 0x249448f803c8023 0x156c008872b0e52)) (q (w 0x23b43118131001a 0x32e45d788e311ea 0x2c0038001000a 0x2084003400b802a) (w 0x2e001800b088e 0x22b448385a30931 0x2342005c00b0002 0x241c349800b0026)))) (q (q (w 0x43d74007800e 0x247c443400b800e 0x443958729124a 0x1a006c6230ab6) (w 0x198c02a40118d1e 0x1c0488001000a 0x914098800d002a 0x23c446188fb000a)) (q (w 0x2ebc000800911ca 0x244019813710ea 0x5400180070016 0x2c374803a8007) (w 0x245d78007001e 0x80110006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h51 h52 h58 h59 h63 h64 h79 h106 h108 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z821,Z1657,Z2689⟩,⟨⟨Z172,(R Z4011 u60 60),Z172,Z172⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,Z1225,Z2052,Z3327⟩,⟨Z684,Z1510,Z2375,Z3602⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,(R u106 Z1753 106),Z2753⟩,⟨⟨Z188,Z4067,Z188,Z188⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u57 Z3112 57)⟩,⟨(R u106 Z504 106),(R (R Z1311 u28 28) u58 58),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3412⟩,⟨Z718,Z1533,(R u79 Z2428 79),Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z943 51),(R Z1812 u115 115),Z2796⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3246⟩,⟨(R u79 Z556 79),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2287 37),Z3488⟩,⟨(R u79 Z773 79),Z1551,(R Z2482 u108 108),Z3718⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z1018,Z1867,(R Z2858 u115 115)⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,Z1202,Z2027,Z3305⟩,⟨(R Z614 u108 108),(R Z1445 u91 91),(R Z2354 u42 42),Z3525⟩,⟨(R u79 Z805 79),(R (R Z1628 u28 28) u64 64),Z2586,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),Z2693⟩,⟨⟨Z176,Z4017,Z176,Z176⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨Z486,(R Z4167 u63 63),Z486,Z486⟩,Z1232,Z2056,Z3337⟩,⟨Z694,Z1514,Z2387,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u106 Z1758 106),Z2767⟩,⟨⟨Z264,Z4073,Z264,Z264⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u27 Z515 27),Z1325,Z2185,Z3432⟩,⟨Z723,Z1539,Z2444,Z3658⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3915 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u51 (R u27 Z954 27) 51),Z1822,Z2804⟩,⟨⟨(R u79 Z343 79),Z4105,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1187,Z2009,Z3293⟩,⟨(R Z586 u28 28),Z1432,(R u101 Z2311 101),Z3496⟩,⟨Z777,(R u27 Z1558 27),(R Z2486 u108 108),Z3733⟩⟩,⟨⟨⟨Z149,Z3949,Z149,Z149⟩,Z1031,(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,Z2031,Z3309⟩,⟨Z618,(R u21 Z1467 21),(R u106 Z2361 106),Z3563⟩,⟨(R u79 Z809 79),Z1633,(R (R Z2592 u113 113) u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z896,Z1724,(R Z2697 u115 115)⟩,⟨⟨Z180,(R Z4031 u60 60),Z180,Z180⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u106 Z495 106),(R u57 (R u27 Z1248 27) 57),Z2061,Z3352⟩,⟨Z702,Z1518,Z2411,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,Z927,(R u51 Z1771 51),Z2773⟩,⟨⟨Z286,(R Z4078 u63 63),Z286,Z286⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u27 Z522 27),(R (R Z1336 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨(R u79 Z758 79),Z1543,(R Z2459 u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z988 u91 91) u115 115),(R (R Z1843 u44 44) u52 52),(R Z2830 u63 63)⟩,⟨⟨Z372,(R Z4111 u60 60),Z372,Z372⟩,Z1192,Z2019,Z3297⟩,⟨(R (R Z590 u28 28) u44 44),Z1436,Z2332,Z3512⟩,⟨Z791,(R u79 Z1587 79),Z2560,Z3752⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,Z1037,(R u101 Z1890 101),Z2900⟩,⟨⟨(R u65 Z443 65),(R Z4147 u63 63),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2044,Z3316⟩,⟨(R u79 Z645 79),(R u85 Z1487 85),(R u106 Z2367 106),Z3569⟩,⟨(R u79 Z813 79),Z1646,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R Z1737 u42 42),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z184,Z4038,Z184,Z184⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u123 Z3087 123)⟩,⟨Z499,Z1296,(R u106 Z2161 106),Z3388⟩,⟨Z709,Z1527,Z2416,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z933,(R u51 Z1785 51),Z2791⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u79 Z543 79),(R Z1340 u122 122),Z2276,Z3452⟩,⟨(R u79 Z767 79),Z1547,Z2464,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1011 u28 28) u52 52),Z1860,Z2852⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,Z1197,Z2023,Z3301⟩,⟨Z603,Z1440,Z2344,Z3519⟩,⟨Z795,(R u79 Z1599 79),(R Z2566 u58 58),Z3758⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,Z1041,(R u101 Z1896 101),Z2907⟩,⟨⟨Z462,Z4158,Z462,Z462⟩,Z1221,Z2048,Z3321⟩,⟨(R u79 Z657 79),Z1503,Z2371,Z3577⟩,⟨Z817,Z1653,Z2685,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,Z822,Z1658,Z2690⟩,⟨⟨Z173,(R Z4012 u60 60),Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z476,(R Z4164 u63 63),Z476,Z476⟩,Z1226,Z2053,Z3328⟩,⟨Z689,Z1511,Z2379,Z3608⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,Z1754,Z2764⟩,⟨⟨Z190,Z4069,Z190,Z190⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨(R u106 Z505 106),(R (R Z1312 u28 28) u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3415⟩,⟨Z719,Z1536,Z2435,Z3653⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u27 Z944 27),(R Z1815 u115 115),Z2797⟩,⟨⟨Z333,(R Z4101 u63 63),Z333,Z333⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R Z3261 u125 125)⟩,⟨(R Z562 u91 91),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u37 Z2296 37),Z3489⟩,⟨(R u79 Z774 79),Z1552,(R Z2483 u108 108),Z3721⟩⟩,⟨⟨⟨Z146,(R Z3939 u63 63),Z146,Z146⟩,Z1020,(R Z1868 u108 108),Z2859⟩,⟨⟨Z404,(R Z4138 u60 60),Z404,Z404⟩,Z1203,Z2028,Z3306⟩,⟨(R Z615 u108 108),(R u21 Z1449 21),(R u106 Z2356 106),Z3528⟩,⟨(R u79 Z806 79),(R (R Z1629 u28 28) u64 64),(R (R Z2588 u113 113) u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2694 u115 115)⟩,⟨⟨Z177,Z4019,Z177,Z177⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨(R u106 Z489 106),(R u57 (R u27 Z1239 27) 57),Z2057,Z3339⟩,⟨Z695,Z1515,(R (R Z2406 u15 15) u63 63),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,Z1761,Z2768⟩,⟨⟨(R Z270 u5 5),Z4075,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z516,Z1326,Z2188,Z3433⟩,⟨(R u79 Z753 79),Z1540,Z2450,Z3660⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3917 u63 63),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u51 (R u27 Z956 27) 51),(R (R Z1839 u44 44) u52 52),Z2806⟩,⟨⟨(R u79 Z344 79),Z4106,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1189,Z2011,Z3294⟩,⟨(R Z587 u44 44),Z1433,(R u101 Z2317 101),Z3508⟩,⟨Z788,(R (R Z1577 u15 15) u63 63),(R Z2487 u108 108),Z3742⟩⟩,⟨⟨⟨Z150,Z3951,Z150,Z150⟩,Z1032,(R u37 Z1875 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z429,Z4144,Z429,Z429⟩,Z1214,Z2034,Z3310⟩,⟨(R (R Z640 u5 5) u15 15),Z1470,(R u106 Z2362 106),Z3564⟩,⟨(R u79 Z810 79),Z1638,(R Z2593 u122 122),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1725,(R Z2698 u115 115)⟩,⟨⟨Z181,Z4032,Z181,Z181⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z496,(R u57 (R u27 Z1251 27) 57),(R u57 Z2076 57),Z3353⟩,⟨Z704,Z1519,(R u79 Z2412 79),Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,(R u51 Z1773 51),Z2776⟩,⟨⟨Z287,Z4079,Z287,Z287⟩,(R u21 Z1143 21),(R u37 Z1972 37),Z3200⟩,⟨(R u27 Z528 27),(R (R Z1337 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R u79 Z761 79),Z1544,(R (R Z2460 u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R (R Z1844 u44 44) u52 52),Z2840⟩,⟨⟨Z377,Z4112,Z377,Z377⟩,Z1193,Z2020,Z3298⟩,⟨(R (R Z591 u28 28) u44 44),Z1437,Z2333,Z3514⟩,⟨Z792,Z1588,(R (R Z2562 u52 52) u58 58),Z3753⟩⟩,⟨⟨⟨Z157,(R Z3958 u60 60),Z157,Z157⟩,Z1038,(R u101 Z1891 101),Z2903⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4154,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1218,Z2045,Z3317⟩,⟨(R u79 Z647 79),(R (R Z1496 u89 89) u125 125),(R u106 Z2368 106),Z3570⟩,⟨Z814,Z1647,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,(R u106 Z1749 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z185,Z4044,Z185,Z185⟩,(R u85 Z1108 85),(R u101 Z1937 101),Z3096⟩,⟨(R u106 Z500 106),Z1305,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3395⟩,⟨Z714,Z1529,(R u79 Z2417 79),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z934,Z1796,Z2792⟩,⟨⟨(R Z298 u69 69),Z4095,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u79 Z545 79),(R u27 Z1358 27),(R u37 Z2278 37),Z3454⟩,⟨(R u79 Z768 79),Z1548,Z2469,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1013 u28 28) u52 52),Z1863,(R Z2853 u115 115)⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,Z1199,Z2024,Z3302⟩,⟨Z605,(R Z1441 u91 91),Z2345,Z3521⟩,⟨Z796,Z1606,Z2579,Z3759⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2908⟩,⟨⟨Z465,(R Z4160 u63 63),Z465,Z465⟩,Z1222,Z2049,Z3322⟩,⟨(R u79 Z660 79),Z1504,(R u106 Z2372 106),Z3578⟩,⟨Z818,Z1654,Z2686,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z823,(R u37 (R u1 Z1666 1) 37),Z2691⟩,⟨⟨Z174,(R Z4015 u63 63),Z174,Z174⟩,Z1076,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨(R Z481 u42 42),(R Z4165 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1227,Z2054,Z3331⟩,⟨Z690,Z1512,Z2382,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z920,(R u106 Z1755 106),Z2765⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,Z1128,Z1957,Z3158⟩,⟨Z506,(R Z1313 u58 58),Z2170,Z3417⟩,⟨Z720,Z1537,Z2437,Z3654⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u51 (R u27 Z945 27) 51),(R Z1817 u115 115),Z2802⟩,⟨⟨(R u79 Z334 79),(R Z4102 u63 63),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1180,(R u101 Z1999 101),Z3291⟩,⟨Z565,(R (R u27 Z1367 27) u59 59),Z2299,Z3491⟩,⟨(R u79 Z775 79),Z1553,(R Z2484 u108 108),Z3722⟩⟩,⟨⟨⟨Z147,Z3944,Z147,Z147⟩,Z1027,(R Z1869 u108 108),Z2875⟩,⟨⟨Z405,(R Z4140 u63 63),Z405,Z405⟩,Z1205,Z2029,Z3307⟩,⟨(R Z616 u108 108),(R u21 Z1452 21),Z2358,Z3545⟩,⟨(R u79 Z807 79),(R (R Z1631 u28 28) u64 64),(R (R Z2589 u113 113) u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u101 (R u65 Z1698 65) 101),(R Z2695 u115 115)⟩,⟨⟨Z178,Z4022,Z178,Z178⟩,(R u21 Z1083 21),(R u37 Z1914 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z491,(R u57 Z1242 57),Z2058,Z3341⟩,⟨Z697,Z1516,(R (R Z2408 u15 15) u63 63),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z1765,Z2770⟩,⟨⟨Z284,(R Z4076 u60 60),Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u27 Z520 27),Z1328,(R (R Z2191 u44 44) u59 59),Z3434⟩,⟨(R u79 Z755 79),Z1541,(R (R Z2456 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,(R Z1840 u44 44),(R u51 Z2812 51)⟩,⟨⟨(R u79 Z346 79),Z4108,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1190,Z2016,Z3295⟩,⟨(R (R Z588 u28 28) u44 44),Z1434,(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨Z789,(R u79 Z1582 79),(R u57 (R u51 Z2490 51) 57),Z3746⟩⟩,⟨⟨⟨Z151,Z3952,Z151,Z151⟩,Z1033,(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4145 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,Z2042,Z3312⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1475 85),Z2365,Z3566⟩,⟨(R u79 Z811 79),Z1641,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,Z1728,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z182,(R Z4033 u63 63),Z182,Z182⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u123 Z3083 123)⟩,⟨Z497,Z1288,(R u57 Z2080 57),Z3359⟩,⟨Z705,Z1520,Z2413,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z930,Z1774,Z2778⟩,⟨⟨Z288,Z4080,Z288,Z288⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u27 Z532 27),(R (R Z1338 u89 89) u122 122),(R Z2196 u59 59),Z3445⟩,⟨(R u79 Z762 79),Z1545,(R (R Z2461 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3928,(R u65 Z126 65),(R u65 Z126 65)⟩,Z990,Z1851,Z2841⟩,⟨⟨Z379,(R Z4113 u63 63),Z379,Z379⟩,Z1195,Z2021,Z3299⟩,⟨Z596,Z1438,Z2339,Z3515⟩,⟨Z793,(R u79 Z1589 79),(R (R Z2563 u52 52) u58 58),Z3755⟩⟩,⟨⟨⟨Z158,(R Z3960 u63 63),Z158,Z158⟩,Z1039,(R u101 Z1894 101),Z2905⟩,⟨⟨Z459,(R Z4156 u60 60),Z459,Z459⟩,Z1219,Z2046,Z3318⟩,⟨(R u79 Z648 79),Z1500,Z2369,Z3572⟩,⟨Z815,Z1648,(R (R u51 Z2620 51) u59 59),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,Z904,Z1750,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z186,(R Z4047 u60 60),Z186,Z186⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u106 Z501 106),(R Z1309 u28 28),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3403⟩,⟨Z715,Z1530,(R u79 Z2418 79),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3903,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,Z1798,Z2793⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4097 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R Z3210 u122 122)⟩,⟨Z547,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2281 37),Z3456⟩,⟨(R u79 Z771 79),Z1549,Z2475,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1014 u28 28) u52 52),(R Z1865 u108 108),(R Z2854 u115 115)⟩,⟨⟨Z401,(R Z4130 u60 60),Z401,Z401⟩,Z1200,Z2025,Z3303⟩,⟨Z612,(R Z1442 u91 91),Z2349,Z3522⟩,⟨Z797,Z1608,Z2580,Z3760⟩⟩,⟨⟨⟨Z162,Z4002,Z162,Z162⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2910⟩,⟨⟨Z470,(R Z4161 u63 63),Z470,Z470⟩,Z1223,Z2050,Z3323⟩,⟨(R Z669 u69 69),Z1506,(R u106 Z2373 106),Z3579⟩,⟨Z819,Z1655,Z2687,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2692⟩,⟨⟨Z175,(R Z4016 u63 63),Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨(R Z484 u42 42),(R (R Z4166 u60 60) u63 63),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1228,Z2055,Z3335⟩,⟨Z692,Z1513,Z2383,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,Z921,(R u106 Z1756 106),Z2766⟩,⟨⟨Z262,Z4071,Z262,Z262⟩,Z1129,Z1958,Z3178⟩,⟨Z512,(R (R Z1314 u28 28) u58 58),Z2181,Z3418⟩,⟨Z721,Z1538,Z2439,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3914,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u51 Z946 51),Z1818,Z2803⟩,⟨⟨(R u79 Z335 79),Z4104,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1182,(R u101 Z2000 101),Z3292⟩,⟨Z576,Z1431,(R u101 Z2304 101),Z3495⟩,⟨(R u79 Z776 79),(R u27 Z1554 27),Z2485,Z3724⟩⟩,⟨⟨⟨Z148,Z3946,Z148,Z148⟩,Z1029,(R Z1870 u108 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1206,Z2030,Z3308⟩,⟨(R Z617 u108 108),(R u21 Z1462 21),Z2359,Z3546⟩,⟨(R u79 Z808 79),(R (R Z1632 u28 28) u64 64),(R (R Z2591 u113 113) u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1712,(R Z2696 u115 115)⟩,⟨⟨Z179,Z4025,Z179,Z179⟩,Z1102,Z1931,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u106 Z492 106),(R u57 Z1245 57),Z2060,Z3351⟩,⟨Z698,Z1517,Z2409,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,Z925,Z1770,Z2771⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R Z3183 u58 58)⟩,⟨Z521,Z1331,(R (R Z2193 u44 44) u59 59),Z3436⟩,⟨(R u79 Z756 79),Z1542,(R (R Z2458 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z984 u91 91) u115 115),(R (R Z1842 u44 44) u52 52),(R u51 Z2813 51)⟩,⟨⟨Z370,Z4110,Z370,Z370⟩,Z1191,Z2017,Z3296⟩,⟨(R (R Z589 u28 28) u44 44),Z1435,Z2329,Z3510⟩,⟨Z790,Z1583,Z2541,Z3749⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z1036,(R u101 Z1889 101),Z2899⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,Z2043,Z3314⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1481 85),(R u106 Z2366 106),Z3568⟩,⟨(R u79 Z812 79),Z1644,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R Z1734 u42 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z183,Z4035,Z183,Z183⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R u123 Z3085 123)⟩,⟨(R u106 Z498 106),Z1294,(R u57 Z2083 57),Z3380⟩,⟨Z706,Z1525,(R u79 Z2415 79),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R u51 Z1782 51),Z2790⟩,⟨⟨Z289,Z4083,Z289,Z289⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u79 Z539 79),(R (R Z1339 u89 89) u122 122),(R (R Z2218 u105 105) u108 108),Z3447⟩,⟨(R u79 Z765 79),Z1546,Z2463,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,Z1854,Z2842⟩,⟨⟨Z392,Z4125,Z392,Z392⟩,Z1196,Z2022,Z3300⟩,⟨Z599,Z1439,Z2343,Z3517⟩,⟨Z794,(R u79 Z1595 79),(R (R Z2565 u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,Z1040,(R u101 Z1895 101),Z2906⟩,⟨⟨Z460,(R Z4157 u60 60),Z460,Z460⟩,Z1220,Z2047,Z3319⟩,⟨(R u79 Z656 79),Z1501,Z2370,Z3574⟩,⟨Z816,Z1652,Z2684,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,Z906,(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z187,(R Z4049 u63 63),Z187,Z187⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z3111 57)⟩,⟨(R u106 Z503 106),(R (R Z1310 u28 28) u58 58),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3408⟩,⟨Z717,Z1532,(R u79 Z2424 79),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z941 27),Z1800,Z2794⟩,⟨⟨(R u79 Z331 79),(R Z4098 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u123 Z3244 123)⟩,⟨(R u79 Z551 79),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2284 37),Z3458⟩,⟨(R u79 Z772 79),Z1550,Z2481,Z3716⟩⟩,⟨⟨⟨Z139,(R Z3937 u60 60),Z139,Z139⟩,(R (R Z1015 u28 28) u52 52),(R Z1866 u108 108),(R Z2855 u115 115)⟩,⟨⟨Z402,(R Z4132 u63 63),Z402,Z402⟩,Z1201,Z2026,Z3304⟩,⟨(R Z613 u108 108),(R Z1443 u91 91),(R Z2351 u42 42),Z3524⟩,⟨(R u79 Z804 79),Z1614,Z2583,Z3761⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,(R u85 Z1062 85),Z1905,Z2911⟩,⟨⟨Z471,(R Z4162 u60 60),Z471,Z471⟩,Z1224,Z2051,Z3325⟩,⟨Z671,Z1507,(R u106 Z2374 106),Z3589⟩,⟨Z820,Z1656,Z2688,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
