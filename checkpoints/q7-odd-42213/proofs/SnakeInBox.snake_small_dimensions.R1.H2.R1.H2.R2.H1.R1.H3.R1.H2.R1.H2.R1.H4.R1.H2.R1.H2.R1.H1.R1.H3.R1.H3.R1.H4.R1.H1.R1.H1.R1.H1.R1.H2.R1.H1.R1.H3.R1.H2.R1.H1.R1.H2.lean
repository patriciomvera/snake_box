import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2543380 : Store4 := (node (node (node (node (node (lf 286725) (lf 1925295) (lf 14966989007) (lf 3375413)) (node (lf 95118293082253) (lf 103916265447589) (lf 53332690001951) (lf 123154966773776)) (node (lf 118207768879251) (lf 139101174472891) (lf 16980484301) (lf 16643981347)) (node (lf 6509797393) (lf 13758963909) (lf 2089087) (lf 123158724870216))) (node (node (lf 13221568645) (lf 4228259887) (lf 123709085573265) (lf 3260747)) (node (lf 114910844559501) (lf 105015777091751) (lf 140202699612319) (lf 117657945423896)) (node (lf 1253401) (lf 9298023808194401632412) (lf 140203773452495) (lf 105565196386356)) (node (lf 11342749829) (lf 127008023060679) (lf 141304358969569) (lf 138553498501216))) (node (node (lf 13355835527) (lf 35737416605737) (lf 14430134419) (lf 3539303)) (node (lf 1220629) (lf 136901614297257) (lf 1892579) (lf 109961632350236)) (node (lf 981886983952621714) (lf 106115691307167) (lf 2056403) (lf 117659958689846)) (node (lf 127004935774343) (lf 12101532530700077006856) (lf 3187075) (lf 127004935774343))) (node (node (lf 110510650499207) (lf 12953460905) (lf 118211594469526) (lf 3375485)) (node (lf 12147957909) (lf 9150449853405299277976) (lf 130857387475110) (lf 123155906297886)) (node (lf 999903581552459918) (lf 106115691421873) (lf 17114833147) (lf 138551351017536)) (node (lf 101716168335525) (lf 1794255) (lf 3375385) (lf 101716168335525)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 16040714439) (lf 3424567)) (node (lf 112711552966797) (lf 846777897163571364) (lf 69825364418591) (lf 138548129792016)) (node (lf 100615582834823) (lf 106115557138605) (lf 15906480301) (lf 100066832859176)) (node (lf 6510092313) (lf 1679557) (lf 1720444884026638398) (lf 138551887888456))) (node (node (lf 13221666949) (lf 11879702695) (lf 114912724066449) (lf 3424599)) (node (lf 936845489248256140) (lf 855785096552530070) (lf 140202699514015) (lf 15771828248)) (node (lf 828746454143238280) (lf 69823350956087) (lf 9372022478413690945710) (lf 117659824472116)) (node (lf 810742502202318980) (lf 118211393151111) (lf 17249050873) (lf 138553901154406))) (node (node (lf 1122313) (lf 97318524493969) (lf 1720468) (lf 3309935)) (node (lf 10182728842672787832836) (lf 136902151184565) (lf 15168209060) (lf 15771861020)) (node (lf 103914386186381) (lf 140200551866551) (lf 1728691) (lf 136351656640566)) (node (lf 127005875298439) (lf 936859236700815496) (lf 3293443) (lf 127005875298439))) (node (node (lf 84122371432581) (lf 12282405043) (lf 16846151899) (lf 3506559)) (node (lf 12147925125) (lf 12819325083) (lf 57731273269289) (lf 138549069316126)) (node (lf 4362330141) (lf 1153027620231151800) (lf 17114816699) (lf 14362894422)) (node (lf 101716168319113) (lf 1053962173398220994) (lf 3309863) (lf 101716168319113)))) (node (node (node (lf 1597587) (lf 12684992677) (lf 1712209) (lf 3440961)) (node (lf 87420906365063) (lf 846777897163456660) (lf 123710025162959) (lf 10200834072)) (node (lf 118208171532435) (lf 139101174472877) (lf 13503516619794991923246) (lf 117659019165736)) (node (lf 319523) (lf 47834058006599) (lf 1153061709118423230) (lf 15772336214))) (node (node (lf 4764917767) (lf 12819226791) (lf 15101206729) (lf 3178845)) (node (lf 1543675923) (lf 106115288719541) (lf 6510338129) (lf 86871887822876)) (node (lf 101165338640520) (lf 69823216672815) (lf 17248690353) (lf 15772057652)) (node (lf 56628540153895) (lf 8486430125394151096454) (lf 17249050817) (lf 16912449643))) (node (node (lf 40134925950981) (lf 11879702673) (lf 1761367) (lf 3375481)) (node (lf 99516339626131) (lf 106115288604825) (lf 61029808136231) (lf 10603487262)) (node (lf 103364630364300) (lf 140200551833759) (lf 1024053) (lf 13087801408)) (node (lf 1035927981531652230) (lf 114362699776136) (lf 3482023) (lf 1035927981531652230))) (node (node (lf 110511187370117) (lf 12282388627) (lf 68725987057755) (lf 86871082516496)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 1941739) (lf 12214255651)) (node (lf 6509813785) (lf 1597507) (lf 1711436585126035516) (lf 1925187)) (node (lf 828755251310133384) (lf 6241755149) (lf 3506473) (lf 828755251310133384)))) (node (node (node (lf 4630814725) (lf 15906349229) (lf 123709085573321) (lf 3375433)) (node (lf 96217938911367) (lf 170428463505430) (lf 123710025097375) (lf 105563317338136)) (node (lf 118209782210711) (lf 139100905971869) (lf 16040911023) (lf 136350717116456)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 17249067261) (lf 126458870415456))) (node (node (lf 11208302727) (lf 16040452239) (lf 1761491) (lf 3490145)) (node (lf 12013707411) (lf 106115288719529) (lf 17181712606) (lf 100066027552796)) (node (lf 102815008792731) (lf 140200686117051) (lf 1153052362329948336) (lf 105565330604086)) (node (lf 96218610196615) (lf 12101532530700077023300) (lf 141303956119745) (lf 138555109113976))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 1540282755446259734) (lf 3506553)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 131407143297191) (lf 105563719991326)) (node (lf 105014032031887) (lf 1581121) (lf 17181909176) (lf 126456722931776)) (node (lf 10920940888539839889416) (lf 1695949) (lf 3326217) (lf 10920940888539839889416))) (node (node (lf 110512261177481) (lf 103916265447603) (lf 12839366271999406604316) (lf 100065222246416)) (node (lf 47832446984199) (lf 68723839311925) (lf 1941613) (lf 14362001443)) (node (lf 1946361873) (lf 1728707) (lf 1153060609606910140) (lf 16913031292)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 3309867) (lf 10994736881380318609442))))) (node (node (node (node (lf 286727) (lf 128655344124076) (lf 16040730831) (lf 3506485)) (node (lf 112710479126669) (lf 103916265447573) (lf 69825498701855) (lf 126453501706256)) (node (lf 87421443301511) (lf 103916399665309) (lf 16980484269) (lf 16912449571)) (node (lf 6510092317) (lf 1646789) (lf 210015244632158) (lf 126457259802696))) (node (node (lf 11074117765) (lf 7449485359) (lf 14027448465) (lf 3293515)) (node (lf 792713258540826760) (lf 101717107859607) (lf 140202699579599) (lf 123155503644696)) (node (lf 1261021641035644936) (lf 1564735) (lf 140203773452463) (lf 12080144436)) (node (lf 99517413499013) (lf 118210990497927) (lf 141304358969537) (lf 139653010145376))) (node (node (lf 11208417415) (lf 35737416572945) (lf 14698569875) (lf 3342697)) (node (lf 29138736029715) (lf 136901614297241) (lf 15906414757) (lf 117658213859356)) (node (lf 1286173) (lf 140200686117039) (lf 2056371) (lf 123157516910646)) (node (lf 100617059360903) (lf 114912455614661) (lf 3195139) (lf 100617059360903))) (node (node (lf 92919001325703) (lf 11879653521) (lf 122060220711062) (lf 3359103)) (node (lf 99516339626117) (lf 12819341499) (lf 1071983720075411622) (lf 126454441230366)) (node (lf 999903581552427150) (lf 141300197728433) (lf 16980599003) (lf 139650862661696)) (node (lf 101716705222823) (lf 1925327) (lf 3490073) (lf 101716705222823)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 13893165199) (lf 3506487)) (node (lf 774704907479523460) (lf 846777897163571348) (lf 123710025195735) (lf 139647641436176)) (node (lf 118207768879239) (lf 106115557138589) (lf 139104127393965) (lf 105564391079976)) (node (lf 6510092305) (lf 13758931077) (lf 141304358985951) (lf 139651399532616))) (node (node (lf 13221798021) (lf 12819243183) (lf 15101206733) (lf 3473751)) (node (lf 936845489248256136) (lf 828762948696850582) (lf 9371954918371161194702) (lf 136349643374616)) (node (lf 84122707067016) (lf 69823350956079) (lf 17248936173) (lf 123157382692916)) (node (lf 1368103) (lf 127007486173319) (lf 141304224751841) (lf 139653412798566))) (node (node (lf 40133852209159) (lf 11879702697) (lf 14094467220) (lf 3342703)) (node (lf 86321931657363) (lf 101716973658265) (lf 129757540286628) (lf 136349911810076)) (node (lf 103914386137229) (lf 140200551866527) (lf 137454121795762) (lf 138550679928886)) (node (lf 819750800968704134) (lf 936859236700815496) (lf 3326211) (lf 819750800968704134))) (node (node (lf 92918464454789) (lf 12550840499) (lf 14967070875) (lf 3539327)) (node (lf 6641530511650192507012) (lf 16845889723) (lf 66527500509225) (lf 139648580960286)) (node (lf 6509813789) (lf 1153027620231151792) (lf 16846119099) (lf 15033172035)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 3326247) (lf 6789194545579406164104)))) (node (node (node (lf 106662426886276) (lf 11611185293) (lf 53331750412361) (lf 3522881)) (node (lf 113809185431687) (lf 1499191) (lf 140202833862871) (lf 92369177608216)) (node (lf 118209782145171) (lf 139101174472861) (lf 13503584176538449985582) (lf 123156577386536)) (node (lf 1351717) (lf 56630687899719) (lf 1153061708313116862) (lf 136353804124246))) (node (node (lf 4765048839) (lf 11745419407) (lf 123709085524113) (lf 3277149)) (node (lf 1234000593027235859) (lf 101717107974313) (lf 1585320401457348688) (lf 10469269532)) (node (lf 101165338624136) (lf 69823216672799) (lf 140753462198480) (lf 136351522422836)) (node (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 141304224555201) (lf 16913358972))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 188022797295686) (lf 3424633)) (node (lf 10537312403) (lf 136902151184553) (lf 1612349146718330918) (lf 92369580261406)) (node (lf 103364630315148) (lf 140200551768223) (lf 2039929) (lf 109964048269376)) (node (lf 1384489) (lf 647245) (lf 3514795) (lf 1384489))) (node (node (lf 110512261111941) (lf 12550824083) (lf 53332555816989) (lf 9663963152)) (node (lf 47832447000599) (lf 1548349) (lf 1958123) (lf 12885426211)) (node (lf 4362330129) (lf 581699) (lf 141304224768189) (lf 16643981379)) (node (lf 828759099802173576) (lf 14027432133) (lf 3522857) (lf 828759099802173576)))) (node (node (node (lf 9463472261) (lf 15906218125) (lf 14027448521) (lf 3424585)) (node (lf 113810124955783) (lf 170427993604118) (lf 140202833862815) (lf 10201096216)) (node (lf 118209782145159) (lf 139100905906333) (lf 17114718415) (lf 138549740404776)) (node (lf 11611218085) (lf 98531217821735768159698950) (lf 141304359002337) (lf 15033262176))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 1794259) (lf 3514795)) (node (lf 10403111059) (lf 106115288719513) (lf 140752589668560) (lf 105563585773596)) (node (lf 120407194837147) (lf 106115691372719) (lf 140753461969072) (lf 12214362166)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 17248821441) (lf 139654620758136))) (node (node (lf 79791760533807327459983364) (lf 12953460909) (lf 1540282755446259734) (lf 3539321)) (node (lf 10537345173) (lf 9150449853405433594024) (lf 130857387704518) (lf 13087522846)) (node (lf 855771350710796430) (lf 4362592317) (lf 17181909176) (lf 12885778496)) (node (lf 10920940892388331929608) (lf 1679555) (lf 3490067) (lf 10920940892388331929608))) (node (node (lf 110512261243017) (lf 101716973740197) (lf 12839492372788972978204) (lf 105562780467216)) (node (lf 84022336846697872777953286) (lf 35738221912093) (lf 2072813) (lf 15033172003)) (node (lf 4362313753) (lf 1859779) (lf 140754468946108) (lf 17046683715)) (node (lf 1433773) (lf 5436465223) (lf 3326251) (lf 1433773))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703013) (lf 14027448463) (lf 3522869)) (node (lf 112711552868493) (lf 101716973625493) (lf 69825364451415) (lf 15771762704)) (node (lf 100615985504407) (lf 139100906021045) (lf 16980484301) (lf 17046683683)) (node (lf 4362280977) (lf 13490495621) (lf 210015244632126) (lf 15772221512))) (node (node (lf 13221601413) (lf 7449468967) (lf 123709085556937) (lf 3342667)) (node (lf 936828446616682632) (lf 105015642742935) (lf 122609976598687) (lf 126454038577176)) (node (lf 101715094462601) (lf 69823350956091) (lf 131407143362735) (lf 13087703092)) (node (lf 12148121765) (lf 127007083520135) (lf 17249067233) (lf 15772467302))) (node (node (lf 13355901063) (lf 11215908654132681342992) (lf 14161584277) (lf 3244399)) (node (lf 29139004497941) (lf 106115288703145) (lf 15839543492) (lf 123155772080156)) (node (lf 6241361941) (lf 140200686117023) (lf 1859795) (lf 126456051843126)) (node (lf 127005875364007) (lf 110514274869385) (lf 3227907) (lf 127005875364007))) (node (node (lf 110511187370119) (lf 12953460881) (lf 999917328870719638) (lf 3383707)) (node (lf 10537312389) (lf 12685107355) (lf 66527500755017) (lf 15771877406)) (node (lf 8191210140077751713934) (lf 869299194305118384) (lf 16980598971) (lf 13423370312)) (node (lf 101716168335497) (lf 1794243) (lf 3522841) (lf 101716168335497)))) (node (node (node (lf 1204359) (lf 11879686285) (lf 16040845519) (lf 3522871)) (node (lf 918828891648401540) (lf 828761849185206420) (lf 140202833862875) (lf 85772107743256)) (node (lf 118209782161559) (lf 139101174472885) (lf 1957999) (lf 13087604776)) (node (lf 10625612833327407104016) (lf 1613957) (lf 1153061709118554334) (lf 123159664394326))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 123709085556881) (lf 3490135)) (node (lf 936845489248239752) (lf 855785096552431766) (lf 9371954918371161129118) (lf 138548666662936)) (node (lf 101165338640532) (lf 69823350956063) (lf 17248936145) (lf 126455917625396)) (node (lf 30239724216359) (lf 127008023044231) (lf 141304224751809) (lf 16643981419))) (node (node (lf 40134925950983) (lf 106114751783057) (lf 14094467220) (lf 3482023)) (node (lf 99516071190675) (lf 136901614280873) (lf 15839297700) (lf 138548935098396)) (node (lf 86321998758028) (lf 105015642808479) (lf 1024121) (lf 139650191573046)) (node (lf 1035927981531660455) (lf 110514207752328) (lf 3350935) (lf 1035927981531660455))) (node (node (lf 110510650499205) (lf 12148170899) (lf 16846119067) (lf 83572547584016)) (node (lf 1237015) (lf 12550824091) (lf 1621361843598311464) (lf 11274616867)) (node (lf 2080579601) (lf 1153027620231119024) (lf 9372081034554964132026) (lf 15033983072)) (node (lf 828759099802173604) (lf 6241755205) (lf 3375401) (lf 828759099802173604)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 53331750395977) (lf 3547567)) (node (lf 96217938927759) (lf 34638307581975) (lf 123710025162911) (lf 98966247473176)) (node (lf 100615985488007) (lf 103915996946589) (lf 17114718439) (lf 126455112319016)) (node (lf 29140078370853) (lf 47833655336967) (lf 1148555359906676926) (lf 138552827412566))) (node (node (lf 9597689991) (lf 16040452263) (lf 14027399313) (lf 3318163)) (node (lf 10134659219) (lf 101717107974297) (lf 140752589668560) (lf 92369446043676)) (node (lf 1269787) (lf 106115691405495) (lf 140753462198448) (lf 138550545711156)) (node (lf 88859811120685952352403462) (lf 1646665) (lf 17249018081) (lf 17046683755))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 188022797295638) (lf 3449251)) (node (lf 12147925139) (lf 136902151184537) (lf 1612345848116068390) (lf 98966650126366)) (node (lf 1302559) (lf 9371810785588751548590) (lf 25233924200) (lf 117660629778496)) (node (lf 57727649128457) (lf 745551) (lf 3547567) (lf 57727649128457))) (node (node (lf 92919001391241) (lf 1482805) (lf 68725987057741) (lf 92368640737296)) (node (lf 47832446984211) (lf 35738222026781) (lf 1925347) (lf 1597475)) (node (lf 6509813777) (lf 1614019) (lf 141304224653501) (lf 16644595832)) (node (lf 828759099802157192) (lf 15906513101) (lf 3162411) (lf 828759099802157192)))) (node (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 114912858284177) (lf 3490121)) (node (lf 113811198828687) (lf 1396149973036613654) (lf 140202699612375) (lf 13087473688)) (node (lf 7895918115861830975622) (lf 7084401006900703232156) (lf 17114718383) (lf 139649252048936)) (node (lf 99517145063557) (lf 127007486189767) (lf 141304359002305) (lf 15772418144))) (node (node (lf 10134610055) (lf 1450033) (lf 1728659) (lf 3359079)) (node (lf 14161207443) (lf 136902151184567) (lf 140752589668560) (lf 10469531676)) (node (lf 120409073885339) (lf 106115691372703) (lf 140753327751344) (lf 13087719478)) (node (lf 100616656707719) (lf 12101532526851584983048) (lf 9482770506747171569856) (lf 139654889193596))) (node (node (lf 84122371432583) (lf 11879686289) (lf 122060220809414) (lf 3187075)) (node (lf 99516071190661) (lf 9150418326558640242840) (lf 130857387704486) (lf 109961766567966)) (node (lf 999886538786652302) (lf 4362592305) (lf 2039992) (lf 15772155968)) (node (lf 10920940892388331913224) (lf 1794253) (lf 3178773) (lf 10920940892388331913224))) (node (node (lf 7379454317793297612932) (lf 101716973740181) (lf 1826911) (lf 13087408144)) (node (lf 87421443301523) (lf 106115557187765) (lf 1941709) (lf 15435874339)) (node (lf 6509797401) (lf 1613893) (lf 139105000063164) (lf 17047249022)) (node (lf 1925293) (lf 7449731143) (lf 3440941) (lf 1925293))))) (node (node (node (node (lf 1106053) (lf 90673421238059478307602444) (lf 14966972615) (lf 3359031)) (node (lf 95118293049477) (lf 103915996881045) (lf 69825364418639) (lf 136349106503696)) (node (lf 118208171548823) (lf 139100906021021) (lf 16980484269) (lf 98967321215016)) (node (lf 6509764625) (lf 13490495621) (lf 210015244501054) (lf 136352864600136))) (node (node (lf 11074183301) (lf 7449600047) (lf 14027432137) (lf 3359063)) (node (lf 7674638247921714299016) (lf 855785096552530086) (lf 140202699579551) (lf 10201423896)) (node (lf 101715094446217) (lf 35738356211743) (lf 140203773255855) (lf 109963242962996)) (node (lf 12148056197) (lf 127008023109831) (lf 17249067201) (lf 136354877866086))) (node (node (lf 13356032135) (lf 106114751783081) (lf 1720516) (lf 3285391)) (node (lf 29138736029701) (lf 106115288703129) (lf 15839543460) (lf 126454307012636)) (node (lf 6241624093) (lf 105015911309471) (lf 1859763) (lf 15772074038)) (node (lf 127005338427527) (lf 114362699792580) (lf 3252619) (lf 127005338427527))) (node (node (lf 110512261111943) (lf 7084346957107568115856) (lf 1794139) (lf 3441023)) (node (lf 12147990677) (lf 16845873339) (lf 66527500754985) (lf 136350046027806)) (node (lf 2080612377) (lf 9445602264933595545776) (lf 17114816731) (lf 14362001475)) (node (lf 101716705222821) (lf 1925339) (lf 3244321) (lf 101716705222821)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 16040714383) (lf 3350935)) (node (lf 918828892453707908) (lf 846776247694688404) (lf 123710025195679) (lf 86871619387416)) (node (lf 100615985488019) (lf 106115557073053) (lf 69826438291535) (lf 109962437656616)) (node (lf 303139) (lf 1630279) (lf 1153061709118554302) (lf 126458199326806))) (node (node (lf 1105927) (lf 16040468655) (lf 14027432081) (lf 3539287)) (node (lf 1204243) (lf 855784546461073558) (lf 1843297) (lf 139648178307096)) (node (lf 828746454143238280) (lf 69823216705591) (lf 17248919761) (lf 12080472116)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 17249050849) (lf 16644923512))) (node (node (lf 40133852209157) (lf 12953460911) (lf 1605780) (lf 3252619)) (node (lf 10268876947) (lf 136901614280857) (lf 1892455) (lf 139648446742556)) (node (lf 103364630364308) (lf 140200551833775) (lf 991285) (lf 12885450816)) (node (lf 1035923583082487942) (lf 114362699792520) (lf 3449251) (lf 1035923583082487942))) (node (node (lf 92919001325701) (lf 12550856883) (lf 1126021967331868826) (lf 85771570872336)) (node (lf 30238650343447) (lf 16845856923) (lf 909419) (lf 12080021539)) (node (lf 4362330137) (lf 1153027620096901296) (lf 2072701) (lf 15436636262)) (node (lf 792726454291169416) (lf 7315628109) (lf 3457321) (lf 792726454291169416)))) (node (node (node (lf 2483200005) (lf 12684992653) (lf 53331750363153) (lf 3227975)) (node (lf 113810124972175) (lf 170428463505446) (lf 140202833862863) (lf 100065759117336)) (node (lf 118208171532423) (lf 139100905971885) (lf 16040911055) (lf 15771959336)) (node (lf 24741763391493) (lf 56630687948871) (lf 141304359002361) (lf 139652339056726))) (node (node (lf 10134560903) (lf 16040583343) (lf 15101206673) (lf 3375457)) (node (lf 10403094675) (lf 136901614297269) (lf 15101313232) (lf 98966515908636)) (node (lf 87421711769747) (lf 106115691405471) (lf 130857723101360) (lf 139650057355316)) (node (lf 100617059377319) (lf 44535120453641) (lf 17249018049) (lf 17047576702))) (node (node (lf 40134926016521) (lf 11879686313) (lf 188022327394326) (lf 3473785)) (node (lf 86321931657349) (lf 136901614182553) (lf 127008828350631) (lf 100066161770526)) (node (lf 105014032031895) (lf 9371810785588751483038) (lf 2097401) (lf 123158187999296)) (node (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 3383707) (lf 10920940892388331929636))) (node (node (lf 110511187435657) (lf 1387141674136010772) (lf 53332555702301) (lf 98965710602256)) (node (lf 47832447049751) (lf 35738221977645) (lf 2056427) (lf 13422362659)) (node (lf 6510092319) (lf 1630403) (lf 140754468946156) (lf 16912449603)) (node (lf 385059) (lf 15906480325) (lf 3244331) (lf 385059)))) (node (node (node (lf 11074084997) (lf 1433647) (lf 15101206735) (lf 3162443)) (node (lf 927837191354310790) (lf 1396149973036613654) (lf 122610245099679) (lf 109961363914776)) (node (lf 7896026205551422750854) (lf 9298023808194401697964) (lf 16040714415) (lf 100067638165556)) (node (lf 12148088997) (lf 113812943986823) (lf 17249067257) (lf 136354475212896))) (node (node (lf 11208351879) (lf 35737416622121) (lf 14698602707) (lf 3457383)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 17181712592) (lf 13087506460)) (node (lf 981886983818403986) (lf 140200686117047) (lf 2056419) (lf 109963377180726)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 3162371) (lf 127005875314855))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 122060220809366) (lf 3219847)) (node (lf 10268876933) (lf 9150449853405433495704) (lf 127008761233574) (lf 117658348077086)) (node (lf 999903581552459926) (lf 1441187619047702576) (lf 17181909176) (lf 136352327729216)) (node (lf 97318121824421) (lf 1695939) (lf 3211543) (lf 97318121824421))) (node (node (lf 86321394720901) (lf 103915996995749) (lf 69825498701911) (lf 109960827043856)) (node (lf 100615582834835) (lf 106115557187741) (lf 1941677) (lf 1925155)) (node (lf 4362313745) (lf 13758963909) (lf 140754468831420) (lf 117661166649416)) (node (lf 1532079) (lf 14027448519) (lf 3178801) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4a3dfc39308a5 0xa423e0c05d00d2 0x1f0e07181a3062a 0xa423e2c2690551) (w 0x161a3e3c0e3033a 0xd0c10147c98666 0xfe404643398672 0x1f3633286268f97)) (q (w 0x18fc26a47cf8c32 0x181a2e8c62b0ba2 0xa642f086078cca 0x1f4e24187c88fa3) (w 0x16323eac54709b9 0x13ec2bb47d78a82 0x5023edc5630fb3 0x5060a6815305ca))) (q (q (w 0x18a42e786670b0d 0xa406980128b9f 0x11223eec4470892 0x1f862bb87df8a82) (w 0x15da3f1c0f70531 0x199433147e58ac2 0x3f408180128cc7 0x1fa62e784548fcf)) (q (w 0x1fae07483850895 0x1fb6138826f027d 0x1cd23f7c5970fc9 0xb342ae47f189f6) (w 0xb2c163870a8fe7 0xcdc1a082028feb 0xe0c0cf84cc866f 0x15842ce857a8fef)))) (q (q (q (w 0x1fee07084488ff3 0x1ff62d185970ec1 0x1ff43de85ad0ec5 0x1d8c27d87e48ffb) (w 0x15842bd47ff8ec2 0x200e18687f89003 0x1c62402c6ad0d5e 0x155a403c2cb059e)) (q (w 0xd142c848098b2e 0x1eec2ce875e9017 0xaa23fec7fd0f72 0x13ec262480d86a2) (w 0xafc39c480f8706 0xb4438448118e16 0x137a408c8110576 0x18ec31c4813837e))) (q (q (w 0x20561d084608c73 0x1a62334c5d30cd1 0x205e3fa8693058a 0x1cca40cc37f088d) (w 0x201e403870705ae 0x161a40dc3a308c5 0x166c400481d8652 0x3ee2ef80fa903f)) (q (w 0x80a2efc0e10d6d 0xdfc227482184a6 0x208e21884be86ff 0x4ba412c4fb0afd) (w 0xb44383482781c2 0x1cda3fac7f50e42 0x67c144482981c2 0x354136828a9057))))) (q (q (q (q (w 0x20be06a8012905b 0x15ea418c1990521 0x17342fd4833861a 0x10e422445fb83f2) (w 0xcf40de82ac906b 0x20e618c857a906f 0x177a41dc5650405 0xafc38f45df81b6)) (q (w 0xad4384483d8e0e 0x80a41ec83d0596 0x1dd4009483f8412 0x21061d184608eeb) (w 0x4a41cc5611071 0xc64145484384e2 0x211e0db82ac908b 0x80a422c2691089))) (q (q (w 0x9840fa43498692 0x19543294849833e 0x212e332863c8ca7 0x14d2426c4fb0a65) (w 0x17e40fc484f89f6 0x214624d84bc8bf3 0x6fc1d288430555 0x175c31384549087)) (q (w 0x1b6e36d801290a7 0x2156083810b0202 0x21543b487e70dbd 0x215613081f28fcf) (w 0x113a417c0e9105d 0xdfc1f44857804e 0x20bc1bfc4490876 0x216e1c1844a90b3)))) (q (q (q (w 0x4a1bfc37706fd 0xdfc42ec0df019e 0x1dc095437f86ee 0x21861c6844a90bf) (w 0x1122431c43908bd 0x162c2b6485d90ba 0x162e10081ff08d2 0x21823e0c1370f81)) (q (w 0x444009886581d2 0x112413e854a90cf 0x219c347427d8b16 0x9f4346845f02d2) (w 0xd6416c84390fba 0x10e442e427d8526 0x1a5415b86968b17 0xb0c167871e90bb))) (q (q (w 0x1544356485d90ba 0x21a61c4844690cf 0x4a435c329052d 0x12aa436c0d70196) (w 0x56c203886f88d6 0x1754317487182c6 0xdfa439c60d08b6 0x13221bfc047073a)) (q (w 0x15ac2a548758706 0x21e62d4855690ef 0x21a243dc69510ce 0x5dc347487d8872) (w 0x2206433869490ff 0x182c2e9862d08a5 0x174e194847f052e 0x18a2441c59f0aad)))))) (q (q (q (q (q (w 0x221633386298caa 0x174c35085a904f9 0x1a640e588830d5e 0xb2416682b710ba) (w 0x15742ab887b04ea 0x11c0d5838f06ee 0x189c229427d89ae 0x195430d45d78bae)) (q (w 0x189e2b0858c8c37 0x182633386550c11 0x21ee2c38655852e 0x80a443c0570cd9) (w 0x1862444c305062e 0xa32445c3b90bae 0x11fc229488d84d2 0x224609d846e911f))) (q (q (w 0x292282c5050989 0xc6c10148938106 0xba41aa4307860e 0x172a44ac16302ba) (w 0x9b405f45cb8b9a 0xd1c10882028b9b 0x9a43e2828d0516 0x226631d862c912f)) (q (w 0x9bc101489b8c16 0x1a5442e87c4913b 0xca443d489f8d2e 0x120c199887a9143) (w 0x14ec10785329147 0x8a40f181ca914b 0x22a62b48202914f 0x1872455c89b0535)))) (q (q (q (w 0xefc2f8861d8c76 0x17542f243bf83b6 0xdb418783368bcb 0x171400245f186de) (w 0x4e40af45c58b8e 0x22b621f88768b8f 0xaa22fdc5fb0c95 0xa2244ec1c5113a)) (q (w 0x17542f948af84d2 0x18362ea860c8be7 0x1812458c1bb0405 0x69445745d58baa) (w 0x64c1be84c88c0b 0x17de2fb81f89167 0x80a45ac2fd0405 0x1ef245bc3150606))) (q (q (w 0x224245cc59f0b52 0x1f245dc5670942 0x84414548bd803e 0x230603f8152917f) (w 0x19d2461c2b7115d 0x1f12462c05900aa 0x141c26348c7856e 0x232e077829c9193)) (q (w 0x23360c4817d0d75 0x16fe2e085bf0009 0xd922e0c3331195 0x19342f748cb867a) (w 0x18b433485828bdf 0x19a645584568c5b 0xa72454c4f71151 0x15842c748cf864e))))) (q (q (q (q (w 0x144419285fa91a3 0x89e2c18587044e 0x21622fdc0c10891 0x21660238377073a) (w 0x72c469c2b70ab9 0x235e1c684c891ab 0x152c21e88d98026 0x135c13c82810fbe)) (q (w 0x9e60238377105e 0x20bc146826d11b1 0x69c00948d986ee 0x9fc1bb854b087a) (w 0x11c26b827911b2 0x135c2cf856c89af 0x7fc43c82790ab2 0x21641bb83af07c2))) (q (q (w 0xc8213cc0470402 0x10e43ee855d0592 0x21e4023837704f2 0x4a13cc1ff03f6) (w 0x152421e828f0056 0x11c4178449089e 0x1fcc46a827906ee 0x16dc3b04279808e)) (q (w 0x15443a544d78aa2 0x9f40c484d68fbb 0x4dc0a744d790f2 0x23562a888b890b3) (w 0x2a246cc5510ec1 0xaf42ae48db84ba 0x23762a88761057b 0xf4246fc38d089d)))) (q (q (q (w 0x9c42a548e18706 0x4dc05f48e3887a 0x9c4472c0d3017f 0x62413e48e7887a) (w 0x135c2db872084fb 0x1cda13cc27904fa 0x9f639085d30b3e 0x1ada13cc2790aad)) (q (w 0x62439044d782fa 0x23ae161855c91d3 0x19942f648ed84f2 0x11c1bb858a8ccb) (w 0xb5c2ae458b84f2 0x14ea478c27911df 0x23c40e582290b52 0xebc1ff88ed09b2))) (q (q (w 0x23c602383770b16 0x155a479c43d0891 0x4ec0a748f59172 0x72c100837e91ef) (w 0x11c478855d05ae 0x15721bfc8ed04f2 0x1f0409548f185aa 0x1ba4344810702b6)) (q (w 0xddc43681770316 0xe3c2e98795008e 0x8c40c186cd0356 0x157416b81cb0466) (w 0x1d2c02388f10ec2 0x23b41bf82791172 0x152a1bfc5510aae 0xc7a176c2ef05da))))))) (q (q (q (q (q (q (w 0x1ec09942e585ca 0xa7c44d845685df 0xc7e167855c853f 0xb3c16a827d0e51) (w 0x4841c781ab10ba 0x9e62c5837f04f2 0xc8213ec3091169 0x9e42ae437f8422)) (q (w 0xadc2ac42798aae 0x1f0624a84b68b17 0x155c13c85b50f45 0x22d621c844a90db) (w 0x21b62ab859f10d9 0x22e6244832d0b0d 0x76a476c233013d 0x96419c48f980b2))) (q (q (w 0x2aa47dc36906de 0x16e42ad48fd812a 0x23fe2da85588b73 0x472480c4c109bd) (w 0x54a481c009000e 0x10e423049058102 0x164029867e920f 0xc343d9827c9213)) (q (w 0xbfc18782029217 0x11402382aa85ff 0x20be1bb882e921b 0x13723e7c7cf0779) (w 0xe4098490f8982 0x4cc00f828c9223 0x12243e4401f81ba 0x2456070828c9227)))) (q (q (q (w 0xcda48bc425097d 0x24661b4836f04b6 0x12f231fc64d0c7d 0x124425e464d883e) (w 0x122c25c44bd883e 0x18f6332863c9237 0xaa41148109039d 0xb8c1bf4665854e)) (q (w 0xa2a1bfc28d0516 0x96419b491d81c2 0x8ea48fc36906de 0x96c1014921812a) (w 0xda41b783350676 0x24960e282a69247 0x1154493c7cd0ca1 0x24ae09c82f09253))) (q (q (w 0x53a496c33f054d 0x10c488492f8272 0x13ac27387829223 0x24ce27d85789263) (w 0x137a41fc22b107d 0x38422549358076 0x24e629f858e926f 0xa3249dc5470511)) (q (w 0x10e449b493d8a8e 0x172e2e58004927f 0x9f24a0c0570781 0xcec13e4943849e) (w 0xa7a4a2c36f06da 0x2540b1429f8726 0xd5e1718356928f 0xa321a4c34f0691))))) (q (q (q (q (w 0x8c41554949834e 0xd5c4a5c2690f8a 0xe941e743578f8a 0x22fe45f828c929b) (w 0x184a4a7c49308bd 0xd243e246138c2a 0x254601181528c2b 0x11524a9c39309a9)) (q (w 0x221624488b9110a 0xa2c4a5889706ad 0xcfc3e2435784d2 0x255e454858e92ab) (w 0x256601c803f0145 0x13124adc33706d9 0x80a4aec4fd0702 0x23424afc3110602))) (q (q (w 0x136a4b0c95f045e 0xcf415649638982 0x259e082812c92cb 0x164c2c8851d1151) (w 0x1524261828c92d3 0x3843fd844f0fc2 0x9a4082880c92d7 0x25144a1892292db)) (q (w 0xc2412d836e9287 0x15dc29f84ca8613 0x9a4136811e928b 0x1f2e01287ca823f) (w 0x15b2476c03f11d9 0x13cc294456d89ee 0xece1bb83b28a53 0xeba1d8c3770761)))) (q (q (q (w 0xac44aa43af86ee 0x25b615a896c92ab 0x6ca0dac1910369 0xdcc1cd41b38322) (w 0xe661b983988737 0x1442289c4ef0a25 0x45441b451189de 0x25be16485b8906f)) (q (w 0x210a467c0f7119d 0xd8c4b0484386ee 0x225e4a5889686c7 0x122e4c5c90009) (w 0x176c05940058b86 0x7e62fa81f88167 0xf5a103c5fd040d 0x18841eb45c38c3e))) (q (q (w 0x17d631183d68bb7 0x178a1ebc62507ad 0x18ec05945e38c76 0x7e632e81f88167) (w 0x122e1c65d0b85 0x193c30b40058cbe 0x176e32385da8bfb 0x17d22e4c6350b91)) (q (w 0x183c2f545f58c6a 0x176630785d88bd7 0x4a1efc3df0025 0xdd4009437986f2) (w 0x183e37a801286eb 0x4a1b8c3710025 0xdec009437786ee 0xf6e1ed801286f7)))))) (q (q (q (q (q (w 0x4a1f2c3e50025 0x1d9400946178e1a 0x18863a880128c3f 0x4a311c7790025) (w 0x1da400946258efa 0x18ee39e80128c6b 0x4a323c76f0025 0x1db4009464f8d3a)) (q (w 0x197e39280128cbb 0x4a33ec67d0025 0x441f440138d7e 0x2e00583e88023) (w 0x20da007c00f07d1 0x227415643e98572 0xd861b083628d3b 0xd8e007800b06f1))) (q (q (w 0x1afe21e87d70a36 0x140435f849706c5 0x1f8421e843b09e2 0x443ba43638892) (w 0x1afe3d7800b001e 0x1bd608480ff06e9 0xa62386c3270fc5 0x1cf633587258c1a)) (q (w 0x1d4607b83331226 0x14f42b282570639 0x1d9627d857f0aee 0x131c13584ff0641) (w 0x67c49e8291051a 0x13f421585328ed3 0x123424b800e8edb 0x1de619987e28edf)))) (q (q (q (w 0x15a445f83210515 0x9b4146477d8a86 0xd2415447d7833e 0x1c9c1c9872c906f) (w 0x244e28a8534913b 0x258619683270e99 0x9a44b8c19d0519 0x25d624b864c92e7)) (q (w 0x1fec4bbc43d06e9 0x3fc32f4979889e 0x6fc26e497b8212 0xd841a1836c92fb) (w 0xcec1b6434392be 0xd0e1a1836886c3 0xa224bfc9590555 0x83c41d4981804e))) (q (q (w 0x1642107c57f0af6 0x934101483b8ac2 0x9ac495425984b2 0x6440c781d69307) (w 0x261e2f78656930b 0x22ba4c4c4a71075 0x127435f498b8562 0x263e2b2857a931b)) (q (w 0x20ea4c8c0970151 0x39c2244993868a 0x23a4cbc439132b 0xe8422e499987f2) (w 0x26760d884d49337 0x267e252849f0d7d 0x2c00780110c41 0x2c00786249343))))) (q (q (q (q (w 0x167441d49a38f6e 0x24404080a2934b 0x26a615882a8934f 0xa624c9c59d1325) (w 0x45c40d49ab81de 0x26b633185869037 0x1dd2420c1171081 0x16124d7c111022e)) (q (w 0xb7a110c2210446 0x88e148828f04d2 0x7e612281f90bfd 0xa2a122c32f052d) (w 0x24822ffc2690562 0x16643134921869a 0x26ce1a8883a9363 0x26d608d81130c45))) (q (q (w 0x26de36c84a70ec5 0x26e6186830b0d99 0x1ba24ddc30d0bfd 0x14ea4dec7bd094e) (w 0x1640ec49bf8a2a 0xac418688ae9383 0x1d2c2d887389387 0x1ddc2d8874e938b)) (q (w 0x27262818336938f 0x161a277c4ef0b05 0x16c43b14325864a 0x169c3de49cb8b32) (w 0x15524e5c9cb0ec2 0x7642f7c5ef0cae 0x14541d084da8caf 0x26a613489a8939b)))) (q (q (q (w 0x20524e7c02b06e9 0x3a431148158872 0x274e30e865893a3 0x275621c80e70899) (w 0x202a4d0c75d1341 0x202e3de86e9137a 0x2a24ebc0ef0535 0x20024ecc0970846)) (q (w 0x96c1b549db8b32 0x27762d3834512d2 0x277e2ca82a508c9 0x27261b589c90a79) (w 0x8fe11f82410bf1 0x88e07383190445 0x90628c81c509b9 0x11924f0c0d510b5))) (q (q (w 0x15942be44658872 0x2796303829893c7 0x96c127833912ad 0x39c2ff49578b4e) (w 0x158c2bd45ff8616 0x18f631e81d893cf 0x1afa4f4c1b103b1 0x18f426a49eb8ac6)) (q (w 0x27b6132836a8c7b 0x16c413284351391 0x266e21c899a9393 0x1afa4f7c50d0b05) (w 0xe841e749f18a2e 0x27d630487d293e7 0x15e24fbc59f0ab5 0x27e610188890a06)))))))) (q (q (q (q (q (q (q (w 0xa624fdc00f139d 0x183432049fd8652 0x27fe30682968c83 0x268e3db80111345) (w 0x80a500c4090b29 0x118212dc25b049e 0x3a40094a03875a 0x9440544a0581ce)) (q (w 0x282621c87ea940f 0x2792502c0d51409 0x8d40e54a0b8652 0xf3a506c4df09b6) (w 0x3542254a0f886a 0x26064c0828a9423 0x54a509c44106f1 0x14043f24a158106))) (q (q (w 0x94404a80a88fcb 0x14741a9858e942f 0x24961a689249433 0x286e07388b70515) (w 0x156a50ec5a90ab5 0xe3c22e4a1f8592 0x288e1c783ba9443 0x2b4048807f0c41)) (q (w 0x1ac3104a258156 0xe3c1dc4a2780be 0x28ae0db82a69453 0x1372516c4390a95) (w 0x1604436c4db10da 0x2ac00d808e945f 0x16ac2ad401b8152 0xcfe19f83429463)))) (q (q (q (w 0xc044af825b06c1 0x152449b43439246 0x255a491c01f0042 0xe449a49578a2a) (w 0xcfe2ce833e926b 0xd0a519c59d11a1 0x1a409943438b62 0x28de0328378946b)) (q (w 0x118422f84070761 0x17408181309473 0x1c3c27287149477 0x4b401b8132947b) (w 0x290649e84c8947f 0x1c1a521c0810159 0x6942634a458a9e 0x9e426e4a4789fe))) (q (q (w 0x1304263427989b6 0x35c03481289493 0x293626084c49497 0x9e2527c383089d) (w 0x10e42234a518982 0x295601180a294a7 0x20fa52bc383088d 0x8a40e74a59866a)) (q (w 0x296652c88ae94b7 0x2522302c3150c09 0x46c4834a5d81c6 0x29860c8829694bf) (w 0x1942531c0f308ad 0x13042a54a658c0e 0x111c014844894cf 0x11fc19485ce94d3))))) (q (q (q (q (w 0x147628e859294d7 0x1c8a536c54f0ee5 0x16bc3ec4a6f8a9e 0x298c493855494e3) (w 0x29ce21b84ba924f 0xa4253ac39d09b5 0x29e61658a77833e 0x173a2c6c5150b19)) (q (w 0x29ee1b9888f08fe 0xef253ec54d0eed 0x125c2c949d393a6 0x2c1b84a7f8a36) (w 0x28321b8c41f0022 0x6a2540c3a10982 0xc4c2bf4215842a 0xdc621583709507))) (q (q (w 0x2a160cf82c50521 0x164e28d84a90b25 0x2a1e32887cd14c5 0x141c2b083110af1) (w 0x2a2e21c8a689513 0x1182546c0df11bd 0x1f8a547c45f080e 0x1f8e22d862f0c1a)) (q (w 0x14da548c0750251 0x15443914a938a32 0xdc63b88370952b 0x2a5e2a8831f0e45) (w 0x1f8e19380f70fc5 0x26aa54cc5b50aad 0x10e422e4a9b8666 0x1174022845e953b)))) (q (q (q (w 0x155a550c439153f 0x13ec2634aa38b6e 0x2a9e0218460954b 0x1312554c5090351) (w 0xca453d4aab8706 0x2abe23f881c955b 0x22d2558c0e1089d 0x10e440c4ab38706)) (q (w 0x2ade06d8448956b 0x10e42a787fb0e45 0x2aee21c8ab69573 0x15ea55ec41b07a1) (w 0x2ae43b94abf8a82 0x2b0632885549573 0x2a7a561ca7d0ee5 0x125440d4ac58a82))) (q (q (w 0xeb40e08900958f 0x2b2e23584b89593 0x14f2566c30b029d 0x16bc53e4acf84c2) (w 0x3c1b84a7d897e 0x16bc27d85770ac6 0x10ac20f854d0eee 0x293a1b8c77114fa)) (q (w 0x159412d4a7d81c2 0x2b4e21e885a95a3 0xd7a56ac4c10991 0x159c2374ad78652) (w 0xe741e3446f891a 0x3dc4398778873b 0x111c2a085768ef3 0x156a439c3f307ea)))))) (q (q (q (q (q (w 0x155c3b94ad9859e 0xdc43b985b506e2 0x2b6e21c8a5686e3 0x1efa56ec84b09a9) (w 0x41c4314adf88fe 0x16a454b877695c3 0x6c42e94a978aae 0x2b9604180ac95c7)) (q (w 0xc644124ae7885e 0x16dc0c4874e95d3 0x1a6c1b8876b0aae 0xc345374a97952e) (w 0x1dcc3bb89c7104a 0x1dcc2a6874f152e 0x15343b94aeb952e 0x2bbe1c18a4c95db))) (q (q (w 0xdc43b5818915d5 0x2bc628f853495d7 0x1372579c0df10c1 0x2a5c5614af58396) (w 0x2bde54b8a6c9587 0x1d3c1b881830ed5 0x2bdc3918ac31006 0x2b0c18c89da9007)) (q (w 0x1af24edcaf70e46 0xda235ec9db1006 0xc8c163830d138e 0x1dec5568a7b0e9e) (w 0x1cec57b87230d7a 0x2b0c2b78aeb0d36 0x20d21b8c3710ed6 0x2a5c55c46bd81c2)))) (q (q (q (w 0xdc43b38aeb0d36 0x1cee21f845e86e3 0x13123b3c10d10c5 0x854262477b8a8a) (w 0x200e2a282158992 0xad41618a6d0e45 0x33c56949c786e2 0x424032813093b7)) (q (w 0x153c558872294db 0x29ec2ae877294f7 0x16bc41249c7938e 0x2a5e2cc857694f7) (w 0xf42556c56109f6 0x6fc1554ab180f6 0x2a5615a8a949573 0xdc454a855d15d9))) (q (q (w 0x22fc30a8356952b 0x1c8c13482b501c2 0xd641b887710a9e 0x29bc07089ba8e47) (w 0x2a543bb87230e9e 0xb0c50e472386e2 0xdc439187730e9f 0x1bd2391ca950eee)) (q (w 0x271c1b88723071a 0x67c066828c8e47 0x1dce03d81308ee3 0xaba3bbc2130351) (w 0xacc14549bb86a2 0xacc0cf888c938f 0xd2e1a58982911b 0x94410188a9116e))))) (q (q (q (q (w 0xeb4509498384ba 0x532509c46308be 0x9ac1444a6f8106 0x91c4104a95833e) (w 0x146412585349043 0x6a2561c57f060e 0x13141088ad38056 0x2bb618c86ba95d7)) (q (w 0xa1c0fa822903e1 0x13044094af79112 0x2bee0c4887e95f3 0x2bf618985b10afd) (w 0x278e101830713c5 0x2c00780110c9d 0xba409f4aff8d52 0x1064212800e85d3))) (q (q (w 0x2c0e07982989603 0x15dc10c82e30405 0x740f542e38af6 0x40c0954b05804e) (w 0x2c26174815c960f 0x1152284c5090995 0x15443814b0b88fe 0x2c3e33188b8961b)) (q (w 0x42407f801f0c1d 0x3543074b1184d2 0x254e0c889529627 0x27060c781911381) (w 0x1c024b8c0e912e1 0x1bfc1a14b158a9a 0x2c664b8860e962f 0x9a415581bd01aa)))) (q (q (q (w 0x740f84b1b8566 0x2214382419d833a 0x66452c83490de6 0x7c40f986d1050e) (w 0x46c01b81150df2 0x1bfc152819d0c1e 0x67605a80ed0566 0x67415380431631)) (q (w 0xacc1348b1b016a 0x183e2a68702833b 0x221252cc22b03d9 0x6744464b1981e2) (w 0xacc1348970833b 0x25c623e8454911b 0x1912487c1c5121d 0x283c33946458bfa))) (q (q (w 0x17bc4e04a0f871e 0x90c0248a0e8bdf 0x212c4c281d909aa 0x64432d86510be6) (w 0x203c38149c1831e 0x1bf4507c4c10a9a 0x13ac58dc6f709ce 0x234c380819d0dda)) (q (w 0x2c7e21b80aa963b 0x17cc0ec8049104d 0x234c38085550cb6 0x1bb458e818f0322) (w 0xad458882b5033a 0x2c462d7860e904f 0x1bec590c47f0b05 0x1c1428686510cc6))))))) (q (q (q (q (q (q (w 0x19cc21a85370a2a 0x63c0c881d900a6 0x196c2f98985047a 0x155437989c10dfa) (w 0x2c7434885ef0dee 0x67437688270e02 0x10d429e8b1111a6 0x17bc37b8985047a)) (q (w 0x209c34880530ce6 0x155432d85f303b2 0x1bb458e818f0322 0x27064698701033a) (w 0x27041588b170c1d 0x1c0a307c8d30e02 0x183c4e0c54d09f6 0x1c02307c8d30e02))) (q (q (w 0x1bf2588c8d31382 0x14dc28689f309a6 0x2c7411e8191086a 0x19cc30786f91622) (w 0x1a442f780530dee 0x26140ec8049104e 0x196c32885f31096 0x1c040c781910aaa)) (q (w 0x2c740ce86ed11a6 0x1bdc54086fc833b 0x183e37684eb09ce 0x67c413c4fb1491) (w 0x2a0627286fd13e7 0x1c1419184931075 0x2c460c8886b14c2 0x2bda58bc5490519)))) (q (q (q (w 0x1bdc49e893b00f6 0x1bfc27d8a81098e 0x16bc4b54af7833e 0x1b4424d84b892d7) (w 0x181c43588cf0e0a 0x12fa467c1910bda 0x26141218673086e 0x80a467c5af119e)) (q (w 0xa040d28519131e 0x130427d84c70a66 0x139c37b86fd0862 0x1bcc2d788cf09d6) (w 0xb2c16387010dda 0x1af437c896b059e 0x233e0ce86f10dfe 0x1be24b5c6071581))) (q (q (w 0x644588829b01e6 0x10c44b884b49623 0x226456d86f901e6 0x1a442d78b110c16) (w 0x12d60ce86f1119e 0x2a0654084eb0dd9 0x19442aa84b50dee 0x1a442d78b110c0e)) (q (w 0x12d60ce86f1119e 0x2c46419854114ad 0x2c7625a86f30b5e 0x17bc37682c51055) (w 0x2c7437b88330a86 0xc3446786910b5e 0x1bda25ac4b50de6 0x12d625a8a81163a))))) (q (q (q (q (w 0x1c042f7c5af0aad 0x69446444b5896a 0x261411e836a9057 0x233e2aa865b0be6) (w 0x1bdc2bc85411081 0x233c540860f09f6 0x1bcc18682c50dda 0x67437883230652)) (q (w 0x183e2ab87010df2 0x282442d881b1625 0x1bdc2c3847d0872 0x194433585551502) (w 0x183c53086070c1a 0x1c0437c819d0de2 0x228c368460f8aae 0x67437881910c1e))) (q (q (w 0x1bda307c4b50df6 0x206e2aa8a811566 0x298436883231311 0x15ea420c19113ae) (w 0x181c328881b0506 0x183c38285611082 0x1a440ce86f10df2 0x1aca307c5570e02)) (q (w 0x12d437d883902fa 0x2c2c38246b38d22 0xa6c30588990d66 0x644348860f01e6) (w 0x67437884b50df6 0x15545408b1a8c1f 0x206e30386510d67 0x16a41cc51511a1)))) (q (q (q (w 0x144c121864b0bb2 0x13541cb81d9130a 0x16e273895309a6 0x17cc42588390dfa) (w 0x1be4359865b0ca2 0xc9c38286d11312 0x206c530886b0646 0xb2c16386ed0de6)) (q (w 0x40c8860f0242 0x1c040fb818f0006 0xe5e0ce86f10aae 0xc000819100b5) (w 0x196c2f981f7031e 0x19ca000c6511096 0x14ca001c4350316 0x143437b80031382))) (q (q (w 0x212c0c884d312a6 0x43768af70ca2 0x262437c80f30d22 0x12d437d83270da2) (w 0xa6c1918705072e 0x155c380865b0c1a 0x60c8819d0de2 0x270437687f70ded)) (q (w 0xe2aa86b31502 0x1c0441986f30002 0x638285610aae 0x16e0018a6514c1) (w 0x1bc42ab87010002 0x283c37b4001833a 0x181c32885551502 0x1bf441c832314c2)))))) (q (q (q (q (q (w 0x155c38087050002 0x21aa000c19d0de2 0x2b441b3418f8322 0xc341cb86ff1066) (w 0x181c328800283ef 0x7dc191805a872f 0x155c380819d0de2 0x1bcc1cb818e80b7)) (q (w 0x674378800100b6 0x1c02000c5570e02 0x181c32885a90006 0x1bc4000819110d6) (w 0x2001c705033a 0x1664001405b8b62 0x6000805b0de6 0x1bcc54c81890df5))) (q (q (w 0xe16786910592 0x16e19486090b09 0x1572001c0030ab9 0x261c0ec418f8592) (w 0x67621e89e08323 0x7de16282fd1529 0x438180031629 0x137420483ae8003)) (q (w 0xe5e2a787008007 0x157225ac515145d 0x16b42ab44d38582 0x17661c7888e8a27) (w 0x3cc304ca6b1615 0x19ce16883688c1f 0x1122348c24911f9 0x100425f46b3957e)))) (q (q (q (w 0x1bb6137892a8da3 0xab4378c0ed08a9 0x16a458646f388fe 0x1bde2ab80010dde) (w 0xe5a37cc0490781 0x600086ef0dee 0x2a221cbc7230d35 0x166441c469b8b3a)) (q (w 0x1bde15989728ddf 0x1dc237dc5a512e9 0x15843be46fd8596 0x1c064e587fe8dff) (w 0xd8a381c2b11285 0x3844bc43638b4a 0x1bf613686fc8e0b 0x28f2391c01113f5))) (q (q (w 0x221c34f47719262 0x166c313477d9212 0x1ffe2d28a728fef 0xa6a40dc2c10ab1) (w 0xfdc2bf48338362 0x20e621984be87ef 0x48a2ebc5d70ca1 0xc5c2bf484181e6)) (q (w 0xe4c22b484b8a06 0x228e4178448910f 0x1eba467c0dd1469 0x12043cb492b8a9a) (w 0x11fc37544838906 0x1152241c4830dbe 0x122422a493181ee 0x15343d0494381ee))))) (q (q (q (q (w 0x25ce2a4844892a7 0x67c16380e1051a 0x19c40c086b092eb 0x5ac0ba866e92f3) (w 0x1b4425c497992f2 0x261621584ba8da3 0x261e19e82b90559 0x1f5a4c4c269138d)) (q (w 0x11c23149c181aa 0xec23149c78086 0x3dc14e49d7806e 0x25842e749e18666) (w 0x27ee2cd89b292c3 0x89a504c5450899 0x42df42278002 0x1600080048b7f))) (q (q (w 0x17122e5c0010b95 0x42e445c58002 0x17e600085f88b93 0x8fa2fbc0010bed) (w 0x40fc423f8002 0x17242f481b28003 0x176e2ed863283f3 0x29a2f4c4c112f9)) (q (w 0x140c1098537081e 0x2c007865c814f 0x1552319c79d0022 0x22c4270497d8ca6) (w 0x28be15a894a941f 0x11e62e1863108f1 0x170e50983b108c5 0x121c318c39108a5)))) (q (q (q (w 0x1600280fa9427 0x3ee0fd81ff0639 0x137a18ec2b3115d 0x252251ac1c1075a) (w 0x165206ec0dd056a 0x37c2274a3d8692 0x13dc2bc4385870a 0x13c45554a6189e2)) (q (w 0x153c3d74a6589ea 0x2a2601d83ae9503 0x136a555c54d0f65 0x13cc559c4dd008e) (w 0x153c3984abf89ea 0x4c405a813295a3 0x131c50f8ad295ef 0x13c40fe85b7098a))) (q (q (w 0xc342bc4a1f89ea 0x15342a787b30e62 0x2c363d784f109ee 0x16c45554b13943e) (w 0x287c3d78b13162b 0x2c4e5328784943f 0x2c6e27b84f10aed 0x1d1c0d883330539)) (q (w 0x3b4083810d0dca 0x2c8e0d881da963b 0x8043d9890b14c1 0x287e1308a1e94c3) (w 0x9a427a84f71459 0x2c962a887b2945b 0x1eca593c26915a1 0xe3c26d4b298afa))))))))) (q (q (q (q (q (q (q (q (w 0x131c56984c49657 0x13d427881fd15a7 0x2cbe06b8128965b 0xb603f838d0059) (w 0x1152265c38d0995 0x10dc2994b3181ea 0x13cc13c879d0b6a 0x2aaa599c4f509e2)) (q (w 0x2cd621b85330b5e 0x2ccc3d784f109e6 0x287c10081fd04ce 0x1b960bb86e4966f) (w 0x14cc59cc5991555 0x13cc26d4b3b886a 0x2dc1bb4b3d89ea 0x29ac22c40298052))) (q (q (w 0x6ac26e40b788fe 0x1e7427a84f30ba6 0x2cf41c7875d166e 0x174e50f87470f6e) (w 0x174c3c883ad15e9 0x2cf427a820109e6 0x4c415a8b2c8ba7 0x12402c86a9021a)) (q (w 0x155432d85f303b6 0x8f41d0878509d6 0x99c59987af0e2e 0x2cf450f820103fa) (w 0x13d42e984dd0356 0xa840af4a6b89e6 0xf4442f81310052 0x1aa2014c077020a)))) (q (q (q (w 0x10d43ae80290312 0x80450f81fd04ce 0x29ac25583af0dca 0x13cc2e984dd157e) (w 0x1e7427a83e707c6 0x2cf450f875d166e 0x114459d83ae8053 0x2ccc3d784f107c6)) (q (w 0xdda150c4f3157e 0xf9e09580d70196 0x4341f381830d91 0x76c02480590d52) (w 0x13ac2aa865b0be6 0xa843c883a10f0a 0x137455f81ab0396 0x2cdc3ce8b3d0052))) (q (q (w 0x13d42798b330f5e 0x99c38b875d047a 0xa61008a1f03fa 0xa8613482b51229) (w 0x13d4278819f098d 0x174e4ff865a8957 0x1b262a784ab0e61 0xbe45944a6b8052)) (q (w 0xbe617984f109ee 0x1ebc26e81e30ab9 0xa427a84f314d6 0x13dc24985948053) (w 0x79c2ae41e389e6 0x1ebc27a84f1098e 0x1f343df41e78d92 0x29ae21c87908d93))))) (q (q (q (q (w 0x16d455fc1890f39 0x1dc1e74af58aae 0xb3c57a86a89653 0x287c3ae8b2d0aba) (w 0x1cc42d48b2495eb 0x2bd60f38af4964b 0x1834599c1b110d5 0x2cd43ce4b378cb6)) (q (w 0x7f413384f109e6 0x2bd43d781e70402 0xbe43984b35943e 0xaba59dc26905f3) (w 0x1d72593c323164e 0xbe259dca1f1676 0xd7c59d82ab056a 0x6243548b1d164e))) (q (q (w 0x196c306823d0c26 0x1c5c2738b350aaa 0x1d7457a87af03ce 0xbe601487a5143e) (w 0x183417c8b330e8d 0x1c5c27385550cb6 0x1ebc0f380290f4a 0xbe650f875d15ea)) (q (w 0x1f3417c8adf0f21 0x29943c285550ca2 0x2bd43d784e7166a 0x79c38b80290f4a) (w 0x1d741a886e485f3 0x2ce42c74adf943e 0x1edc27984f715be 0x1694299458f85f2)))) (q (q (q (w 0x2b7e27884f3086e 0x2bd63a38323052d 0x1efc3c884a70dc9 0x1f3457a859508fa) (w 0x196c32881b10c1a 0x13dc2c785550e8e 0x1e9438b84e709e6 0x1edc56f879d0052)) (q (w 0x7f40f3826705f2 0x2c4c50f875d0402 0x7f444187ae83fb 0x156a0fec2f90f6e) (w 0x1640ee42f98586 0x153c51687308ab7 0x165659b85548b1f 0x742372c047154d))) (q (q (w 0x78c4a789c7054a 0x7f401482010926 0x43457d41e38872 0xec44ef8461094e) (w 0x13cc27b86e503a2 0x287c3ae83e30402 0x1e7421c802903fa 0x2b74328410d83c6)) (q (w 0x13940fe81ab0aaa 0x6ac56e41e38726 0x1e941c984e503fa 0x4343c88ac10052) (w 0xa43d2878509ca 0x1e940f18784821b 0x21ac3a341e38052 0x287c3ae81fd0356)))))) (q (q (q (q (q (w 0x15542c7865b0c1a 0xa43d2878509ca 0x78c3c8810d0f6e 0x15743d7410d94ca) (w 0xadc59241e3821a 0x73408687af03c6 0xa40fe820103ce 0x4342ab87ae8053)) (q (w 0x13c426340298052 0x1544398410d89ea 0x16b43d982c9039b 0x2cb20f1c55d0aae) (w 0x79e2ae82d7059e 0x3cc194873d0b11 0x134443d41fd88fe 0xca40fe847f016e))) (q (q (w 0x152c53580b781e6 0x13dc15b827b0e8e 0x79c35481e30eba 0x13cc13c87a50aba) (w 0x43427a88830f6e 0x43643c87b3039a 0x155c08685b50f39 0x199c31487be821b)) (q (w 0x73a0e6c47f1642 0x1041d841e39222 0x7f60868a8083cf 0x8063ae810d1619) (w 0x1c5a13dc10d1255 0x2c543ae42a58956 0x806100810d0f5e 0xf8e1c9848508a5)))) (q (q (q (w 0x10f4138810f11c9 0x8042d78abe8957 0x2c6c13d87b30d52 0xf02100c27b0f66) (w 0x7f4398458f80b2 0x1aa615987c483fb 0x1c5e08c849510c5 0xeba398c9ad0ca1)) (q (w 0x24a42aa4747808a 0x1cc6398855490f7 0x15343d985af1635 0x2a0a472c10d0f5e) (w 0x39446f49118b66 0x1e76472879c9253 0x4343d784eb0549 0x10d40c58684854b))) (q (q (w 0x13c427985370f3a 0x136c3d240298052 0x13cc44787bf071e 0x1e743db847f09ea) (w 0x194401487850f9a 0xa608687af0aaa 0x9ec3d985b114c1 0x1ebc56880290eba)) (q (w 0x1bc5974029821a 0x13c427b8a9684f7 0x4343d78aab0052 0x16fc2ee80c88053) (w 0x1e4435e82008193 0x4343d78ad10052 0x1e1415281fc8053 0x27ea014c02914ca))))) (q (q (q (q (w 0x8cc0e7410d8936 0x26ec1a88163007e 0x1b3c4dd86b083fb 0x126c0fe42018d72) (w 0x102c04883b283fb 0x1ffa152c3cb0156 0xc3457644f18936 0x13d62d78ae889e7)) (q (w 0x1d2c37482b112c9 0x1b644d9876289ef 0xc6440f45bf8e72 0xc642b086ce8bbb) (w 0xa72342c8250fb2 0x25a214ec58509a2 0x1ab2187c9dd061e 0x1a8c357868d0bba))) (q (q (w 0x10c41e345dd8d2a 0x1e1603286228ebb 0x36606c82b51089 0x1ce23c8c2b50555) (w 0x1e763b086bb01b2 0x137a3d2c8050d29 0xcec10147af8392 0x1ece01482a9066a)) (q (w 0x5e00a801703b9 0x1ede35682b50e95 0x9da402c2690f21 0x258a0cac19505ee) (w 0xc4c39c42f78a2a 0x13ec266481f8d72 0xf5c2f581b4908b 0x73a1c8c3910726)))) (q (q (q (w 0x16c43ab48e5807e 0x8c3bb492b8b5e 0x2ce07a80b28eef 0x253e260851509b9) (w 0x1361ca804d0779 0x1d0c3ab89c30e55 0x16bc39549658f42 0x26b6084862292d3)) (q (w 0x1fda4d9c53f0989 0x3d414c49c38a46 0x1cdc4a7872c938f 0x277e28381a893bb) (w 0x27ee39687f11499 0x80a19cc0290671 0xa419b42038052 0x1a76014869c866f))) (q (q (w 0x17c244bc029112d 0xa418345f18052 0x22de01488b6860f 0xbfa13ec02904f9) (w 0xa448c42ff8052 0x1c0e01487029233 0xd2241fc029107d 0xa448f43498052)) (q (w 0x256e014895a923f 0x22224afc02912bd 0xa41ab48898052 0x1856014861486af) (w 0x2a41bc029106d 0xa447d400b8052 0x83e014820e91f7 0x3a12cc02904b1))))))) (q (q (q (q (q (q (w 0xa4008400f8052 0x1dbe014876e8023 0x27e24e4c0291391 0xa450d49f98052) (w 0x96e014825a9437 0xd0a4abc02912ad 0xa419f43438052 0xb8e01482e2867f)) (q (w 0x2b0a410c0291041 0xa44c14a1f8052 0x28b60148b009307 0x1c8a4f1c02913c5) (w 0xa451e47238052 0x283e0148a0e947b 0x1cda014c0291161 0x22c636a87211326))) (q (q (w 0x2c61cb80b10009 0x264e15882c70d2d 0x1c0a530c0fd0c45 0x8f41b247038b76) (w 0x29ae005865e94cb 0x1b3a540c1150559 0x2a5e35c86b112da 0x1d0c13482b50515)) (q (w 0x2aae28c8920954f 0x188a55fc1c504a2 0x28b40058ac18022 0x29aa20cc4250832) (w 0x131a212c011001e 0x29ae0cd8a2d89fe 0x1332561c0ed0259 0xd92568c19b09fe)))) (q (q (q (w 0x185a56fc3371042 0xdb2576c00b0022 0xcd44104af59042 0xd82580c36f06d2) (w 0x2c04180895f1042 0x14761a9851c86c3 0x40c04d8b0902c5 0x2c0078ac08137)) (q (w 0x2c060c2866e9583 0x20c2515c3491455 0x20c61a78349116e 0x80a3c8c1bd0f21) (w 0x80a12bc24b04ae 0x54c0a780810272 0x67c18e4b09860e 0xd341a38202961b))) (q (q (w 0x29de18c8a769627 0x1c2435a80d90e0d 0x440078012962b 0x67c5204b1b8016) (w 0x344071864e9483 0x9a43c84b1d8d1a 0x9c6138865e8f23 0x2bb24d6c9ad0e95)) (q (w 0xcd41014aed801e 0x2c861348ab8866b 0x2c96183892f0405 0x204e55c85471025) (w 0x53c56fc13915bd 0x2a02593c36504a6 0x1240f54a81837a 0x18c0818128965b))))) (q (q (q (q (w 0xdbc1298336965f 0xcec19a42538ce6 0x19ce3f88534866b 0x2cce08781150cb9) (w 0x2a04423810f0c9d 0x262445f88891626 0x1a3c13486ad0dee 0xc740cc8b128def)) (q (w 0x1264212431d9112 0x16bc3264b35891e 0x2c4c2e38202966f 0x16ec2d787608b8f) (w 0xe4c3e784529673 0x1f6427d89b28f9f 0x210e42188129367 0x1dd259dc25b06d5))) (q (q (w 0x137a59ec115021e 0x1ecc1ab40038006 0x7ca3d9c269117e 0x66c46441f39512) (w 0x2cfe28c84dc8337 0xd2e10188a90695 0x1afa2e8c5d114c5 0x126459b4b418932)) (q (w 0x2d0e0c38686966f 0x269a5a2c0390ee9 0x141c10149a780be 0x24ec4648202968f) (w 0x7d41148889152a 0x3f431d41f183e2 0x1bc03186229193 0x2d2602381d0952b)))) (q (q (q (w 0x2d2e2c2850d09b9 0x80a0f8c19f03e1 0xa2c148826b0332 0x269e12a89a6969b) (w 0x1f5e52087d706e9 0x290635b83130e41 0x28a25a7c4e10f4d 0x18c1bd4a298822)) (q (w 0x1bf40f88aa500de 0x14843fb46fd833e 0x123424b86be96a3 0x80c0148b3e96a7) (w 0x102412b81f296ab 0x2ae4409826f0faa 0x40c53041f3837e 0x204e28684e08fab))) (q (q (w 0x29860d083870999 0x232255cc1370ee9 0x24341bb48c98206 0x43c08a8622921b) (w 0x2c9c0ab814e96af 0x2c9e20f86be82af 0x12fa5acc34d055d 0x42430f4b5b8856)) (q (w 0x4ec0a64b5d81fe 0x204e1c7881296bf 0x1afa465c25f1195 0xebc2714b618806) (w 0x148c1a988d096c7 0xc0419b8af491a3 0x27aa129c2530622 0x27ae59b8a710856)))))) (q (q (q (q (q (w 0x2bd6538853f1549 0x29c429e856504ad 0x83a4f5c4fb13d6 0x2cfc1014b65848e) (w 0x2c4c157854704de 0x107c215872296cf 0x2bd43b289b30ac6 0xae41b0476594e2)) (q (w 0xa9603c82a486c3 0x83a455c8ab08a9 0xe3c334422b8456 0x2bd626e84db0356) (w 0x1494206840f1129 0x225620b8940881f 0x2d9a4a0c69b0671 0x1e43484b69838a))) (q (q (w 0xd9c281833680f3 0x257c3fc45798af2 0xce4348ca330a46 0x8a4270469b8d36) (w 0x13144ef84c88ff3 0x2dae07b86e693bf 0x2db61c381a70991 0x14f25b7c04309bd)) (q (w 0x96c1c087230836 0x14fc26384c50ac6 0x2dc627d8933131e 0x213a519c5231465) (w 0x2dce130895f0a32 0x2dd61c381a115a9 0x1fb25bbcb710db9 0x1fb60b1815b091e)))) (q (q (q (w 0x257c18883391465 0x28ce19b8b3a8673 0x44005800f0c3d 0x2d965b2836a9677) (w 0x26825bcc98f04b5 0x24cc29a85630a2e 0x1314108820907ee 0x13ec26084c715a6)) (q (w 0x8460e984e70eb2 0x14ca1fbc3810a09 0x80c4d085190836 0x13ec499898f0ac6) (w 0x14d41e187f88a0b 0x141444485190a66 0x130441584c50702 0x13ac27387530eb2))) (q (q (w 0x2d1c2bf450589f6 0x15ec29f85650482 0x1fe612888fc8a67 0x13845b38115075d) (w 0x23f618381c5166e 0x15f44f1853f0481 0x29d628b8a749267 0x2cfc5b3c2290a69)) (q (w 0x1bb6376820296f7 0x1b125b3c23516cd 0x8242634b7d82f6 0x158c2be4b7f95a6) (w 0x204e0d588129703 0x23f2571c39315c5 0x23f6183831b0a32 0x259a34ecb130d39))))) (q (q (q (q (w 0x15945a34b838586 0x141c58986ec968f 0x14fc56946ed8afa 0x245c59a45778aee) (w 0x23441834b358972 0x2d1c2bf4b858af6 0x2d625a3c3070af6 0x35c4604b59838a)) (q (w 0x230602e877481af 0x27404c823916c5 0x27601289988133 0x2c8206ec26901b9) (w 0x41446442398566 0x26662738b229193 0x27ea002c3970009 0xb1442449fb8ade))) (q (q (w 0xd2e45b834a9093 0x1bf2129c2d104a5 0x3404d46fd8596 0x1bde15986f68137) (w 0x103a418c2b31061 0x8cc04c440f8a42 0x29e12e80a68133 0xd82187c345061d)) (q (w 0x141410845218b3a 0x258614989608a0b 0x89a1c8c3950721 0x25cc145422789de) (w 0xcfa4b9c31901ce 0xf8404d433f8576 0x29e21180a68137 0x2582187c5a7061d)))) (q (q (q (w 0xdcc1c849618b02 0x1bb618386ec8723 0x20ee41d89c305c5 0x187a4e1c0591081) (w 0x136a590c06900ba 0x67c5524b2387fe 0x2e262a182ae970f 0x1d1a5a0c48f1681)) (q (w 0x2be40f987478812 0x251c2e341f38bd2 0x191428845c79626 0xa5c32084d48c8b) (w 0x190609d815e89ab 0x251e0c181890d19 0x12ea14fc1b1053d 0x27fc31744bb9682))) (q (q (w 0x27fe21086be8c5f 0x162203cc43500f1 0x22245a64b8b8652 0x1c4c2738798971b) (w 0x174c4098588971f 0x198c3e6847f111e 0x123c25c45d38ca2 0x2e4619485d29027)) (q (w 0x2922154c5470551 0xdda575c4c115d6 0xc8c2c44b93874a 0x13842a3850d055e) (w 0x11541c780ed09be 0x11fc3e68663111e 0x11540188004972b 0x1f3423f8b91111e)))))))) (q (q (q (q (q (q (q (w 0x77c48940058ca2 0x13ec5248599129e 0x1bd442181f283bf 0x13ec50f4843857e) (w 0x263c10149138b5e 0x4436d498f9112 0x44005837a943f 0x29641534b97801e)) (q (w 0x13342ba898f036e 0xc5c1598269033e 0x2afc5a34a59961a 0x2afe37086810d8a) (w 0x197a05fc43d017d 0x2e125ccc115021e 0x293a5cdc5610b2e 0xe0c43a89df004e))) (q (q (w 0x203e260880e973b 0x29ea5cfc4c11739 0x12da5d0c4fb15d6 0x2e843cf4ba38842) (w 0x1c625d2c8790312 0x21e43554ba790f2 0x23ca5d2cba51753 0x12044584bab81a6)) (q (w 0x14ea458c47d08fe 0xe244f84bad8a32 0x13145bf85350fb6 0x25424f8c4c109f6) (w 0xe0c43a89df004e 0x215c46b49518982 0x16c44f849df871a 0x27c643c8ba50ebe)))) (q (q (q (w 0x12e25d2c5b31045 0x16cc37389171682 0x83a48bc75f0f3e 0x24825d7c36b049a) (w 0x10cc34349ef93de 0x16cc48b84bf02da 0x1c7a48bc75f0f3e 0x153c3904bb18a9e)) (q (w 0x27ec1c187269767 0x2da44af4bb58a9e 0x1d8a5b4c5330622 0x714468834d0de6) (w 0x155432887cd168e 0xb8410886d9119a 0x8460b881890aa6 0x1bce4af81c51555))) (q (q (w 0xdaa468c313175d 0x2aae1898b47049e 0x19bc5d782650de5 0x1b52379c33d1556) (w 0x5c410886f30a9e 0x2342108c17d030e 0x1b4c33a86b5067a 0x5c40c482110e16)) (q (w 0x247a108c17d030e 0xb7436b8679103e 0x61c0be82110e72 0x27c42a9818902e2) (w 0xc1c281857c8423 0x11fc4e546f38d3a 0x247e2a7873691a3 0x2ed2555c1891765))))) (q (q (q (q (w 0x2aaa5dac55509d6 0x8464f882110b62 0x1a52555c8b108a9 0x27c41088bb78a9e) (w 0x16bc2cc87a28423 0x2eee2a789f09773 0x1bb25dacbb51489 0x197c0e482ab0a86)) (q (w 0xc6c040815301ca 0x19dc35b81fb11ce 0x1b540c2817b0d3a 0x3b40788bbb0e42) (w 0x2ef64f8855305c2 0x2efe03f80e502a5 0x19dc2198971096d 0x14c5dd872b0e4e))) (q (q (w 0x8445de812300b2 0x19443e6865b0bca 0x291426789f1176a 0x10ce4f88bb113e2) (w 0x12644b8c09702c5 0x2ef626088749777 0x25c0b184010155 0x83c0e28b889783)) (q (w 0x1caa107c36b0af6 0x27c41088b898a9e 0x1fb459a80988423 0xc4c4af8b590a8e) (w 0x3c436a833d041e 0x2662d9845101da 0x14c39388390ced 0x153c04c812300b2)))) (q (q (q (w 0x196c2f28a450b66 0x27c410884cf176a 0x8ac1b740998866 0x2645d8420f86d2) (w 0x2664f88bb713e2 0x1d7a108cb0b0f75 0x264269822b8312 0xda4269879e86d3)) (q (w 0x21e43a443698132 0x16ac40d436986d2 0x208c47e87648867 0x5bc37384510a66) (w 0x10ce2d784330ebe 0xda421985ef0e91 0x16b440d43698132 0x844e781ea8867))) (q (q (w 0x9bc4108b050896 0xa9c0878b3d0a92 0xae41f4833d130e 0x5c4373426f837e) (w 0x10cc3cf826f0b57 0xae45d281f284df 0x1562137c45104de 0x1d24219c2d30b5a)) (q (w 0x9be04c836904de 0x153c1b4c1890e55 0x68446b47ed9766 0x1fb4137481b8982) (w 0x5ec47e86b68fdb 0x11442d785331046 0x5bc36a45338a9e 0x2eb2299c54f0a66)))))) (q (q (q (q (q (w 0x16bc5a38263086e 0x9bc2998bb29073 0xbec2fc45338fda 0x1f3458542f585ea) (w 0xd862d9836085f7 0xe3c286862d111d 0x22c439b8af90bd2 0xd841ac854f0e56)) (q (w 0xa9c022827086c3 0x66c40d8335055a 0xae40df84c115f2 0x14cc290836084e3) (w 0x20ea1b0c26f0132 0x14862b0859b0936 0x9be13783611761 0x134c3554361976e))) (q (q (w 0x264137869706c2 0x1adc41c86768133 0x624395817b030a 0x1b52137c54f0e42) (w 0x6240b7872b0a42 0x134e555872a86c3 0x1464391895f13cd 0x16c413086730a2e)) (q (w 0x27ec2608aa50712 0x153c299c4cf0ade 0x16cc59a426f84de 0x1f344a186d509a6) (w 0x134e1ac80f30ca2 0x1cda2cdc0d30cbd 0xd8607983611416 0x153c39084d30e4d)))) (q (q (q (w 0x167419c88fa89a7 0xd8439084d30e6e 0x1c1c4e180530cee 0x19442f288410a9e) (w 0x9bc16e8bb50cb6 0x26414984cf0aa6 0xce6069885884df 0x70459280d30ee9)) (q (w 0x66c40d84e10376 0x115c286838f0982 0x1b2c37385ef0b0a 0x183444c866b0bde) (w 0x5bc0bd83290c16 0x264079826f13fa 0x115e2f7875e86c3 0x2bd21b0c26f06c2))) (q (q (w 0x19ac2c2850d0982 0x3cc4fe83290c1a 0x1676079885289a7 0xc022804110e1) (w 0x6ac26089010646 0x1b6422a88ab0b9e 0x134c3ab847f02e2 0xed4079858108a2)) (q (w 0x1eea001c09906c2 0x17bc1b0c6e70a42 0x1e8a290c45702de 0x1b143cf86e11736) (w 0x14840b7817b0312 0x17e613780030bd3 0x23340b88b850db1 0x1ff43ab87630ac2))))) (q (q (q (q (w 0x15bc00185210bf2 0x134c04c400384de 0x1e7a269c26f0bd2 0x2e4c48045218312) (w 0x17a645581ab16ea 0x17a22fcc47f0b39 0x1ff423f88cd1756 0x115c3a987570aae)) (q (w 0x15bc00184d30ebe 0xe04c826f01e6 0x86c28589ff0159 0x15fc2bd83370ac6) (w 0x7ba10dc5b3175e 0xc0413b80290326 0x161a22bc2f30622 0x1224269c60d0cd6))) (q (q (w 0x86c19186e71606 0x2ca10dc5b3175e 0x2540fc8161026a 0x1b9c14d847d066e) (w 0x180c0b386070b3a 0x115c365821f0c02 0x86c189831112be 0xdc4267868704be)) (q (w 0x48c02481d30526 0xb4c2ac40b381e6 0x13c02a80b2826b 0x4d407981230096) (w 0x27ac373404b8b66 0x12c2f087cd1286 0x1e1a025c5b3026a 0x16cc09a804b122e)))) (q (q (q (w 0x2d92025c359095e 0x1dd44d383370b62 0x1b9c1898bbf0672 0x61c0b886cb0d0e) (w 0x12e025879f02fa 0x10cc025869b0f75 0xe04c826f0006 0x10cc2f783690e41)) (q (w 0xe13780030e66 0x178c4e18b9f0f0d 0xd82025c7190c16 0x3cc02589fd0e1a) (w 0xb642ae875f0a42 0x9bc00180990526 0xdb4180825a809f 0x12c5818323041e))) (q (q (w 0x1a443dd404b8b66 0x1f3458183231616 0x2ce07985e10c0e 0x1e1c365831312a1) (w 0x1e7c05989c302fa 0xa4c38c82dd0096 0x13c04c800304de 0xc289804e8007)) (q (w 0x12e2698b028007 0x1aba027c2fb0bc1 0xcc22c4099955e 0x1aaa019c0f90536) (w 0x86e34a80b38a9e 0x176448040038006 0x21ac0d586670c52 0x9be557866b0c1a))))))) (q (q (q (q (q (q (w 0x2d2a001c8790005 0x3c1d7429b8a7e 0xe2426f84dd0812 0x15942b1844d0052) (w 0x1122014c4c10a82 0xbee5a382410a8a 0xa21b0c54f0f3d 0x1b2a014c54114ae)) (q (w 0x31448984578a9e 0xdd222cc3610006 0xe341c4800f0022 0x142e0b786e689a7) (w 0x2d8a290c3790899 0x1a7459b8547022a 0x14640e281fb124a 0x1d7c5a388230a16))) (q (q (w 0x115c228854f0e92 0x115e00180c505c2 0x1d5c58c8185157d 0x31422c84570e86) (w 0x153c11544578006 0xdcc229445788ae 0xc1c295857c86e7 0x15042a28b3f09ba)) (q (w 0x6fc2a786cb0892 0x17662a7874888b3 0x116606280c108b2 0xc1c59e802502a5) (w 0x152428589250de6 0x1d7c22784490a82 0x314060854f0d96 0x115c22c82e10bb2)))) (q (q (q (w 0x141c01440258006 0x1aca170c9110af6 0x3042a786cb0626 0x16c40128003018a) (w 0x1d945d04025804a 0x1c7c00180c105f6 0x943908369004a 0xbec0c4896885f7)) (q (w 0x2e8217dc0250e42 0x2da436a430784e2 0x16c422a80ed01e2 0xc1c39583591162) (w 0x9c45da86510f9a 0x94399871f05f6 0x10ec4484025899e 0x3cc58540f18ac6))) (q (q (w 0x1e7c4898ba084e3 0x27f4305889904e2 0x3142a786cb0ebe 0x282c32842fb81e6) (w 0x1cac0148a70860f 0x66c305889904e2 0x3cc22882990982 0xc1c5da40298652)) (q (w 0xbec39987210052 0x3cc00180c1099e 0x16cc1704029804a 0x173c10842718626) (w 0x84623f80f30b02 0xbc3ba8bbf1685 0x1b9c19c88ab03f2 0x3cc10883310666))))) (q (q (q (q (w 0x1e7c23f829306e2 0x133c22881d304e2 0x16cc10741f98626 0x93458442718626) (w 0x1b9c0c3868706ca 0xc4c10883230666 0x7e416e82710f3e 0xa4c060854f0d96)) (q (w 0x31c06280250052 0x19da061c0030186 0xc044ad825902f2 0x9c435b820f0622) (w 0x3cc55540c78b66 0x1caa0fcc7cd06b2 0x250c36a81f9018e 0xb745da86510f9a))) (q (q (w 0xa406187330a66 0x21e426780250526 0x113c21d84d2804b 0x153c3dd40298892) (w 0x8ea061caad004a 0x6ec124809506a6 0x30a063cb090a46 0x286417140c390f2)) (q (w 0x7e62b085990dde 0x1cda107c54507ed 0x7e6061802503f2 0x1cdc00180c106c5) (w 0x1caa001c0c3004a 0x7e436a800302e2 0xe5c06440038186 0xc10d4015802a)))) (q (q (q (w 0x2c60588454804b 0x292012c8790049 0x3dc3f440c38122 0x258422a40c98666) (w 0x2cba0fcc48901ee 0xd84395421185a2 0xde41ba84468437 0x3c00580110477)) (q (w 0x1b443ed842b0493 0x28ca12cc5af097e 0x15ec2bf85650a06 0xb7612c836084e3) (w 0x21e416e82590e55 0xb8621d844885bb 0xdb41b7823112bd 0xe0c3bd885a85f7))) (q (q (w 0xb3c390430789f6 0x10ec223433185aa 0xd4e20085388667 0xd86168807b10a9) (w 0x2baa1b1c47f0191 0x105c3c1436989f6 0x21bc0b1436d8d06 0xfde04a8bc102b6)) (q (w 0x10ae13082c506cd 0x1cdc574816b0d9d 0x80c250851c88af 0xc341888301084a) (w 0x1f9440083450b26 0xb140cc82888603 0x12fe186882488b3 0x150c22c450b8e6e)))))) (q (q (q (q (q (w 0xb142158579066e 0x142a215c30d04c2 0x181c38643018602 0x1a1c02a878688b3) (w 0x140c105853880ab 0x3dc079868e8a17 0xd8e1b186e28a3b 0x1f644d9856309a5)) (q (w 0x3cc02789c28a47 0xe4c0d88668809f 0x15e6246858c8a67 0x90c29c84230d01) (w 0x2bc4101457b847a 0x14fc2b2819b04ae 0x12243bc456589f6 0x15962b285228b9f))) (q (q (w 0x17660d883930ba1 0x14940e383ab09c5 0x1496186891e89c7 0x257a2f0c0b501d5) (w 0x125c5a845e3836e 0x180e425898e8bd3 0x9c22ecc4e90bb1 0x115c37542718626)) (q (w 0x5f435243018602 0x5f435c44578d8e 0x19ce02e865e8c5b 0x1124095843d146d) (w 0x3f41ba4691870a 0xe14348844f0206 0xff432283988d37 0xa5c44784d1044a)))) (q (q (q (w 0x2c2c19480f90b12 0x36c34d422588fe 0x5e00b80b0852f 0x181c3e686630449) (w 0x20941868a448733 0x149441243fd8e16 0x13462b78701155a 0x13ec18683110aed)) (q (w 0x108c2694525904a 0x384128844d0a72 0x23340c086990cf6 0x1c84574860309e6) (w 0x160c286854f0a4a 0x1f6441285410ac6 0x198c268847f09f6 0x6a268c5550ca2))) (q (q (w 0x141200dc0a9042e 0xff61fe84d10a4a 0x19c433688c902c5 0x100620284010846) (w 0x10164a282870899 0x2ab439b81830d09 0x14160c186b489a3 0x60c34a8ab70d6d)) (q (w 0x153c3ec85410312 0x232451786028a4b 0x60c35c86b10d1a 0x198c45c881d0312) (w 0x15de23f85550ca2 0x1dc4301851716f5 0xe0c1c684d30aee 0x13442928ae9080a))))) (q (q (q (q (w 0x14fc2a085630a9e 0xff427d87d9104a 0x154c25f821a87fb 0x944101421b87fa) (w 0x100450b8680897f 0xd7c0bf817b0646 0x22e4370857b15ae 0x196c32886130cc6)) (q (w 0x1e0428f84eb0aaa 0x2741c1838d09a6 0x212c44484050d8a 0x158c2a7872b15d2) (w 0x1c4c27d87d90a82 0x2ab43d1821b0eae 0x86e41282f307fa 0x104433d89910db1))) (q (q (w 0xff6259818102d6 0x134634681810cd9 0xcca292c4f31481 0x29b436d45778706) (w 0x1a3c4ed83850576 0x217a15dc6d70dba 0x1eca2bdc7530de2 0x162607082b5020a)) (q (w 0x2aa303c0e1154d 0x20c02e800f0846 0x54c19c813b0c2e 0x35e06d814f01ae) (w 0x1a4223dc5db08f5 0x51413b45db8de2 0x1740944145828e 0x183401985ca828f)))) (q (q (q (w 0x1f3459883730cb6 0x1fc33940338ca2 0x94450b88e707ee 0x1c7c5848105069a) (w 0xdce35b86770daa 0x2a4a277c4ef0f69 0x18a4447464584a2 0x16c438546298cce)) (q (w 0x14da339c4af0436 0x13045bf85830a1a 0x15bc468468589f6 0x1a762a787268d23) (w 0x1d4c35d82970db1 0x1bbe06d844e8d67 0x2bbc3ac46f38706 0x13ac2d884fb0ea6))) (q (q (w 0x16c410d470d89ce 0xad40944723895e 0x1c8401980e1138a 0x514024805107ae) (w 0x12cc1e0847308ee 0x18e430e865b0baa 0x4841cb85550cb2 0xa542e940338eb6)) (q (w 0x7640d58b950e72 0x64c1be8033076e 0x3b42608a49098a 0x114c3df84550eb2) (w 0x1f3432d85f31426 0xce4e585550ca2 0x2cc40c685c50bcd 0x136a0c6c3970192)))))))))) (q (q (q (q (q (w 0x272c3ce86850a5a 0x762239c4c10ade 0x174c14a818d00a2 0x64c1be889508e6) (w 0x1d642608a49098a 0x1efc22a838f072a 0x272c27d803308a6 0x17cc257821b0ade)) (q (w 0x194433187cd0cb6 0x4842aa86590c3a 0x86a019c7230ce6 0xce01984af0d22) (w 0x20ac18c89331389 0x1d6426080250bf2 0x272c23f84fb0f7e 0x233434c87cd0ade))) (q (q (w 0x86c01987230d32 0xce2aa8651095e 0x26820c6c0db0bb5 0x514104821307fa) (w 0x1c840d486bb1032 0x9c07080db0a8a 0x13ec19984c50326 0x1d4c1c18845060e)) (q (w 0x15bc4e5847f0b62 0x196c2ea84af0436 0xcc2aa86590c72 0xa562a7872c828b) (w 0xe563c586f30d9d 0x1bb42be814b142d 0x52e262853f1412 0xe0c39c84fb086a)))) (q (q (q (w 0x25cc5d943fd8db2 0x19ec1fe829305be 0x1a640b88187119a 0xcc0a287230ea6) (w 0x1c3438540338aa6 0x12bc10d80330e46 0x5160c98a488067 0x1eac06d86451611)) (q (w 0x13ec36786eb0d16 0x26542a0857c87fb 0x1efc38a44738632 0x94406b831906d2) (w 0x1c3c2aa86510f9a 0x36c58480950d36 0x5dc36981830d6a 0x11de019818b0cea))) (q (q (w 0x4a23dc63108f5 0xe340578b950392 0x2e4426280050d72 0x194436786c70982) (w 0x7245ca45c58726 0x131405786d7139e 0x130452480051722 0x1632886eb0dc6)) (q (w 0x2c241fb823109c1 0x1a2c3d585310a5a 0x2be06d859907fa 0x2c4c298c25107ed) (w 0xda416d86830dda 0x13ec2be831b0632 0x64c147837286d3 0x2c41038401032a))))) (q (q (q (q (w 0xe34191835d06b6 0x161c40e822709a6 0x150c2b18573089a 0x1405783690a82) (w 0x36c22a80ed0252 0xe4c02480510b8a 0x1341dc83c1071e 0xf4c1f783f107da)) (q (w 0x11442b784b308f6 0x175432983590aa6 0x18e430e87cd0cb6 0x62c0c181770cb2) (w 0x11dc0198189072e 0x86c2cc84ef09f6 0x15543288663095e 0x1b1c0a281dc800b))) (q (q (w 0x8fc2298393076e 0x196c2f986cf064a 0x194433184ef0f9a 0x2e2c1c840af8aaa) (w 0x1b8c584821f0a22 0x7740c98a4906da 0xff4192823f03b6 0x196c2f98393076e)) (q (w 0x194433184ef09f6 0x105420984110aaa 0x2bc22980db0c92 0x1420984150bea) (w 0x62c0c181770f9a 0x11dc0198189072e 0x86c2cc84ef09f6 0x15543288663095e)))) (q (w 0xd740cb81dc800b 0x17142c3822700a2 0x198c32d85f30d9e 0xf540c181770312) (w 0x19443e687bf08a6 0xaf8aaa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038895664264827462058000),(1,9335092931777203462169),(2,344398989431708007561103058495424850223177),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,1033125766064871907334),(11,3813830340553041655467887170220472337780875270),(13,62871669742819887648219278),(15,828761849185116293),(18,1139537711398584407),(20,1687700),(22,6051239202691822452869),(25,9334809172561395114048),(37,4685896380920115945497),(38,99135754523020228232028167),(39,314466089639674506419445637140),(42,9150485859658302169097),(45,1400689310483095607),(60,905319743711600785),(76,945862962411823154380201713688),(77,8191286701271551254663),(78,108313439338637),(83,9334984841538728763528),(87,2832515892690162851773295110883805986969624617),(89,136349642825752),(91,38387195238940657437827097),(95,6567757048903082606739),(97,7674561686727914750087),(99,631425893116791523306403692689),(100,572008835561480223),(107,3813528811161093689137976577212456),(108,1139511323186667673),(110,100617461899397),(120,1139532766213562525),(125,864795044384989340),(134,1148557008301383839),(143,7896021713497137275014),(154,140754200043689),(160,8043492071200085131404),(163,6789090952341408063623),(165,626468994176488023026388148369),(171,477901681466841688566125486228),(198,12618478256264365981783),(199,16711688373),(200,13909313428480787251208),(202,11363487112520941248532),(205,139103388934313),(206,13490364563),(217,10847144907794660253702),(218,10847144912193109417990),(230,4685968447312595968073),(239,140204712976553),(241,8486331031906617188505),(243,1035941177416278159),(248,1139511872942579848),(249,8523359642337582440617),(251,106115422920873),(252,572004985794387999),(254,631418941572030871145016451222),(256,440756830163169145189180882972),(257,12483674284),(263,139102382563529),(264,7121204408210355814535),(266,1017921280006226052),(269,9445872499601592754263),(272,210015244132399),(273,626472620363583494314794393752),(274,7748727313278246232081361701183543),(275,115457101705610652683870252),(277,1116998268758007833),(284,1040432131384615062),(285,9798992004),(288,127008761110703),(290,1396185707433091110),(292,14631420108),(297,9445872482559229943961),(299,12483698857),(300,2072801),(301,12953534641),(311,8522967772538641850423),(312,1153060605781074077),(316,1121527164602957921),(317,6789163013784072274053),(318,106115557138606),(330,126455917781094),(331,110511590187161),(333,14094443002825301549118),(334,945879886450987568304639893526),(335,31133049917342388060495894),(336,100617461989529),(338,4665484110048257434146168275984529),(340,1022421581367271574),(349,7121154820779054186520),(350,16711688375),(366,16980017248),(368,1794196),(369,1153060609606541486),(370,9298023808193998979227),(372,981889732597473426),(374,124258908332187),(375,905324691513876628),(378,14905446628856040898589),(379,17114652870),(380,140754199961753),(381,9445872482560236716199),(383,106115557081245),(384,77380624540842528686743604),(387,16980189332),(388,1153027619828441261),(391,1148539963723473053),(398,76471605571119701638324383),(399,16711590041),(408,1121498022309003316),(409,1794244),(410,106115691372716),(411,106115691282591),(412,103364764606611),(415,1148557006153900185),(417,139101174431927),(420,140200551833772),(421,9408654724793481027741),(425,9445804952207943655600),(427,76773873924016205959708820),(432,905329639316308121),(433,69519064370981704043257911),(440,1491011),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(447,623979815286658158755778363540),(450,13490135173),(458,1143998426447937564),(460,124826276785102181957640247),(461,12027736550504854511622),(462,1040445877025054916),(471,963883583378350214),(472,1035941177416278150),(473,1035945575865442438),(479,257515709381291302889053274120),(491,15053020595190753755202),(493,112709740839044),(495,113809252466820),(497,12618144960200965808201),(498,120406322233476),(499,7342511290600605679750),(500,869295344739147911),(507,42207532655818064223487422192606650504),(510,5152358499857190581258603146215440),(514,77380587570802538149552309),(519,72241841050086835198615702),(524,9298172442926567202940),(530,981897982156111924),(533,9445872482560035332255),(537,139104932602025),(555,1035913686403563617),(556,1860034479222349855),(562,122060220711062),(567,1148541614736162970),(569,139104060088477),(571,5131865623822949685784118194528296),(572,262472305979671133941301526556),(577,1144031963700273247),(597,100615985537171),(602,140204444541154),(605,77380403053821106177958008),(606,140752589611215),(607,102266461061265),(613,129757540024453),(616,702645114417979416),(617,14631420101),(618,3837386676580274069542),(619,810733701343641625),(625,1040455772629491847),(632,140202833338513),(633,1139514621720789020),(634,139103321890973),(635,623980117149097099099533393950),(642,756690505815302184),(644,1017926228882333860),(645,9445872507300859060397),(648,1648378493358686254),(649,16980582593),(654,711652309847171095),(656,882786900624064644),(657,17181941966),(658,1139514613868953628),(660,1144045712428351662),(664,5152286701149666038393783142457480),(665,3800421132487614603286),(685,89464347903039054343864345),(690,140754468954281),(694,1144052860663316666),(699,1794249),(700,9445881521098727366875),(701,6937059499670830360594534017597504),(708,1144014922814054553),(709,140754199961781),(710,1153061709118496990),(711,99135754491495030840434713),(713,1153061706232479903),(714,38387859353261304466300969),(717,6641535013599545688116),(718,1860038328989442073),(725,1116979577060335641),(732,136904298733752),(735,633901772863424455172675780638),(736,11437553313091718209561),(737,67103316016415098771914884),(739,67102135271649454511538321),(740,1823994134176776196),(741,1842008532686258180),(742,7748447747163028619411),(743,572004986129932319),(744,31435871731111196889497625),(746,3547445),(747,207264250781766),(748,3800421132487614603289),(750,45943830283361617287807000),(751,84122639171612),(752,6641530511650326749316),(753,9334921799941246754983),(754,3547417),(756,1148557008704381135),(757,3350823),(759,16980582625),(760,9445602261634255151261),(761,3547433),(763,1783483730447679532),(764,15237582615368918556697),(765,1720341),(766,3252551),(767,106115154485405),(769,140754468380846),(770,828762948898234525),(771,8264988121267895533622),(772,4685909891719199383574),(774,3547447),(775,4685909891719199383577),(777,3547457),(778,9408668240540769550486),(779,756685010740740136),(781,3449161),(782,3514697),(783,900800198816596040),(784,864771401797632064),(785,1134987379439861884),(786,1143994578694602878),(787,1153061709319880926),(788,1724948482781536326),(790,819740900598399001),(791,188570405363750),(793,1008926177124515936),(794,963850593599782998),(797,819735405523927094),(798,31435871654534059164729352),(799,3481959),(800,8191340761509711290518),(803,1035908187637710950),(806,140752589668559),(807,684627416702812184),(810,210560637919270),(811,4464580462741496823816),(814,1008886589873487968),(815,810728206269186100),(817,3383679),(818,569509848836932697064733999257),(820,391851654179504150),(830,657604719426961424),(846,109963243364424),(852,855784546662424726),(857,7084238814634169319452),(862,14429888665),(863,1117012568181407864),(868,1860043277261791305),(872,17181712591),(877,711649014467035166),(882,118211594215559),(887,13154623641),(888,188026622558295),(889,13490167961),(890,887309742174822532),(891,453140764507470868012605882392),(892,12101681162682389569604),(893,17114603727),(894,139100369002649),(895,77078282130749907755303060),(896,105561572999232),(897,123708011634869),(898,99516071067780),(907,123709488029855),(914,238048428613654),(920,572023680109625406),(925,122060489285782),(926,210560637919254),(931,1076477972109123735),(935,139104932520089),(936,69824827285535),(942,123708548628676),(947,122060220588185),(948,76169411014207791055470740),(950,140753462108365),(951,1148541615004549255),(952,1035937876733272169),(953,905324691513876630),(954,1116972980930379896),(955,98967322140813),(958,900803498021822473),(962,76169742915970285777748092),(968,6752323575429251383431),(978,7121127828872801714200),(983,1040455772025577607),(985,9371774752393350267028),(987,9297992278594801811480),(991,1540287703718486089),(992,123709488234655),(993,828761848849604741),(994,855785096552554646),(995,6936804533563372576901),(996,1720444882952577055),(997,108313439240333),(998,3383639),(999,31435871762645741338132488),(1000,154485544902678),(1001,1720444883153903647),(1002,9297875169613139968124),(1003,6789217063576334811268),(1004,17181942010),(1005,17181941979),(1006,138550679355445),(1007,2056340),(1008,140754468831380),(1009,3468379737512246435871),(1010,140754603188429),(1011,689133764974657566),(1012,572008835561537558),(1013,115462211281029),(1015,140204713124076),(1016,130304208502836),(1017,16711590057),(1018,833250047998459944),(1019,1148557009174143198),(1020,936844940431990920),(1021,14094344345),(1023,140202833854609),(1025,950367285595668612),(1026,824258248752439446),(1027,833250051756556328),(1028,17114833145),(1029,633901471665090839272347369502),(1030,9408668240540568117398),(1031,16980435145),(1032,833250047998476328),(1033,140752589643935),(1034,127008023060630),(1035,833265441161150488),(1036,14094541001),(1037,15503532165),(1038,1720444882952658999),(1039,9334903781686459678748),(1040,106115355779241),(1042,17181941948),(1043,16980435108),(1044,1143998427991883828),(1045,139103388999853),(1046,103366442524819),(1047,109413554888838),(1048,77076068480927015890034836),(1049,1396172513025007638),(1050,1761428),(1051,9408668240540568223894),(1054,833250047327371304),(1055,105015844151461),(1056,10330568524683177787400),(1057,69823362176518125775954052),(1058,16980148388),(1059,7010591510958125162646),(1060,106115020169352),(1062,140754468847824),(1063,140754468847792),(1064,1153061707440586911),(1065,227055460081686),(1066,869295894495019144),(1067,13154689157),(1069,14094508180),(1070,1121498015665127448),(1072,14094073989),(1073,14899929238),(1074,14094344325),(1075,138548666081304),(1076,1720525),(1077,1396185707835744294),(1078,1121527164602957950),(1081,140754468610253),(1082,15168250020),(1083,1017933926403367090),(1084,2072825),(1085,544992735825420310),(1086,1761485),(1087,711652310518341656),(1088,138550545940504),(1089,2089209),(1090,572004985794191382),(1091,1540287703248609302),(1092,139100905971886),(1093,31435539689723368883929156),(1094,100617462030469),(1096,9224371956382669463709),(1097,7674768858908179153032),(1099,6789226077373397647508),(1100,3514711),(1101,2810167),(1102,8486403092793753395252),(1103,75262642718388286111776792),(1104,572008834085085222),(1105,115462077063302),(1106,140753461969069),(1107,833265998501306502),(1108,140204578291884),(1110,1017933926738911410),(1111,846777897297813668),(1113,15167168549),(1114,14430011540),(1115,103915996954781),(1117,1148538315596882077),(1118,7379454324941129851014),(1119,828761849185280148),(1120,74959046177398833338679416),(1121,1121499673590669476),(1122,756683907134595081),(1123,1121500773102297238),(1124,716156463525953590),(1125,58337607600940520563794065),(1126,105563586043929),(1127,828761847507329157),(1129,16711606453),(1130,141303955308597),(1131,15167946885),(1132,138551350526005),(1133,936843839980814476),(1134,1135044007576469557),(1135,1212549),(1136,13960290440),(1137,137454121574547),(1138,1035923583082487951),(1139,824246153520529555),(1140,864790091011620889),(1141,16711606425),(1142,113260906135695),(1143,16711491737),(1144,16711688345),(1145,1212563),(1146,16711139452),(1147,986391683158745236),(1148,89464347903039054343880729),(1151,16711950520),(1152,15503769766),(1153,963857191877664901),(1154,846771848238760081),(1155,14430027926),(1156,900799093062967305),(1157,869298644079460476),(1158,7342632904285098229892),(1159,130857387352239),(1162,828761849185206425),(1164,1153027620096901279),(1165,140752589643991),(1166,846777897163571353),(1167,139650057355385),(1168,71937838568131166416920721),(1169,828761847507263621),(1170,8523224525002509770911),(1171,4464580488032411901977),(1172,1286277),(1173,141304223498304),(1174,9408708773487305965734),(1175,846779544954445972),(1176,1540282755446136863),(1178,127008760733831),(1179,115461875736729),(1180,1153061708313157822),(1181,1022420481855627428),(1182,1022418282630906004),(1183,118210654806169),(1184,140204712665279),(1185,1540300897387995167),(1187,85772108308545),(1188,828761849185075333),(1189,828762948898250902),(1190,1040445876621869191),(1191,17114652838),(1193,138553498476640),(1194,1148524020133961878),(1195,140203236270257),(1196,792725353370058887),(1197,9445602261634255257759),(1198,15168282825),(1199,139101174472878),(1201,15973802182),(1202,67705896988974545163960372),(1203,828762947421675668),(1205,20871848040),(1206,1148518522441425049),(1207,136904298733749),(1208,8191286718314182787217),(1209,139100570427549),(1210,106115020169369),(1211,116011698274436),(1212,86871888756833),(1213,6752319063033396625460),(1214,28253823080),(1215,455617249381100916695742120071),(1216,846777897163571333),(1217,9408654726441876037777),(1218,140752589668557),(1220,846777347407683732),(1221,869298094457921700),(1222,77078171589914098054824056),(1225,869296445055221784),(1226,14094344349),(1227,14429888669),(1228,89464975227449398050234376),(1229,127008492937417),(1230,13208337187766832390185),(1231,9150589481488032718968),(1232,981897982156210240),(1233,1144034165945630846),(1234,1148557008100139198),(1235,6383334645262242160775),(1236,869299193969549462),(1237,1396149973036556313),(1238,76167972019532010070442038),(1239,9150553421901131186296),(1240,140204713033950),(1242,9298127387684947132540),(1243,8228216236355917185054),(1244,869298644079050780),(1245,9408663734191356371094),(1246,9298163434072474353694),(1247,1153061707843240112),(1248,101167217844371),(1249,84628017435285879810891796),(1250,1157525168114368566),(1251,1396163717401862163),(1252,9334957830937624436881),(1253,141295700901952),(1254,1148544913740849353),(1255,108312969494662),(1256,9297974246605583335548),(1257,13909313446075121041416),(1258,118210654806173),(1259,122060220211335),(1260,932341890560434316),(1261,13490135187),(1262,810739200848347188),(1263,1851525),(1264,11437553330685045162015),(1265,1139540459775164573),(1266,227053312335894),(1268,89464348038150891455676424),(1270,1153027620231151761),(1271,7748333607848509722282904150597726),(1273,139103724544169),(1274,1400689309610598431),(1275,17114800312),(1276,9445872513896452366510),(1277,1139518469944688692),(1278,1396185707835744278),(1280,9408965499558397796542),(1281,1040449725516660871),(1282,99515802632220),(1283,936844939492442252),(1284,15235317908),(1286,8523413684433464918150),(1287,8781690619463803961513),(1288,115461875736723),(1290,923341288241266833),(1291,936844940431990924),(1293,828761849185288349),(1294,16980582584),(1295,65894058146376852752597022),(1296,122060220809287),(1297,12101960372664677203976),(1298,4219216619733235869011128433573952),(1299,7084310912915574169664),(1300,12102005474083973177412),(1301,77075810226508335091646633),(1302,15168020644),(1303,824258249356419222),(1304,139104932864184),(1306,1040455773166313607),(1307,7785431306752970793092),(1308,8486470663288422318214),(1309,828749752879423623),(1310,9408965508355497320620),(1311,101165338624135),(1313,7674638263315883761800),(1315,15168086189),(1316,15839584420),(1317,6789108968389319204997),(1318,15839584452),(1319,1646740),(1320,136905171460193),(1321,1761476),(1322,6493997087608401887365),(1323,1720521),(1324,1139518470146662569),(1325,1035925232349929606),(1326,828761849185149061),(1327,118210789040263),(1328,129755862343813),(1329,1540278906014588953),(1330,869299194305118257),(1331,137454457340082),(1332,1720453),(1333,15168020649),(1334,905324692453400711),(1335,923324245609709713),(1336,16980590817),(1337,140752589668497),(1338,127008761307337),(1339,9334881263145614286996),(1340,846776247090618516),(1341,16980385980),(1342,13490364569),(1343,1153061707440578750),(1344,7010591510957722427527),(1345,1153060608667033757),(1346,869298094323605652),(1347,1697904892972556313),(1348,963883583378350217),(1349,1761413),(1350,1253509),(1351,118211594543254),(1352,6789163011584847675537),(1353,1062976519612530863),(1354,9297920205609078169724),(1355,54709649410832983379918876),(1356,2040033),(1357,1396185707164459033),(1358,14899929286),(1359,122060220809351),(1360,14899929223),(1361,2040001),(1362,16980394148),(1364,8744680027829260558468),(1366,2089213),(1367,14093884482798926438455),(1368,936859236566376601),(1369,130857387704455),(1370,14430085321),(1372,74959267587872811111186552),(1373,14429692057),(1374,113812943962248),(1376,1135026966690889852),(1377,101165338624023),(1378,138003609215111),(1379,1013428127148531847),(1380,127008022798471),(1381,140752589643931),(1382,869294244422172820),(1383,1153051260939149481),(1384,13154754729),(1385,1062973768954380456),(1386,15503753380),(1388,140754199945369),(1389,1761481),(1390,1860043827621445670),(1391,477901681466855204862700003483),(1392,122060220391577),(1393,314467903397401870129397424169),(1394,7674768869354344947848),(1395,923334691171475592),(1398,981897982156013608),(1399,15839584457),(1401,14094114949),(1403,101165338615944),(1405,86871619936321),(1406,139104060186781),(1407,981897982155882520),(1408,702640711069302809),(1409,1396163717401862169),(1411,716156463324659847),(1412,9334836215053907296401),(1414,103366375415977),(1415,1860056470931382303),(1416,1153060606318223541),(1417,105015642783903),(1418,76470756885714495001133084),(1419,950360688592978068),(1420,572004985794191385),(1421,981897982155915292),(1422,6678405983748827086872),(1423,1013406682913554568),(1424,7379386760500889067592),(1425,1071983720075501775),(1426,9334836222200867168404),(1427,9150598490336890814584),(1428,936859236700463249),(1429,130857387704391),(1430,6789194545579406163977),(1431,6789163014883583885447),(1433,8264965591174996852832),(1436,141302344679488),(1437,981897982156275784),(1438,9150409306713055330424),(1439,127008761045158),(1440,9150598493085333971064),(1442,9150337241971252297848),(1443,140754468323485),(1444,1035937327917416615),(1446,6936804533563708219540),(1447,9150657026134043983974),(1449,9408956494009484279928),(1450,1040455771220181161),(1451,9297983259302731743356),(1453,17181712589),(1454,7379521872338403491912),(1455,986375740105851020),(1456,9150661540731674001528),(1458,9445872482560639467689),(1459,140753327480999),(1461,9150296695277598728215),(1462,124258304303237),(1463,1040455772025315463),(1464,1153060606318223548),(1465,9445872503451561730217),(1466,127007083274373),(1467,77380587377135656993619998),(1468,1153060605781311665),(1470,1008892084880941081),(1471,1062973768954421416),(1472,139104060399804),(1473,1121496923200757908),(1475,139103388999849),(1476,123157382897760),(1478,9334881263145949929620),(1479,8486511172590022500448),(1480,113949781466451338357907511),(1483,124809201172684),(1484,6752319066331931508788),(1486,1139534964029030568),(1489,123709957988497),(1491,139099496185896),(1492,139098422444056),(1493,1286291),(1495,9445872482560639467665),(1496,100067638714422),(1497,105565196853312),(1499,98966248038424),(1500,141304223744096),(1501,8301967182756440096913),(1502,15503794340),(1503,103364630290565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543380,get4 s2543380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c21784231345 0x36444e40b187fa 0x75c0c98a490e8a 0x65432585eb036a) (w 0xcac1ae80170a22 0x161c2c1881d044e 0x196c2ea85f3015e 0x13ec0bb81890cc6)) (q (w 0x115401887bf07aa 0x155432887cd08a6 0x1423387bf0162 0x5dc2aa86510f9a) (w 0x11dc019818b0306 0x16257821b0b32 0xfda00bc0690c3d 0x4144738b131642))) (q (q (w 0x2c2439f81fb04a2 0x1b7433f839901b6 0x1144002878b0d82 0x60c0bb85550ca2) (w 0x86c2cc80330316 0x29c0074005895e 0x6a4337881900ca 0x37c06d854506f6)) (q (w 0xc1c19984c501c2 0x141c189db108a 0xcc0c5818309f6 0x1efc27186a4800b) (w 0xe242a2843b15fe 0x193c584844f0892 0x2eda018cbab1252 0x19443e6803101ce)))) (q (q (q (w 0x62c3368afb0aaa 0xc60c481830d1a 0xe0c21a814b0d2d 0x1abc018869f0732) (w 0x1554328859909f6 0x1a340c5866d15f6 0x86c00281890306 0x1312002c033095e)) (q (w 0xe4c1dc837d1412 0x1b3c07880db0162 0x166427d8483072a 0x86c23f847d08a2) (w 0x155432c861d095e 0xcc0c5818302ee 0x1aba018c0050962 0x1423f80310b32))) (q (q (w 0xcc257821b0312 0xc62828032800b 0x60c3638aef0d81 0xcc01884e709d6) (w 0x2c52018c4fb000a 0x1960a181f90a9e 0x944569831901ad 0x19d458481fb012a)) (q (w 0x1c7403286d30316 0x12bc10d85990066 0x36c52787710982 0x19600284fb0062) (w 0xc642118b811675 0x94428c8ad30a6e 0x1b7433f8b0903f6 0x19427581770316))))) (q (q (q (q (w 0x1dc426084c50712 0x13ec01880db149e 0x1a4a019c0050066 0x11cc01240658312) (w 0xc6c0d440a78ee2 0x28242be80e501ce 0xe0c42284c50a7e 0x1427d8031014e)) (q (w 0x2ab418040058066 0x1b52018c54f0b62 0x40c009403384a6 0xfdc4af8364814f) (w 0x2322057c25f00ea 0xbbc36b813101be 0x1ae439f816b00f6 0x2be16880ae8163))) (q (q (w 0x29b457b80df0c41 0x1d4c39c807b05de 0x1ac206bc1d31022 0x1cfa094c6dd031a) (w 0x2a420a2c6b9052e 0x1dcc33f86c101b6 0x5160a282bf020a 0x52e03d86f1025d)) (q (w 0x1cfc33f82bf1521 0xafc0828a90831b 0x52c39f867f0dba 0x15ec0708bb28297) (w 0x1f340c181810cf6 0x1c020cac5550ca2 0x2b3a018c0c90062 0x153c01941978b62)))) (q (q (q (w 0xce00286fd0b62 0x60c00286fd1766 0x5dc01841b582d6 0x1f3449840318ade) (w 0xce413d865e83f3 0x1adc36a821102ae 0x177c2928a790e42 0x7e40e9854f0fea)) (q (w 0x142aa8651036a 0x81e1658a7682af 0x1adc03a82cb03e1 0x2e4439b42118cde) (w 0x1b5433b889d018e 0x177c2eb8211040e 0x7e40ab818b0a9e 0x15543288005036a))) (q (q (w 0x7cc39640c7876a 0x153c0e9883d0e3e 0x19443e684510f7e 0x1437e83b50aaa) (w 0xe0c55840c7818e 0xe1451d865e82af 0x1c9c36a867713b6 0x6544ba82d10a9e)) (q (w 0x31c002816b0302 0x8945568394832b 0x65401880330d66 0x19443e68663018e) (w 0xc62aa865b0c1a 0x1ec1c280a70261 0xce16886c113b6 0xce456f80870c3d)))))) (q (q (q (q (q (w 0x293c5978153029e 0x4a401980db0626 0x107458d403385a2 0xe0c0ab84290666) (w 0x19f2043c6c10cde 0xfa406f80cf015e 0xaec0a5833d020a 0x74c408812108a2)) (q (w 0x60405880d7067e 0x2044257814302d6 0x1fc5ae40a783a6 0x6340a9873f0cfe) (w 0x21c06d8313149e 0x35c053803302ea 0x62c0a281288067 0xc401981770306))) (q (q (w 0x155432887cd018e 0x100c2914031800a 0x16c413081970a6a 0x2ab439b403389f6) (w 0x11fc002854f0dfa 0x16c421540318062 0x1a3c2a78695014f 0x11fc34c80050192)) (q (w 0x2be0188aad0d5e 0x134403c895f1391 0x1942058c5b104e2 0x31e05785550b3a) (w 0x2c0c19185b1175d 0x1d8c367868b0626 0x196c30680c708fe 0x2bc0be81870aaa)))) (q (q (q (w 0x2ab404c40af955a 0x2bc2aa86510cc6 0x26605781890062 0xacc18b8a2b1111) (w 0x1a5c0028b0d04d2 0x193a057c0990062 0x1f3c34f40c781aa 0x7c41be83830092)) (q (w 0x1a54159819f108a 0x26434b80050a9e 0xc8c3f440d78062 0x8e40df82a701da) (w 0x1415980d70d4a 0x1abc04c869704d2 0xc42a78695015e 0x35e0188bb6815f))) (q (q (w 0x223437b8a81018d 0x1a3c1a880d70566 0x2bc23f84810d5e 0xc434b80050ade) (w 0xacc4b940af8132 0x6dc0cf81ec818f 0xacc182888904ae 0x27145b240d7961a)) (q (w 0xce431d89a7066e 0x207c36b8679177e 0x142b787390d72 0x5c40be81890132) (w 0xd0a094c0af030e 0x1efc3a941458572 0x14bc4f1407980f2 0x18845138a25134e))))) (q (q (q (q (w 0x2c245a380e501a6 0x98c32887cd00f2 0x1aec36c867b0aaa 0x5f40c48005028a) (w 0x4a4057818702e2 0x5144e585be80f3 0x34e23e847f0ade 0x1b8c18982b91195)) (q (w 0x1e422b87590d06 0xc4002802501a6 0x61c0b881890132 0x2812018c129015e) (w 0x262446686b107d2 0x4a401884f3018e 0x2bc0c4817d02e2 0x8d45a44031800a))) (q (q (w 0xe0c03d8855079a 0x1394267873f109e 0x1e616882610b62 0x131204cc0250d49) (w 0x24ea057c3f507e6 0x67c5c38699061a 0x31e0e988170dfa 0x67c34f83831089)) (q (w 0xc427280050dfa 0x11fc0648b7681a7 0x1e2c18680a70b62 0x67c42283830ea6) (w 0x2c4439f40c9800a 0x2ab40648739138a 0x32601884e50ade 0x1d643d580a706c5)))) (q (q (q (w 0x4a622c8650814f 0xd820a2c6fd0d49 0x9842d882d105f6 0xc4272869c8297) (w 0xccc20d89a082eb 0xe0c0ab814b1032 0x2a0c21a89788297 0x1a6405885b1032e)) (q (w 0xe0c26285450296 0x1427d829502ea 0x1d4c57e86c08163 0x1d6457e84568297) (w 0x2a0c21a866e82eb 0xa920c0c5b1032e 0x1b6433d8263086a 0x13940a583830302))) (q (q (w 0x5f40b8818702ea 0x114427d80b10242 0x29a058c031000a 0x140588aad0192) (w 0x1a5c541862c814f 0x27143a2807909f6 0x142b780a70e72 0x2dcc1b740798062)) (q (w 0x2ecc13085b105a2 0x1e400280c7004a 0x4844f98002814f 0xe0028079014e) (w 0x1404386f30d39 0x60c14a84e5176e 0xc01881890316 0x1e4069814480f3))))))) (q (q (q (q (q (q (w 0x1e60018189000a 0x283c1c786291039 0x11fc4f181ff0a32 0x66c2a787370d6e) (w 0x140ef84fb0982 0x1e40018bb10306 0xe002807913e6 0xecc007820f1031)) (q (w 0x55c19983cd07fe 0x1d4a03cc38300f6 0x1ee019875909ca 0xcd415385e316e1) (w 0x151c5d982b90b62 0xe0c5688a59098a 0xc400284fb00f6 0x354224407b8006))) (q (q (w 0x210c0124087887a 0x130440d89f3098a 0x114403d802589f6 0x1e2a03dc003000a) (w 0x1c9a053c7ab09ca 0x153c058c72d09ca 0x78415740318062 0x2c4c5cc85470552)) (q (w 0x153c34a8b190daa 0x21142628aad123e 0xe0c03c8a6115a2 0x1ec00184510062) (w 0x1406b800509f6 0x1422880250006 0x16545dc40038006 0x1c4c5c787431256)))) (q (q (q (w 0x96400187990436 0x960018b88800b 0xc610d85990b11 0x113c03cc0e716f9) (w 0x1a8c02c83bd06fa 0x2c3c30e86e10062 0x15541c986510cb2 0x24ac5dc87130f02)) (q (w 0xc601280030436 0x5ec36280e7060d 0xc10d892b0d46 0x31e2e482f480f7) (w 0x940188a7d00f5 0x140018799171e 0x37c401400584b2 0x1ee21d88ba8063))) (q (q (w 0x3261e8803b078d 0x2a1a069c0e90c9d 0x18340798329053a 0x35e32886630cb6) (w 0x197442380d51719 0xacc4468a811666 0x5141a6831c828b 0x16bc2b28a70828b)) (q (w 0x1a8c37e872a8297 0x52c00180050a9e 0x6ac5964157800a 0xe4c2f285d11082) (w 0x21d42aa87810cb6 0x2084542893b0182 0x7dc18682c512ca 0x1d5c2a7872b033e))))) (q (q (q (q (w 0x1d0a0bac0030ade 0x2c6406b86e1028a 0x153c3958aad0f46 0x35e00181750aaa) (w 0xe0c422819f1711 0xc06b84e50f02 0x35e00281570296 0x35c3cc814b0009)) (q (w 0x11c1d740058006 0x222206bc4db09ba 0xa3a0a2c5751526 0x24ac10d41578986) (w 0x1be405141758006 0x22240a280950822 0x15f42a087fa828b 0x8f41218681028a))) (q (q (w 0x14406341458e26 0x75c0ee835f035a 0xdf404e804d028a 0x131437089c70326) (w 0x250c194882b098e 0x142608bb909f6 0x9410d879b0ed6 0x196c2f9860d0c26)) (q (w 0x196430e86510f9a 0xc38984eb0aaa 0xc3c081750286 0x252c0848378809b) (w 0x15cc444854b11c6 0x181c06e8269056a 0x197204ec4c10e86 0x69c14d8339038e)))) (q (q (q (w 0x131c2be86e1164a 0x13ec4a183291056 0x1404e84c11772 0x13400186c50632) (w 0x155432886630f9a 0x27438984eb02ea 0x1410d8781004a 0x130c227404d8006)) (q (w 0x1b1418c82230afa 0x1a8c224854102f6 0xd640128553009a 0x1a8a026c00302ea) (w 0x5d402680e100f2 0x92026c003004a 0x96002804d13e6 0x2cfa001c00305b9))) (q (q (w 0x16bc26084fb16ce 0x9400180051112 0x1360d384ca8007 0x203c012800314f5) (w 0x16c43af4003800a 0x24d438240058b52 0x963fd85450042 0x258a03cc0e91291)) (q (w 0x134c529409d8a2e 0x3762698446818f 0x31e248848b018d 0x1d840a2c1770dd1) (w 0x60c39041758aa2 0x1caa0c0c2cf05aa 0xb3c35b81810b6a 0x6562da87a0831b)))))) (q (q (q (q (q (w 0x1c6a0cbc18d0aa2 0xc4223419b8aa2 0xb540ba4031889e 0xec20bac197031a) (w 0x63622f8461094a 0x24644ad82fd04b5 0xc3aa41978612 0x6d611b8354835b)) (q (w 0x6fe0c2816f0ce1 0x75e28183110afd 0x77e263821315a5 0x786462877d0e1d) (w 0x7c608d811306e9 0x1c433880fd0cf9 0x3f400b41f380ee 0x28fc0f986dd0cfe))) (q (q (w 0x253a00bc133025a 0x235a0f9c2f7008e 0xf5a0fcc1a7127a 0xde422e420788e2) (w 0x27cc30b420f86ee 0x139427586230c8e 0x153c2aa854d0cbe 0x47605a811c8423)) (q (w 0x84e162827d1699 0x1dd210dc0030e51 0xcbc2c242238a9a 0x89e08c85c6844b) (w 0x111a11cc73d0b0d 0xdec506423d86f2 0x26e24c809a847f 0x7aa128c48b153d)))) (q (q (q (w 0x1ab2129c2b3037a 0x112a12bc0030a9a 0x2bcc1bd425f81be 0x151422f8a9f0202) (w 0xa56084879084f7 0x1cda14bcadd0bd9 0xe9c04e429b863e 0x6240c78762853b)) (q (w 0x1eec39b829b0d5e 0xa6c54c87a28537 0xac42b429b8f76 0xaa627e84c4854b) (w 0x2a2415cc49f0e75 0x24d42078a0d09a6 0x155a15dc3830982 0xa6e14d87bb11aa))) (q (q (w 0x13ac2608a350e39 0x1892053c78b014e 0x13ac053871d0342 0x67c48f40a78f16) (w 0x2b6c3c584eb0e3a 0x299215fc29b0aaa 0x1bac3b181dd066e 0x196c0b3817b0be6)) (q (w 0x1e2c02c8193057e 0x1c7436780a715b6 0x39c06a8285050e 0xa6c56d819f034a) (w 0x29e14d86af123e 0xa6c053854f1051 0x136c206845c814f 0xa1e2a687bc83bb))))) (q (q (q (q (w 0x27a2053c0a71069 0x2dbc50642bf80b2 0xb5621e8a1085a3 0x10d41d280610795) (w 0xb76275855a80c3 0x29c3cb8003050d 0xb940a940a78536 0x122c39d4287829a)) (q (w 0xb9624f84d28537 0x21b2177c52f07a1 0x18bc22d42f58982 0x3dc244871b0362) (w 0x844bb42fb8726 0x1bbc51f81330892 0xc062d289be85fb 0x112453485e10535))) (q (q (w 0x177c2244305887e 0xc261c4844e860f 0xc4621684210849 0xc5e08581010cbd) (w 0x10f416880450cbd 0x216c3a3431d8a8a 0x2944260831d05a2 0x2a64395897b062e)) (q (w 0xc96430831d91de 0x9e42048385075d 0xc942a2843905a2 0x23bc54c872b11d6) (w 0x3aa18ec31d000e 0x153439a4325800e 0xcbe49c82788657 0x1cca187c4a7061d)))) (q (q (q (w 0x1294172433d9546 0x246412782fe85cb 0x12e23f804a867f 0x136c26e8047114d) (w 0x86e10d832a8687 0xd56127895f16f1 0x152a1adc1430bbd 0x2d405c845f08d2)) (q (w 0x130421c84490173 0xd8e27e8a4c86c3 0xa74212836989a6 0x28d440d865f06c2) (w 0x2c427584c10e0e 0xcaa058cadb0e4e 0xd84269836d93f6 0x197c1b7c29d099e))) (q (q (w 0xdce2608a351036 0x33c1b084d30895 0x15343f843858872 0x13141b084d28723) (w 0x76445983bc86c3 0x196c32c85f30c3a 0x1c9c1c780590aaa 0x27744e682f70356)) (q (w 0xe5626084cf0e6e 0x17da1b6c4cf06d9 0x8942fe82050442 0xe6c0ed81d90e3e) (w 0xfec0d581c90a1a 0xef42c7890109b6 0x1c9c01783ad00b2 0xdf41c683830cbe)))))))) (q (q (q (q (q (q (q (w 0x17cc331861d06da 0x155432d86510cb2 0x130426784510e5e 0xdcc383839506de) (w 0x280c1f2402f8162 0xe342698317070a 0xbc34a80310872 0x19da017c29d06e6)) (q (w 0xa5c0ec80570146 0x131c5bf81b10326 0xe3c020871f03be 0x118c3b3827b13ae) (w 0xbc39680b10b86 0xe3418b83910e0e 0x177a0efc3830e4e 0x1cac36a844902d6))) (q (q (w 0x10e40ef848b093e 0x5c436a41df89a6 0x122c24f82258e56 0x187451083bc84f7) (w 0x2c421c85550cb2 0xe0c393805906fa 0x1a54269870704f6 0x20cc38f41df83be)) (q (w 0x8920f8c0ed03e2 0x118a112c491094a 0x18741de838f03e2 0x155432d86590c1a) (w 0x89402c837d0162 0x1c9c1c6802f0e5a 0xbe0ef87070706 0xbc34a8317151d)))) (q (q (q (w 0xbe1c6843903be 0x52c35b81830e55 0x2c6017832b1576 0x2c439080330655) (w 0x10e412f402f805e 0x7cc1d74033871a 0x41c39d40b185ee 0x77e27f8a4c8297)) (q (w 0x7c624f84a50849 0x6a112c5b106a9 0x28da00dc24d012a 0x128c4d8424d80e2) (w 0x174061425f8a36 0xa5e2cc87e484f7 0xbe21c802f088d 0xc1c0c0c1810ab9))) (q (q (w 0xbc3998a990e56 0x124406e402f8872 0x3942cd40dd8916 0x218c05a8376860f) (w 0x2d6a18bca9d1542 0x2244212432b8b76 0x45c2318ac50752 0xc1c0b886d503e2)) (q (w 0x1a5443e88350872 0x3419241f1805e 0x1a540f884d6864b 0x124421241f1805e) (w 0x59c34a43558916 0xc443e0436d805e 0xbc34a81790cee 0x7c4395836d0daa))))) (q (q (q (q (w 0x1cac0178143060a 0x2a7c183402f83e2 0x1cac1aa802f0d6e 0x10e441a887d03e2) (w 0x260048140805f 0x7c62aa87250cb5 0x164417182370c4d 0xc5c41a42e38ac2)) (q (w 0xb8a182c43914d2 0x1bbc04543078b32 0xb5c356408b8f96 0xf1456a43118e36) (w 0x13040f281e909be 0x7a6275855483cb 0x1ab20f0c1e10245 0xc3c486cd0de6))) (q (q (w 0xebc2038a00862f 0xdb61d287ae86ab 0xdb45b6819d0c45 0x110c43b436f8982) (w 0xa2c15185cc86e7 0x8dc157438584d2 0xeba11bc1c5121e 0x1024089801112ba)) (q (w 0x3426f84dd055e 0x10f42a582eb0ad6 0xe121c8c4c104d2 0xbb4173839101aa) (w 0x9a4260843d0a96 0xe1606a828e85db 0x80c0d284c70432 0xbb413484c1038a)))) (q (q (q (w 0x80c1428a2c838b 0x9a405a82370556 0xe4626081c505da 0x6942638219051d) (w 0x8dc05e88a28433 0x137c1c882190406 0x130400682ed038a 0xaa400741c584d2)) (q (w 0xbac2a5843b09a6 0x13641d78045055e 0x904523820304d2 0x188a022c5170982) (w 0x8660e481a70446 0x8de26488d706e9 0x13ec295858b0431 0x11426f81c9046e))) (q (q (w 0x273c26284c1038a 0x11426f81c9046e 0x8da022c1c50982 0x136c0e48377034e) (w 0x8660e284c109ba 0x14ac1b7858b0445 0x2db41c184c509f6 0x130410c804506da)) (q (w 0x1d742564045838a 0xf941ef82f70232 0xe841c188151336 0x714260836d16da) (w 0x6441084219808a 0x1642c5877509d6 0x136c327852b0356 0x187c49f84c51202)))))) (q (q (q (q (q (w 0x69c4e7861706ee 0x71411b8193033e 0x64610c84c1008a 0x16427589d303d1) (w 0x6441d687ae838b 0x2aa022c4c1008a 0x153438d4191885a 0x95c35042118006)) (q (w 0x88e2a686e88433 0x142211bc2110e21 0x6944c54241834a 0x1ac2175c33504fa) (w 0x20dc1ab42ed82de 0x1ee21abc269117e 0x134c262436d8aa2 0xdbc5548ad486df))) (q (q (w 0x162a1c8c4c109a6 0x37c1ef43958b42 0x3540694397819e 0xe664b6858881a7) (w 0x51a0efc38303bd 0x127c0a541478206 0x34e07080d28297 0x9420fcc0e903f1)) (q (w 0xcec1754251887e 0x9c62d8827085d7 0x772016c0e50059 0x16ec0cb40e5874e) (w 0x77627482be832f 0x78215fc4050afd 0x8b404f41e18242 0x1ea204fc0ad014a)))) (q (q (q (w 0xd8a116c78909ca 0x159c2bc43638702 0x8a426e43818b4a 0x1c6a1cdc53f1152) (w 0x21421d0c78909d6 0xc5c3dc43a78b4a 0xea62a887a8862f 0xec6080810b0cb9)) (q (w 0xaa400783ab0139 0x124c54f409d8982 0xece24a84b88553 0x2b021dbc437140d) (w 0x57c2c98b5b1596 0x155a1dcc49b0b4a 0x20840f64195832a 0x7de162819f03ee))) (q (q (w 0xf062a7819f0e69 0x2a521e2c1710dd1 0x151450643cb9382 0x6860d081f487a7) (w 0x1e121d7c3af1419 0x1454197407180e2 0x12842c8432f8b3e 0x3fc4d643d58ace)) (q (w 0x25d4165876887d3 0x47c00f870487db 0x28fc096845102aa 0x1ba449187d4803f) (w 0x7e0968133003e 0x1c1208fc3e90e95 0xfa60998a3f1246 0xfbe034805d0c45))))) (q (q (q (q (w 0x1b4311819d0351 0xe0c03081df177a 0x1c6c27387a90742 0xe8421a838307a2) (w 0x10ec013885a80c3 0x106c1d28ac10c46 0x276c03883d1079a 0x1b61b18383177a)) (q (w 0x1a2421881870f41 0x1ea403686ad00c2 0x1861d0871b09ce 0x1842bb839d1581) (w 0x1ea41d0838306c6 0x262a030c71b09ce 0x404311406d9216 0x4a42aa40718216))) (q (q (w 0x4a63dc810180c2 0xfb43ea86e90aba 0x47c0a180710f2a 0x77c167812883bf) (w 0x1ba4038879507da 0x47e0a1811f0faa 0x1a24095805d0e09 0x4a6163876102fe)) (q (w 0xc8c19483b90f79 0xe760d2828e83bf 0x384095808707dd 0x15241ce808a8743) (w 0x1bbc224802102a6 0xd7c0bf82f30d9a 0x1a24121897d0c22 0x1edc09581df0742)))) (q (q (q (w 0x1c6c16387610242 0x1ee407082cb00c2 0x5fc3664021859e 0x1f5416387611252) (w 0x27f43de408b8042 0x22c3448437074e 0x3b42aa865b0c1a 0x1edc16387610042)) (q (w 0x1ee416580610242 0x237c3ea4021859e 0x77e21d87fa8117 0xfa21cec0e10611) (w 0x47c09443a181c2 0xe84163876101c2 0x1ef417d87a8823f 0x1bec2068343062e))) (q (q (w 0x108404984b7163e 0x47c0b9868907de 0x77c1ce8ac10e0a 0x1e543fd8545010e) (w 0x2a6416582b50d7a 0x1edc01086e9064e 0xe8416387610242 0x384227838d0f42)) (q (w 0x24e0d884d48043 0x38416583cb0265 0x1c400f8794823f 0x38409681331246) (w 0x40435e8794803f 0x1d8408f81210f6e 0x7c16787b9058e 0x1ba4070808a8203))))))) (q (q (q (q (q (q (w 0x62c344408b8202 0x22c09588f307de 0x84163876101c2 0xe24120401f803e) (w 0x22e1e088748043 0x12fa080c38b089d 0x1dc1f3411f84ba 0x220c39b41298746)) (q (w 0x154c19e88e88483 0x294217dca990e56 0x23bc01843178a2e 0x1c9c17d86950706) (w 0x1cb418e812a8063 0x220c39b8ae30bbe 0xcf43908a990e56 0x1a54403802f0e52))) (q (q (w 0xc417d885d0aa6 0x112c15d8a50863b 0x1a402e865f087a 0x62c39686d50cee) (w 0x2a643958ae30ea2 0xbc394833d0e42 0xb0c2a9880705ae 0x1a54093812510ba)) (q (w 0xc418e824105f6 0xbec34a81810aba 0x236a018ca990e56 0x10dc25b41258102) (w 0x1ccc017821a824f 0x20c054402f8062 0x1ce03981a08063 0x79a0c0c03903a1)))) (q (q (q (w 0x16bc42641a18816 0x79e13e802e83a3 0xba10dc30d005d 0x20b44e842418aa2) (w 0x84e162827d0426 0xe4c3d481c10376 0x3cc0fb81ab0cd2 0x706001801f0d5a)) (q (w 0x1cc3eb80d506f5 0x6e40e087890116 0x7dc1628003048e 0x84c01c884880e7) (w 0x1ce0fb800300e6 0x1d2c0db81bd0425 0x1ce00181f700e6 0x22e02c83930c79))) (q (q (w 0x7062bb84190791 0x7040fbc17d0f41 0x1b3404587890706 0x1ab438d80610bfe) (w 0x6ac0368193003e 0x7243d48039008e 0x20b413489810c46 0x13da036c2b104fa)) (q (w 0x22e3a586e916ae 0x9f44c0806d02ce 0x17fc36682690562 0x1b600f86ad0e96) (w 0x1e4045848910f5 0x24b415687bd01da 0x22e3a582690562 0x1c6c02c819d0f11))))) (q (q (q (q (w 0x195a0cec01f0d5a 0x67431141c18356 0x67452a8688833b 0x64c0e0804900a6) (w 0x18400f86ad0e36 0x14e11482330386 0xa320cec0d513a1 0x9a40e1819d00a6)) (q (w 0x59c37440538562 0xcec029808a8383 0x14e3a5806100da 0x1d2c02982bd0f71) (w 0xa3401588b480a7 0x9a408d89b5033a 0x1b940ce406d8f2a 0x1b44aa82ab0f66))) (q (q (w 0x9a402987950872 0x1ba2029c74b0562 0x59c3c487a1158e 0x1b6091805902fa) (w 0xcdc13e81a50511 0x7c35681c10682 0x26e2045c0e70d9a 0x1ba400f86ad02ce)) (q (w 0x70614588bf066e 0x702036c7d100d9 0x84007408b8116 0x2a3c37483370572) (w 0x30403680ed01de 0x86191801f0d5a 0xcdc13e81a50521 0x59c036c6e90682)))) (q (q (q (w 0x8600f86ad0042 0x8601089970d99 0x843ca80f303e1 0x86191801f0d5a) (w 0x7c35689ab00d9 0x840ce896b0646 0x1c6c04585470a92 0x1ab2010c05300c2)) (q (w 0xd92029c01f03ee 0x186145826b04b6 0x14c0b381970dd1 0x182029c01f0d5a) (w 0x14c4dc86cd01ce 0x91400040218042 0x14e2608a468003 0x2540b08149142d))) (q (q (w 0x1b615a835680c3 0x2632045c0030efd 0x42c50140ef8946 0x52637f802e8217) (w 0xba0b0c33f0be1 0x9c10a419795b2 0x9e1c1885b10ea 0xf1a0d2c9f51535)) (q (w 0x223401741c1873e 0x7c62a7802e8393 0xba0fbc2b1005d 0x27e401742138bfe) (w 0x75e2d881d6842b 0x93c12d82ff125d 0x1e540398020848b 0x1ce00f86ac8043)))))) (q (q (q (q (q (w 0x1e32123c0030f1d 0x1f74017424f8006 0x9f6166824084b7 0xa14224843b06dd) (w 0x9e42958517098e 0x130412d85b50e86 0x280a12dc5570aba 0x96a13cc3ad05a2)) (q (w 0x14ea12dc5570b52 0x62435642ad8686 0x4215dc8eb0563 0x90415d42d186e6) (w 0x23ac35642bb808a 0x96c43c82ba85f7 0xc3612087608577 0xaf415d804510f2))) (q (q (w 0x128432042bb84b6 0xcf64758698863b 0x21e419fc5510329 0x96c022802f0687) (w 0x168c09a425b8576 0xbf606d82fc8577 0x54a1abc5510f29 0x14b41e74365916e)) (q (w 0xa4c4808a0d0072 0xe121b9c4c104b6 0x14ac263437b84da 0xbd41c5c557070b) (w 0x2942053c0a70982 0x1fcc18642f58a32 0x2a186c0a71012 0x2240a9439d8202)))) (q (q (q (w 0xaec0c4830c8113 0x21e418842bb814e 0x9f62ae81d304fa 0xba186ca990d45) (w 0xc7c120439f863e 0x652186c30d0483 0xdd2186c30d10f2 0x294c53480cf0216)) (q (w 0xcc2085c439106a 0x23c42ae887911b2 0xcc428986988663 0x1a640c783311102) (w 0x2e41ba43318662 0x277c13c80e509a6 0xa4c21c8a53106a 0x2e6260827d04b6))) (q (q (w 0x29a072c36915fd 0x1a8426084b504de 0x904198830d04b6 0x2944260838a84df) (w 0x24d44a64279861a 0x386070802e8717 0x80c13588ad01c9 0xa740178a470a32)) (q (w 0x9042a884c114a2 0x15f2072c26f061a 0x158c21d8a6704fe 0x9be43c86ac8483) (w 0xc5c186427f81ca 0x3c18f8390862f 0xa4c05c83af000e 0xc5c13f827d04b6))))) (q (q (q (q (w 0x2e7456040b98982 0x155c1b9840906c6 0xc3413e84c114a2 0x9fc05c831f01ca) (w 0xc7c21d80268173 0x130405c827f04fa 0x62c13d8688804f 0x14b43bb87510dd2)) (q (w 0xc7c43c879504f2 0x220c05380e50aae 0xc34528827f0662 0xf842608027075e) (w 0x96c149827d0172 0xb8a013c27f0216 0x2c1bc40b98b2e 0x42e170800e81cb))) (q (q (w 0x21c1bb80e911bd 0xa4c1e9886484f3 0x8fc13c87f304b6 0x1fcc12d829304f2) (w 0xa141c24087810e 0x13042ae85570892 0x145c269809c847f 0x15242228156813b)) (q (w 0x113c1428ad482af 0x8fc21d809c84f3 0x9e204ec08712c6 0xeac21d855d09a6) (w 0x137213cc087013a 0x11c13c84c1047e 0x11e0178087013a 0x2ac052820d011d)))) (q (q (q (w 0x23e073802e810f 0x293204ec00f01c9 0xb640f2855705de 0x9d412d82931546) (w 0x15740138121008e 0xf0c296896281cb 0x2d5413982d0841b 0x8341c583cf06ee)) (q (w 0x7945ba8a6b01ca 0x2a8c1b18a7505b2 0xa4c260855d0aae 0x96c02382750242) (w 0xcfc02340e5804e 0x154402341e590f2 0x8fe5518752841b 0x2b24311852b06c1))) (q (q (w 0x130440d8a51053a 0x2a8c16c855710f2 0x11c13a825b0526 0x9ce01381210aba) (w 0x9ca0b0c5b702c1 0xd5c0f280470aa2 0xf120f2c04710f2 0xcbc15d82d9068a)) (q (w 0x484149858113ee 0x65412d804704ea 0x2b02139c879004e 0xcdc044808113b2) (w 0xbd417f89ed11ee 0xf140c3868904ca 0x13c06080c50d9a 0x1d842db81350e36))))))))) (q (q (q (q (q (q (q (q (w 0x1e2413980a70c12 0x39443c8047032a 0x96c01381e501e6 0xb340174027841a) (w 0x1104088845e808f 0x2260bd8b00809f 0xba053c30b005d 0xb9c2b640c58592)) (q (w 0x4461328ae481cb 0x7c209ac4a912e1 0xa743b841e58d7a 0x8364cb802e83e3) (w 0x1c2c017831f00c9 0x1572032c19b1546 0x231c017419b900e 0x9b6136802e84b7))) (q (q (w 0xd920cdc5530335 0x139449340e781ce 0xb1c01742738726 0x9ee18a802e84f3) (w 0xba0d1c1a3005d 0xb3c01741998332 0x9fe144802e84fb 0xba144c28d005d)) (q (w 0x1f14017428d8f86 0xa2e145802e8577 0xba15bc2b7005d 0xa44017428f851e) (w 0xb1e3e3802e8523 0xba075c27501d5 0x34401740e381c6 0x336066802e81a3)))) (q (q (q (w 0xba06ac0d5005d 0x3a401742838506 0xa16142802e81d3 0xba162c2c5005d) (w 0xacc01742c98596 0xad615a802e8567 0xba134c269005d 0xc0c017426b84d6)) (q (w 0x67e0cf802e8597 0xb620d3c1a7005d 0x9d416d42cd84ea 0x6a613a81a8859f) (w 0xba140c281005d 0x22bc01742d18632 0xb6e461802e85b3 0xba171c897005d))) (q (q (w 0x25b401742e7916e 0xbd649b802e85df 0xba17fc37f005d 0x252c01743038c2a) (w 0xc364a4802e8617 0xba18ac995005d 0x26a401743178e0a 0xc7e4ea802e8633)) (q (w 0xba197c7eb005d 0x286c01743619372 0xd96502802e86c7 0xba1b9c605005d) (w 0x2974017437f959a 0xe2e35e802e870b 0x200a1c8c915005d 0x260c01743a184ea))))) (q (q (q (q (w 0xe9627a802e8747 0xba1d6c8cf005d 0x28bc01743af905e 0x3ee13a80fa8773) (w 0xba1e0c6a9005d 0x201401740d981b2 0xf1e3d9802e8787 0xba1e4c993005d)) (q (w 0xd2c01743cb963a 0xf3e381802e8697 0xba1e9c831005d 0x25cc01743e1952e) (w 0xfa65b6802e87cf 0xba04cc2750131 0x13401742bf857e 0xfb6301802e809b))) (q (q (w 0x17820fcc1f9005d 0x9401743ef84ea 0xfc648e802e804b 0xba143c275050d) (w 0x25bc0174295852a 0x94e129802e87e7 0xba16ac2d5005d 0xe540174045808a)) (q (w 0xbae175802e872b 0xba1ccc399005d 0x9d419240d381a6 0x1e603c802e84eb) (w 0xba0efc1df005d 0x2c5c017401f803e 0xfee491802e864b 0xba150c2a1005d)))) (q (q (q (w 0x1cc01743fd91a6 0x63e0c7802e80e7 0xba010c021005d 0xdec017406d80da) (w 0x6760ce802e86f7 0xba029c053005d 0x55c01742418482 0xbe073802e82af)) (q (w 0x39e007800b143d 0xb2e13582cb051d 0x1ee200dc01b03cd 0x16a40cb41e7955a) (w 0xd5c43c87928803 0x1534202c793073e 0x28fc5468316880f 0x9b405f440981c2))) (q (q (w 0x276c12688e0817f 0xfd41ff809c8817 0x15141c184c5079a 0x102c4ed824d0876) (w 0x277c075409d94ae 0x111c2278545087a 0x3a075c09d0706 0xde44ae8067157a)) (q (w 0x2eac2a2843b0742 0x3ac1c184471252 0x3c20d81c080cf 0x19c16a823c81d7) (w 0x109c06441c18706 0x151419740c981d6 0x3240e040eb87d2 0xccc03380eb0706)))))) (q (q (q (q (q (w 0x153434440678706 0x3ae12789528193 0x7060d581b1169d 0x1dc211ec9411349) (w 0xda4576424d80ce 0x83a0f8c77103e2 0x122c5348449016a 0x2b6c0f8829b04a2)) (q (w 0x49c0f040b58872 0x3a20f0c5fb024f 0x44c30b81010a9e 0x2bb43e487090236) (w 0x1254248871d0da6 0x1944331847d0926 0x49a080c0b50aaa 0x179407685fb15b6))) (q (q (w 0x1a4c05a85550cb6 0x406080843903ca 0x3b4080848b03c1 0x155432d85e50872) (w 0x2b6c0f28693016a 0x2d621c80dd10c6 0x8da06ec5a514fd 0x68c14740b5816a)) (q (w 0xe8c03f89d88203 0x84410687108227 0x5f4389411b8a9e 0x2d608d86b5016a) (w 0x1c4405a838b0d25 0x2e9c05ac54f0422 0x2d42ab87188237 0x46c03287130b6a)))) (q (q (q (w 0x54a032c0b50e32 0x1b4205ac07f01c6 0x16cc291411b8b66 0x100c591411b8236) (w 0x113c37a806c824f 0x68e15080e1054a 0x194035805f0ee9 0x9a41e982a680d7)) (q (w 0x7c6033869e83c3 0x95c35080d31069 0x95c41a86a081a7 0x29ec4a386a2841f) (w 0x1a6452f890d0506 0x23c003800d04d2 0x95c35080d3041e 0x15fc2d680b281a7))) (q (q (w 0x141c175833b12be 0x153435540b3866a 0x2cc43382ea841f 0x84613c84088167) (w 0x19201dc03b120d 0x29c14841f583ea 0x67e0cf8064846f 0x334128c26d0511)) (q (w 0xa0e175831884f3 0xd2a14dc26b05e1 0xa863fc83a31486 0x1b2a152c5430515) (w 0x1b2a0b5c6e702d6 0x19c3c042f18a9a 0x18e03180648633 0x1d0a197c1b1077d))))) (q (q (q (q (w 0x27439f43338b72 0xcee00287da866b 0x2c44ab83ff0a75 0x2c62d382f70a2a) (w 0xda6252849f0c65 0x58c0af80911571 0xa9c0db82e682bf 0x28a1c1c2b304d2)) (q (w 0x8cc36d807f00d2 0x1994153810901fe 0xb9c1a483030706 0xad4177826904f6) (w 0x19c415a826907e2 0x160414983e105de 0x8a421780a88743 0xefe041802f012a))) (q (q (w 0xabc18e813515fe 0xe721e6c35104d2 0xf8603d89210a4e 0x193c03d81130739) (w 0xf3408a810f0796 0xe8457d866d128e 0xe760c181770316 0x4340398395041d)) (q (w 0xc21d0c39d0d46 0x227c1074031885a 0xadc15543cd8526 0xd3c2a681cf0d56) (w 0x25fa1e6c269079a 0x1aac16d82b70412 0xd242a6827b0102 0x9744ac420984d2)))) (q (q (q (w 0x224c00743e98102 0xa6c09e80dd086e 0xb9c1f488a90406 0xabc01c803f0386) (w 0x1a3413483cd0412 0x2ac210810a827b 0x11b451e410b8322 0x5043b781fb045e)) (q (w 0x284216802f029a 0x1ffa050c08f001a 0x28405280830ede 0xdc050c08f0216) (w 0x4f4346803d807a 0x16042ee81730cda 0x1a8c1d0868f02d2 0x9ec482410b873a))) (q (q (w 0x5365d5864e8283 0x42c0a6820d1205 0x16042ee86a3027a 0x19b40b4868d073a) (w 0x42e1d0868f02e6 0x80c32780bb0535 0x6dc0a082c7054a 0xf4c0f082bb0706)) (q (w 0x4f6159868d0796 0xd2412a819904a5 0x4f40de805f054e 0x5cc336810b0566) (w 0x9a41d0868f02d2 0x9a40cc839080bf 0x23b458f410b856a 0x1d432e83df04c6))))))) (q (q (q (q (q (q (w 0xc0c15380ff0392 0xe74134810b0692 0x17c14a82b505de 0x19f40b986da8217) (w 0x3fc066806c827b 0xbbc1ac81c9027a 0x1b602f810b052a 0x3361dc81e30785)) (q (w 0xeb436d410b856a 0x19c4085810901fe 0xad4177817f02d2 0x1bba085c06d00be) (w 0x3fc08480130dea 0x177c099810987f6 0x33402f810b056a 0x17e02f82b500da))) (q (q (w 0x58c1e0809511c9 0x1ac4100849b06a2 0x160413482930112 0x1b602f817b02de) (w 0x39a066c7f70445 0x33424684970062 0x8cc11a825b0dce 0x7f40e78a5b069e)) (q (w 0xd3c017403184d2 0x6fc017c3490102 0x7f40df8031055e 0x17c0b7826900da) (w 0xe401f80a08063 0x6fc018802f055e 0x1b402f826903fa 0xa3406886da805f)))) (q (q (q (w 0xaac18183d3037a 0xbc15983c1101a 0x17c0b7826900da 0x4d41df8632805f) (w 0x1b841a889bb063a 0x9a401786c50d02 0x5ec0b78189030a 0xa8c1c2402f80be)) (q (w 0xf82018cb3304d2 0x40201fc0e30746 0xc401f834b05ce 0x1b8459980e304d2) (w 0x19f2018c6c50d02 0xf54005403f89e2 0x126c2d280dd130a 0xc408a810f007e))) (q (q (w 0x6240b7817b005e 0x2e1a8805f030a 0x11bc07384971745 0x47405d80bd14de) (w 0x83401e89030db6 0xbc018800b037e 0x6140c4816f02f6 0xbc2005c05f0242)) (q (w 0x1ac408686cd072a 0x5ec01780310016 0x17c0c2818902de 0xbe2a680728017) (w 0x1a3a005c0450015 0x1a32018c17b02d2 0x1a8a018c03105da 0xf657d86e102de))))) (q (q (q (q (w 0xfe4a38b7d0d45 0x1b6c0bf80690ce1 0x1a4337405f8d62 0x17c0b481730026) (w 0x4b451f813301fe 0x259a009c2b501c2 0x4e15a801301c2 0x4c1ad82b50259)) (q (w 0x4c0a182b50212 0xad4009835b0266 0x17e15a83c68027 0x5bc12b820d0d41) (w 0xf9c374406d8026 0x30a036c06d0a9a 0x24240ec40a18072 0x196c01185f30146))) (q (q (w 0x8a4226855506f2 0x93445e81ab0466 0xa9c4e78065149e 0xd340c981150706) (w 0xa24171828b124a 0x86404783630956 0x834036801304d2 0x19b40c486808047)) (q (w 0x6140c586a280db 0xb6c41f89588147 0x34417380810cba 0xc2c589834701c6) (w 0x1e7c12d83c70556 0xdcc58940bb84d2 0x2ec0c486ab04b6 0x1b401e80230016)))) (q (q (q (w 0x193a051c0130146 0x9a405dc3cb061a 0xe1459940bd8286 0x45408780bd0312) (w 0x4c134803d0146 0x25403f83b6807b 0x28c47f8b3c8147 0x2f41348362817b)) (q (w 0x1b9c0b786aa817b 0xf405e88ff0187 0x2ea011c0130046 0x5cc3478115021e) (w 0x50c00982690cda 0xe1433e403d8046 0x6140df8115021e 0x8e1348023007a))) (q (q (w 0x8c005808f078d 0x1b2c0bd86aa8047 0x2a441f82d8807b 0x57424c8b1b010a) (w 0x2c4c08a800d05d2 0xaaa042c091068e 0x2141ee80870072 0x24408a800704d2)) (q (w 0x82c10b80a8800f 0x2240488437000e 0xc4589803f02f6 0x862003c0130046) (w 0xfc00380858e2e 0x1e00980230062 0xfc00388ff0079 0x45415d80130046)))))) (q (q (q (q (q (w 0x1e00980230062 0xaea043c0030d85 0x153436680870232 0x5ec00980230062) (w 0x21c1b282fe8113 0x9a40bd80890e2e 0x8c01f803106b2 0xc404280070026)) (q (w 0x1e0098023007e 0x8c003855d0079 0x153401e40078026 0x8e0098007056e) (w 0x8c3668717010d 0xadc01e803f02f6 0xf40428013000e 0x1c15b8013007e))) (q (q (w 0x1c15b820e8047 0x34c03940858026 0x4c1ac86ab010a 0x8a042c007056e) (w 0x9ec05a4089874a 0x1dd205dc15f0b8e 0x285c17380b50142 0xabc05d8b410106)) (q (w 0x542050c43704d2 0xb9c040812502b2 0x2ee21b834d1626 0x2ec05a8b3d0141) (w 0xedc0418b408143 0x10dc1738061012a 0x4dc068814e817b 0x2ec05e80a1019b)))) (q (q (q (w 0x23c0a740a18d0e 0x4545dd800e8177 0x2f41ba8520817b 0x4ec04781530106) (w 0x2d606680b50176 0x2c4c040808f02a5 0xde42a540b5816a 0x3c5cb80e50022)) (q (w 0x28c24c848f0106 0x2c4c0308095076e 0x10dc134827b05ce 0x2c0118089016a) (w 0x1c15b80a10192 0x22404281850046 0xb9c08f89ee8023 0x64c0d5828f0596))) (q (q (w 0x17cc33182dd11f2 0x1e040f4865b0ca2 0x194134808f00ce 0x8c15b879f0566) (w 0x1e8c009818500da 0x62400380110016 0xd743984061810a 0x1e7c00587a300c2)) (q (w 0x62400382b70022 0xa14584400b810a 0x140c040825d043a 0xb44127822703f6) (w 0x11f44a982b70f3e 0x61403680230016 0xadc008879f0026 0x2e0428189000e))))) (q (q (q (q (w 0x1e7c0058045171d 0xacc04281890022 0x30a005c007056e 0x1c15b800b0a9a) (w 0x83436f40118026 0x5bc00886e90006 0x2c01880c3010a 0x1e0098007056e)) (q (w 0x2c1a005c0030e81 0x18ea008c05d01b6 0x36c5d5844f071a 0xfac23c40118022) (w 0xc43c86be8027 0xf7c1f283db0c46 0x18d41ba8a528047 0x10cc03240238046))) (q (q (w 0x11610887a48063 0x442030c49506d1 0x29c00d406d885e 0x21610881a28037) (w 0x157c044c2d700c9 0x2861308064812b 0x192051c2c100c9 0xb1403240b585a6)) (q (w 0x2f613180648177 0x192064c24b00c9 0x1bc032407580ea 0x3460dc806480df) (w 0x192069c1bb00c9 0x11c03240e38592 0x3960f68064808f 0x192073c1eb00c9)))) (q (q (q (w 0x74c0e5406583de 0x4060e981a881ff 0xb7a084c1d304cd 0x74c03e410b83a6) (w 0x4360e982cc80fb 0x1322087c1d3059d 0x15440114111833e 0x226044855c8047)) (q (w 0x3fa08ac09d0ea5 0x2ec01041198462 0x2a8c43c8760823b 0x1a944788758823f) (w 0x144124125804e 0x13f41c484cc826b 0x11f407685c6826f 0x298c3df88870e92))) (q (q (w 0xd4054413b8726 0x23c11b4035815a 0x7600e807c8153 0x2b608180fd0475) (w 0x1572081c0470ab9 0x10341a940b5816a 0x13ec1128aa1095a 0x5062d48094827b)) (q (w 0x28e20a1c0a30ab9 0xec0c6414d8872 0xea0a7c0270872 0x5043d04037806e) (w 0x221201dc19b0aa2 0xe6402f86e101da 0x1e8c478875701c2 0x3b4299405f9106)))))))) (q (q (q (q (q (q (q (w 0x17c3a180e1025a 0x2743c0803b04fa 0x24a02fc0270f32 0x1e641c984e90652) (w 0x154402f4151804e 0x17c3a787a080bf 0x220c3d181510e86 0x1d5c01d809d0f02)) (q (w 0x108c156403b91e2 0x1144075405f8982 0xdba01dc03b0f3e 0x209c260829d0482) (w 0x1040b240eb89f6 0x45c2b48465027e 0x26f41a2830f07aa 0x3600686e91016))) (q (q (w 0x1122020c1550789 0x45e21c854f033a 0x39a09fc0670459 0x8ec10a80d1006e) (w 0x9fc074854304d6 0x86c05d837b0522 0x34c59f40378142 0x142c084853881a3)) (q (w 0xac08040e98a52 0x13f40cf84cc8057 0x22941cd410989a6 0x1d2a0a8c5150602) (w 0x9220aac7a90bb2 0x56625e891b16b6 0x57640984990491 0x8e031806f0045)))) (q (q (q (w 0x922037c03b0f19 0x38c204415f95ce 0x5fe280824882cb 0x169406e83d50491) (w 0x25e04b824881bb 0x8a0c6c06f0d45 0x1a6207ec13301fa 0x27a099c9b702e2)) (q (w 0x9ac456409f80fa 0x1ce410886968323 0x253c0f981188333 0x44c034815e8233) (w 0xe043b682488227 0x1920afc5150b4a 0xc1c4a9419b833e 0xbe2a7802e8347))) (q (q (w 0xc1c03981890ec1 0x3408b40738a9e 0x11411e80410b4e 0x15342a780730b02) (w 0xebc41a400d8346 0x10e454e82a90a9e 0x37c11d400d801a 0x127408482488083)) (q (w 0x1162a7800d0946 0x2852039c1890265 0xba06fc08f014e 0x128c24e8249052e) (w 0x74004402f801a 0x1b40418035013e 0x19c4358842f04ca 0x9240be817100e6))))) (q (q (q (q (w 0x160401781870242 0x34253849d0946 0x1a8a004c045076a 0x34249800903ca) (w 0x1b1406f8680803b 0x5bc0b3816d0eae 0x24370801d0a9e 0x127412484a70926)) (q (w 0x1b02004c00d0946 0x153c269831f02fa 0x128c24e8009005e 0x92421c8819001a) (w 0x7600684a3093a 0x9240048ab50f01 0x124c00e84a3093a 0x25c0554009801a))) (q (q (w 0x108c124400d95ce 0x2f4573800d003b 0x460088678805f 0x14fc28f80af0491) (w 0x3ba01ac53d0a6a 0x134a022c307052e 0x111c4d782b9151e 0x5dc373843914d2)) (q (w 0x2e424e817e80db 0x532039c25f0fde 0x20e1f7827515b6 0x1162a880450f71) (w 0x131204bc1830d95 0x1f6429f8aa50056 0x1b443c82b08057 0x20a04fcabb0aa2)))) (q (q (q (w 0x9c21c883514d2 0x15740ba85568107 0x21e41828a5305ca 0x1b6036809f0106) (w 0xae2d484fb0055 0x562041c06d0685 0x1b43cf809f8b5e 0x1b6041836d0106)) (q (w 0x1ce40d282e50db1 0x237455187570d32 0x20e43c806d14a6 0xd63ec84fb0069) (w 0xaa041c0830609 0x1b4039876303ae 0x1cc01887628157 0x2362018c06d0156))) (q (q (w 0x20c03680311546 0x1d7c18981348063 0x5f4365407380da 0x1aac3cf80730107) (w 0x158c01a40738062 0x1cc1b640358fb2 0x46c1b640318062 0x1b603680738ebe)) (q (w 0xc601880c70609 0x1afa055c5bb02b1 0x1143dd40af93b2 0x2e60c58686808b) (w 0x1b2c355817d0f3d 0xdb413885aa818f 0x1d7c355879f018e 0x31e3cf86ab0312)))))) (q (q (q (q (q (w 0x2b8406fc36d013e 0xe5c3f040ef933e 0x1afc077813d09f6 0x1d7c002833b10d2) (w 0xdb406f84390b02 0x25c3af80ab008a 0x114036879e808b 0x8a022c0df1576)) (q (w 0x1b6098812d0196 0x32e0a38a4b0ee9 0x37e0d7822103b5 0x1d82027c04f0c9d) (w 0x7d205ac879016a 0x2362077c0e50302 0x154408f410990f2 0x4264788108822f))) (q (q (w 0xfe407d80a501d1 0x140443984470afe 0x36c47880270b52 0x60c36640a58892) (w 0x36c052855101d3 0x2a3c0d0800f0892 0x10e4483814d029e 0x41c0448109004e)) (q (w 0xe3c049400f8296 0x5dc371409388c2 0x4b62a8814481f7 0x4b2098c1770dad) (w 0x3e007810910f2 0x1840d080a5067d 0x218c483814f151e 0x22408380270872)))) (q (q (q (w 0xec40494061801e 0x13a419687430066 0x1e64370875711d6 0x10e454c87a30f02) (w 0x18404488f1004e 0x1c2007c883001e 0x2ca41e88129070e 0x1a243668077086a)) (q (w 0x21e42a8818b0306 0xc41a18117001e 0x20c3cf400f808a 0x1d7c355811b04e2) (w 0x107c25d403186da 0x5c4355403387b2 0x1e7a018c0310dce 0x2d82018c03100e6))) (q (q (w 0x1f6c29a853d10e6 0x186035802e808b 0xc2035caad0f75 0x3c435f4071807a) (w 0x16bc0198b5b1682 0xc43dc80710186 0x112018c551018e 0x1ee4002822509f6)) (q (w 0x2c22002c5510ebe 0x541dd403387ee 0x1b24300861904ee 0x13b444540158726) (w 0x22840d985eb0c86 0x543d384e1071e 0x11341be80650326 0x6d411884110876))))) (q (q (q (q (w 0x7fc10f87f9005e 0x2f458480750066 0x11fc090818b0d0e 0x3e407a80ed0526) (w 0x1b2c3dc80db0c12 0x1d4437387870306 0xd640078793095e 0x5601887bb000a)) (q (w 0x23dc011802f0171 0x36c00a82f30672 0x1d4437381830d96 0x1eec002800f0f26) (w 0x40441340158062 0x36c5848a4b03f6 0x2b8c08787a70172 0x1b9c0c186cb002a))) (q (q (w 0x1e1c304875101da 0xa4c3c983590062 0x3c3dc87bb000a 0x10200ac55100ce) (w 0x60c0024023819e 0xce03488c0805f 0xa1c12e8ae7015d 0x10601880db16be)) (q (w 0x102022c34d0a61 0x56a020c00506b2 0x2c4c10180910272 0x10403f80810eea) (w 0x12ac01980451612 0x1b9c343810501b6 0x1d2401881770316 0x14257800f002a)))) (q (q (q (w 0x79a002c02f0d96 0x2c9a002c0050aa2 0x16941d38b5b1026 0x1e7c12c836c802b) (w 0xe4c1974005800a 0x2d4c539402f89d2 0xd5a018c5a516b6 0x106002800f10f2)) (q (w 0x1d6a022c09d0131 0x1aba032c6a711e2 0x1a5a034c76311e2 0x1143d44071866a) (w 0x1ab2022c005004e 0x10143504073813a 0x1b607e806c80eb 0x1d4a039c0730f11))) (q (q (w 0x1a3a03bc69f11e2 0x267203fc6d911e2 0x28c2ac40818c7e 0x2a8c03387528107) (w 0x154405a80048123 0x266033878a8127 0x12051c0670e7d 0x183c0ca40a58aae)) (q (w 0x2942d485510e96 0x235400280410126 0x140a18005014a 0x115c13886e2814b) (w 0x9c436b40af8eb2 0x2bc2ec87390d72 0x2be0be81710242 0x9c057855102a9))))))) (q (q (q (q (w 0x24402080a5000a 0x19341244091800a 0x2be5ad881302ba 0x2a8c08688ff0ead) (w 0x29409080050122 0x1e6451883a88123 0x6240908359021a 0x1401380a50122)) (q (w 0x1d0c5188194816b 0x62405a85d90aa2 0x2940488359021a 0x2d600280410242) (w 0x140138a1d0751 0x10405b80a28173 0xd6408680b50172 0x10605280910242))) (q (q (w 0x1042a88a1d0329 0x2940488359021a 0x1ae2020c0050242 0x27dc04c409182c2) (w 0x2d4551810d0082 0xaf409080a5000a 0xc6c0154041800a 0x13ec00285a90afe)) (q (w 0x10405288cd0057 0x28c02088d88147 0xcfc43c80048083 0x10600280410147) (w 0x624051c0a30009 0x2a643c040418082 0x16d405740a580ce 0x9c44187aa815f)))) (q (q (q (w 0x1b606d806c816b 0x1a345a380c90069 0x219c0208005012a 0x24c00280950306) (w 0x1b407440358082 0x16a402086ad0622 0x24c01a8551000a 0x2540418696806b)) (q (w 0x16dc19e873880db 0x1fc1c985cf00da 0x10403a812500d2 0x1d12034c005001e) (w 0x1eac37188eb0ea2 0x182203fc0270d4a 0x1d404a806d0a3a 0x1b6002800f0082))) (w 0x20e37487510e95 0x16a443f88eb0aa2 0x3c020807500da 0x6d800a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51510160965147787008143367013698682896),(1,16979533911),(2,16643981365),(3,12281454644),(4,17114521721),(5,1139528365683712054),(6,65894131807252909323853960),(7,14429388853),(8,6715331001492959576080),(9,262472305979671135590703185948),(10,1148554259522117752),(11,6789090951236795219984),(13,62871669760841433184608308),(14,119860794851473),(15,138548733771828),(16,76170222711481077169332276),(17,10268876934),(18,1040439826086699060),(19,2040039),(20,1687700),(21,1139497025441013801),(22,738676660283441285),(23,255041945181172799619887079432),(24,1148554259522003064),(25,9150274191577006022776),(26,716138317959569448),(27,77380587476217597977329704),(29,123155570753623),(30,1116978479696379969),(31,123155772538945),(32,8053497881),(34,60753097768653432214167576),(35,136901613223976),(37,4685909891718998056985),(38,129757539770420),(39,67103315804719526932676632),(41,15503564852),(42,9150485859658302169097),(45,1400689310483095607),(47,77380034145960678720454801),(48,614084151809489374495202279464),(49,84121834545192),(50,136896378830872),(51,201),(52,76772619257128336566427688),(53,139104864944248),(54,47757255888257860587921448),(55,123159664861280),(56,100060390408216),(57,138546787188760),(58,117655797940248),(59,1121506263210393624),(60,101167016222772),(61,140202430685341),(62,7379382251952721133609),(63,9372067472619931885592),(64,15680200893643912306729),(65,9297978755151737880663),(66,12282175540),(67,1139528363938881564),(68,16711360552),(69,1139528366891671624),(71,10537312308),(72,75262753542985515677433884),(75,1116978477548707905),(76,17046683720),(77,8301967165713808564359),(78,1646745),(79,16980386007),(80,12953460776),(81,8053850165),(82,16710893640),(83,106115556941876),(84,869295894159401012),(85,15101255873),(86,87421443301508),(87,16711950495),(88,1148544912935420097),(89,869299743725125656),(90,16711139430),(93,106115287646248),(94,11879456808),(95,5866771763054439981108),(97,1116979579208007745),(98,136902151184436),(101,41209800226411852443926134648843935864),(102,846764151657357364),(104,127008761045032),(105,127005338427432),(106,10000425012),(107,8781690634858846077128),(108,1139511321576022068),(110,1148541613729366175),(111,945875655210623438293335089160),(112,10268876852),(113,101715093651496),(114,828759099600830504),(115,6789194543930004275240),(117,139103724822580),(119,69520023849412203543560232),(125,1035914782559707201),(127,819750800901324841),(129,16710533160),(133,9150449853405433364521),(136,124257967702056),(137,5172554243986907218714792289148980),(138,105563384512576),(140,1148544911391768617),(142,76170222711448091618607144),(143,16711123008),(146,136896043286552),(147,127008761323727),(152,819742000110116918),(154,139100838363200),(155,1679524),(157,465547487504681314626225060976029596196889),(159,1135033558257049705),(160,139104932274216),(164,77078282130749906077515828),(168,9445881521648483180752),(170,623991299749632836744430034969),(171,1067469123385524276),(172,17181712599),(175,140203236532430),(178,10268082216),(181,1116979579476443233),(198,123159664394264),(199,16711688244),(200,1017933926738911284),(202,138555176222816),(203,140754199715892),(204,819690320177823768),(205,792724803009544232),(206,1134989028707237940),(207,11073388584),(210,572010482681241625),(211,11074052148),(214,1139528366354800704),(224,74962182358064795186700327),(226,4464440867097980248089),(230,4685968447312595968073),(232,139104194666704),(238,89464311009554755215458329),(239,14698094644),(244,206716306792489),(248,10201137176),(249,17114652807),(250,828759099466383400),(251,106115288719412),(252,12349120564),(257,12483674284),(259,1010196854899879905402200621122),(262,14429691956),(263,136349643415576),(264,12953264180),(265,106115154288692),(269,139101174472756),(274,16980123825),(277,1116998268758007833),(284,572008833883758614),(285,9798992004),(287,136902620020800),(290,869292045533159572),(291,1139537163924217958),(292,14631420108),(296,828752501322965044),(300,2072801),(308,12282388532),(309,12550823988),(310,12013690932),(311,136899399221272),(312,139101174227101),(313,4464575984432985858073),(316,828752501658509364),(317,103915459944500),(318,136901614051380),(320,103916265316404),(321,106115154231348),(324,828760198978109492),(328,846777896022474804),(334,15503909071),(335,31133049917342388060495894),(336,77076695562125935207579700),(344,1134990677303369793),(346,101717107744820),(351,9445872506201481707572),(360,139100905775156),(362,13154541620),(368,1794196),(371,103915527053364),(373,106115691372596),(378,115461875507252),(379,17114652870),(380,140754199961753),(381,1135044007576961048),(382,12349317273),(388,1679508),(394,14094147636),(395,84121633194036),(396,15033172040),(402,950360687451996212),(405,15101173953),(408,16710631448),(409,9187347844602723565622),(411,106115691282591),(426,77078245336349749439611014),(432,869298640253255708),(440,1491011),(443,109411205955716),(445,103365100068916),(447,869281050081263668),(453,14429659188),(461,9408970011955728621740),(463,16711360564),(465,9408636702147627589684),(468,138553900974133),(471,109411407282228),(473,140752589611167),(484,869296436532379672),(487,123708011634740),(491,15053020595190753755202),(497,12618144960200965808201),(499,139100570230836),(502,140754468323380),(505,136904298733620),(510,16711606324),(512,139104932274228),(514,117658012811350),(515,117658012852310),(516,12349284404),(519,72241841050086835198615702),(577,1144031963700273247),(617,14631420101),(658,1139514613868953628),(665,3800421132487614603286),(710,1153061709118496990),(714,38387859353261304466300969),(736,11437553313091718209561),(741,1842008532686258180),(748,3800421132487614603289),(754,3547417),(756,1148557008704381135),(759,16980582625),(761,3547433),(764,15237582615368918556697),(774,3547447),(775,4685909891719199383577),(777,3547457),(781,3449161),(791,188570405363750),(810,210560637919270),(817,3383679),(868,1860043277261791305),(936,69824827285535),(1001,1720444883153903647),(1007,2056340),(1009,3468379737512246435871),(1011,689133764974657566),(1020,936844940431990920),(1042,17181941948),(1043,16980435108),(1050,1761428),(1065,227055460081686),(1070,1121498015665127448),(1075,138548666081304),(1077,1396185707835744294),(1084,2072825),(1087,711652310518341656),(1089,2089209),(1100,3514711),(1101,2810167),(1104,572008834085085222),(1141,16711606425),(1146,16711139452),(1147,986391683158745236),(1151,16711950520),(1155,14430027926),(1172,1286277),(1228,89464975227449398050234376),(1231,9150589481488032718968),(1239,9150553421901131186296),(1242,9298127387684947132540),(1249,84628017435285879810891796),(1255,108312969494662),(1263,1851525),(1264,11437553330685045162015),(1265,1139540459775164573),(1266,227053312335894),(1270,1153027620231151761),(1290,923341288241266833),(1297,12101960372664677203976),(1300,12102005474083973177412),(1309,828749752879423623),(1316,15839584420),(1318,15839584452),(1321,1761476),(1329,1540278906014588953),(1336,16980590817),(1337,140752589668497),(1349,1761413),(1350,1253509),(1356,2040033),(1360,14899929223),(1361,2040001),(1362,16980394148),(1366,2089213),(1367,14093884482798926438455),(1369,130857387704455),(1377,101165338624023),(1389,1761481),(1393,314467903397401870129397424169),(1395,923334691171475592),(1429,130857387704391),(1436,141302344679488),(1440,9150598493085333971064),(1442,9150337241971252297848),(1461,9150296695277598728215),(1473,1121496923200757908),(1492,139098422444056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1bac47587e30e99 0x1fc1c9806d0d5e 0xd40348483000a 0xd6007804100ea) (w 0x1a62a8811f0009 0x10401581830d19 0x104034803510ce 0x60c01586c680db)) (q (w 0x140138069006a 0xae00280270752 0x2b8c00881830d71 0x3c02080750316) (w 0x28ec0118b828023 0xbe416185a90d12 0x15440c580050022 0x1b403480350056))) (q (q (w 0x1401380fa8023 0xae020887e8047 0x142d482f90261 0x1417d808280db) (w 0x1544007804100ea 0x8c571802b00da 0x1d403480350022 0x12008c00f0082)) (q (w 0x220c008855111ea 0x11fc04c4011800a 0x7c40a080728047 0x442a880050082) (w 0x10401180748057 0x1041374023801e 0x2a8c08a4035800a 0x1143c14069800a)))) (q (q (q (w 0x10403a8005004e 0x228404c400f801e 0x3c01581b10022 0x44011803500d2) (w 0x16a417c8070801f 0x14008800f006a 0x23ac3a540118082 0x1401a800f0022)) (q (w 0x28c00288830aa2 0x3e12387a8800b 0x241a008c0870d99 0x48c0e280ed071e) (w 0x20d452980c106fa 0x243ca402380b2 0x2c3a5402b8f7a 0xd623a82068017))) (q (q (w 0x1e52002c54f0009 0x1632020c06f04b2 0x57c20f849702a2 0x285412440458b4a) (w 0x14200406991ee 0x1c6002838a80db 0x4aa039c4eb0b29 0x1f9c00280e1004a)) (q (w 0x3c2608a4d009a 0x104005817700e6 0x6b420482b509f6 0x59404e808b0422) (w 0x14038801f0006 0x1065568796804b 0x1c400f8003004a 0xb442be4025800a))))) (q (q (q (q (w 0xb440ab404d800a 0x59203fc005009a 0x10043c34087800a 0x2acc4e7408b800a) (w 0xb444f180cd0a32 0x209c5268097000a 0x1e9c37384c100a6 0x22c571875109f6)) (q (w 0x22e0028087013a 0x22c3a480d9012d 0x1aa045c00500da 0x1ae202808b00da) (w 0x1eec14f85e90f4d 0x1b9c3a880f7064e 0x1e1c03f87490136 0x1f7c5468317010a))) (q (q (w 0x17bc014844f0892 0x384043806b00de 0xa60028405013a 0x9401488790ebd) (w 0x14108801f00e2 0x80c0028190803f 0xa74068811109a6 0x9600284c100a6)) (q (w 0x92014c01f0561 0x1ae3c4813f09d6 0x1e54106817b0d99 0x1b6002801f0d5a) (w 0x22642868b2b14c5 0x130414c860b00b6 0x19c3c48273001e 0x1b4079832908a2)))) (q (q (q (w 0x3a02dc01f0d5a 0x19c3c4804504e6 0x1b422880290f42 0x16c3de801f0d5a) (w 0x3c003800a801f 0x3e002806d08a2 0xe40ce82510475 0x2840fc80e503ea)) (q (w 0x1d8400280bb033e 0x61c000405b801e 0x37c0d8860d0f62 0x77410286510cc6) (w 0x196c2f980591332 0x2ce41d9400183d2 0x170437480010f42 0x7a432d860d0362))) (q (q (w 0x1a2404780688003 0x61c37486cd06c2 0x16600281a502fa 0x1643d08b3902b1) (w 0x1ac00087a9053a 0x1d8435680670f12 0x7c0158795001e 0x1e44da400180b6)) (q (w 0x1d2c134828303ee 0x3c3b087950002 0x9141b54001800a 0x1a22015c005014e) (w 0xac008817914e6 0x1e8423e80c11672 0x17e442989c3066e 0x19443de85e50106)))))) (q (q (q (q (q (w 0x7a402980b10cb6 0x474033878902aa 0x840fb874b01e6 0x4007876108a2) (w 0x6002801f0d5a 0xfc34c85b1006d 0x13ec552853f009a 0xc350819f013e)) (q (w 0x3e00f8001000a 0xfc292817d0ead 0x15f410d804d013e 0x67c27d8aa50a7e) (w 0x3c000801f000a 0x86c01f81ac801f 0x14fc2a283150afa 0x7c12c84fb154a))) (q (q (w 0x14000800f033e 0x7c56d869e801f 0x8600280ea8023 0xae2d8821b1049) (w 0x19c18c81890ea6 0x40088005013e 0x1cc01586988023 0x2435780210d4a)) (q (w 0xf241b34009800a 0x2cc2d882250436 0x1a62010c0050d2e 0x2434b8021000e) (w 0x3c0088001000a 0xbac1b34009803e 0x86112821b03ee 0x155432d85e50045)))) (q (q (q (w 0x14106402389d6 0x4401180088057 0x42c1f34009801e 0x5f436f86c304e2) (w 0x1a842a98293034a 0x82008c0050006 0x2c0c481ad0b62 0xc350800f0022)) (q (w 0x1400f80090002 0x400180090082 0x2c12c878c8017 0x600080030012) (w 0x652001c0050205 0x1d8400087b90052 0x455187b88013 0x7c5d440098012))) (q (q (w 0x411580090002 0x86c1ac81348017 0x147c0e8400f800a 0x158c15f84d3083e) (w 0x16bc53883ed0a82 0x1ee4005879f09f6 0x1ee400780050002 0x600488790002)) (q (w 0x4ba004c54d0ebd 0x8ec03180e70086 0x9ac190838d0416 0xa2417e827905ea) (w 0x3840718291064a 0x140cf80010ade 0x83a005c001041e 0x4005800f8422))))) (q (q (q (q (w 0x1534000400b800a 0x403884068023 0x8600280be803f 0x8e034840f00bd) (w 0x1fe41be8a2909c1 0xb9c2648519038e 0x2743c380230502 0x8401980cb0982)) (q (w 0xb2011c00501c2 0x21aa014c005034e 0x1a420783ab0382 0x1044511402d8526) (w 0x1fe40ea837d09c2 0xd7c2648519038e 0xb4179828105ce 0x12bc2de82930046))) (q (q (w 0xca4000856f0b02 0x32c260809d0f0e 0x8401980290476 0x1e9c365800501c2) (w 0x183430d8ae30306 0x1b9c34380ed0c26 0x8e433586670f0e 0xca4557854d0316)) (q (w 0x404e875108fe 0x116a004c0010012 0x12dc23e8b4116d6 0x1e9c1c981b10c5e) (w 0x92420f87870652 0xc5a011c00503be 0x1426089291566 0x1b9c5a084b68053)))) (q (q (q (w 0x145c01486cb02d2 0x107c04e80110046 0x38418481df0492 0x2600280090076) (w 0x7c00480110ebd 0x3c000820f0016 0x72004c0050002 0x8ec02e82a115ce)) (q (w 0xe8c08980ad0042 0x2e002807b01c2 0x3e002838b00e9 0x76228817700dd) (w 0x1d7c0b980310d0d 0x743dd80050422 0x7600282110ebe 0x105c02b8243005d))) (q (q (w 0x1a1c0058096803f 0x8443af87bb003e 0x1f7c1aa400b800a 0x1e9c17b81f30232) (w 0x1e1c07082930016 0x1bc00e86e70f76 0x54002809d08a2 0x1eec007801d0dce)) (q (w 0x83c00480870022 0x35414440098002 0x2ec054400b84da 0x624004400f800a) (w 0x58a00ac0110f3e 0xd0411989af133e 0x3bc07281f902d6 0x1d7c05d800f0142))))))) (q (q (q (q (q (q (w 0x443cf8293002a 0x14012819f026e 0x15405e819a801f 0xf200ec0050092) (w 0x2ac3af80090242 0x443c9800f041a 0x14005400f800a 0x7d45a280e48017)) (q (w 0x2ec00580a103f2 0x7e3af8005033e 0x1b9a00ac011002a 0xca419387bb01ba) (w 0x23dc03040218646 0x8e002808f06f6 0x9ec14c889b0275 0x484061803d0046))) (q (q (w 0x3cc3c381850d0e 0x24033800f000a 0x540cf81370042 0xeea012c0050022) (w 0x198430c85710026 0x74270838f13ca 0x14ac17982e701a6 0x5ec3438a730046)) (q (w 0x12143738185007a 0x8e43a8847d090e 0x132427c87bb06fa 0x1e9c2608a49008a) (w 0x409b8021004a 0x67c090829306e2 0x3c07987870f5a 0x12bc004801100ce)))) (q (q (q (w 0x4400f8005002a 0x1410686ca801f 0x240be80138022 0x1d7a00ac0110f26) (w 0x4c004817b0156 0x443c980150f3e 0xe41d584e08027 0x108c006401580fa)) (q (w 0x1b9c0c3868704ca 0x3630787510ebe 0xb541cd84c30a6d 0x49c1bb83550016) (w 0x7cc17b81190216 0x5400687bb0162 0xa4c029851713be 0x3c2ec87a70982))) (q (q (w 0xc2417082490f0e 0x24090801308a2 0x14047801100ce 0x13743fc80fe801b) (w 0x5606b8ab3002a 0x146428b82e700d1 0x6143438437002a 0x484149816f0dce)) (q (w 0x114426089df011e 0x17643d3800d0f3e 0x1e1c00780090026 0x56002801100ce) (w 0x14ec23585170491 0x234132843714e6 0x16ec053837f02a6 0x14c4ef80150ebe))))) (q (q (q (q (w 0x4c2ec87a70982 0x19c3c3800f0012 0x44006879f0612 0x27b2006c005011e) (w 0x5e434384370036 0xcdc0be879f0b76 0x1d7c02987510dce 0x1e9c00686cb02f6)) (q (w 0x19c3c380130bb2 0x140088009001e 0x1e7c0bd875f0656 0x2400686cb02fa) (w 0x5241aa40158022 0xbdc08c810b075e 0x543dd80b103e6 0x1e9c22881210526))) (q (q (w 0x3c00480130bb2 0x3400880670f0e 0xe411d4009800a 0x2840fa80e503f2) (w 0x2e002819f0016 0x1d2410880070ebd 0x1400886ab0012 0x240038748801b)) (q (w 0xf3a003c0050022 0x340be879f000a 0x1c3af82130d96 0x1400480110e92) (w 0x1a3c550804e800f 0x19542c387d308fa 0x217435283290362 0x14013855d073e)))) (q (q (q (w 0x3619880068013 0x2a641cf80090d45 0x1400380031516 0xe7c3574009801a) (w 0x24002800d9106 0x1c2a98075000e 0x3e0c186c68013 0x6240bd802b0d89)) (q (w 0x1a008c0071532 0x2a643c640038006 0x2400880070312 0x5f401586ba8023) (w 0x2454c8aa30eae 0x1d52004c011000e 0x440038009031e 0x9f400b4009800a))) (q (q (w 0x6c457189e10d3e 0x2b0c11c4011800a 0x23c00886a504fa 0x11fc0c58329004e) (w 0x14557866b0c1a 0x2b8c0c186c08023 0x3e0138011001e 0x11440078a990319)) (q (w 0x460528006801f 0x1e643a880af0dc5 0x12c01380110bb2 0x1c0018067001e) (w 0x1a007c3290012 0x3c006c005001a 0x17640c480a48023 0x1c00480030022)))))) (q (q (q (q (w 0x3e0078007016a 0x14003839f0d2d 0x2bc3a14011801e 0x3c0b786d70312) (w 0x1a62007c011000e 0x1c04480470016 0x641de400b800a 0x18642f6805103b2)) (q (w 0xf8c040862a8023 0xd4259841507ae 0x143c31b80110b96 0xe4c23f81cd0d92) (w 0x3d407c84e90362 0x1dc0058533001a 0x241b8800100ce 0x1c007812500ca))) (q (q (w 0x2e06286988003 0x8fc2ec818f0eb1 0x1c01380670006 0x140048001001e) (w 0x23fc0cb800a8003 0x14003818d0b6a 0x1d641f987988017 0x8fc001800b0bb2)) (q (w 0x1144003802700ce 0x3c0008009000a 0x5f404886d68003 0x1c39c80c502e2) (w 0x1400780010332 0x439c80c50666 0x60028007001e 0x1400083fd000d)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h16 h28 h44 h56 h58 h59 h64 h81 h106 h108 h110 h114 h116 h120 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543380 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1068 85),(R u101 Z1986 101),Z3563⟩,⟨Z287,Z1325,Z2389,Z3909⟩,⟨Z542,Z1530,(R u120 Z2793 120),Z4011⟩,⟨(R u16 Z792 16),(R u114 Z1750 114),Z3211,Z4105⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),Z2046,Z3666⟩,⟨Z395,Z1372,Z2424,Z3930⟩,⟨Z565,Z1550,Z2849,Z4035⟩,⟨(R u114 Z925 114),Z1799,Z3296,Z4139⟩⟩,⟨⟨(R u65 Z127 65),Z1193,(R u121 Z2106 121),Z3792⟩,⟨Z459,Z1429,(R u121 (R u114 Z2516 114) 121),Z3949⟩,⟨(R Z670 u69 69),Z1587,(R u121 Z2940 121),Z4055⟩,⟨Z972,(R Z1844 u44 44),Z3318,Z972⟩⟩,⟨⟨Z174,(R u120 Z1226 120),(R (R Z2220 u108 108) u123 123),Z3873⟩,⟨(R u106 Z501 106),Z1446,(R (R Z2645 u116 116) u123 123),Z3972⟩,⟨(R Z774 u80 80),Z1634,(R u121 Z3132 121),Z4077⟩,⟨Z1017,(R u101 Z1895 101),Z3432,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u101 Z1996 101),Z3575⟩,⟨Z293,(R Z1336 u122 122),Z2401,Z3916⟩,⟨Z546,Z1537,(R u114 Z2798 114),Z4018⟩,⟨(R u16 Z796 16),(R u114 (R u106 Z1755 106) 114),(R (R Z3236 u59 59) u64 64),Z4112⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2050,Z3719⟩,⟨(R Z403 u80 80),(R Z1390 u123 123),Z2428,Z3935⟩,⟨(R Z612 u80 80),Z1560,Z2858,Z4040⟩,⟨(R Z930 u81 81),Z1809,(R u120 Z3301 120),Z4152⟩⟩,⟨⟨Z141,Z1214,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3824⟩,⟨(R Z481 u42 42),Z1433,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3956⟩,⟨Z705,Z1592,(R u121 Z2944 121),Z4062⟩,⟨Z982,(R Z1866 u108 108),Z3325,Z982⟩⟩,⟨⟨Z178,(R u121 Z1265 121),(R u101 Z2316 101),Z3885⟩,⟨(R u106 Z505 106),(R u85 Z1487 85),Z2657,Z3979⟩,⟨(R u16 Z780 16),(R Z1655 u80 80),(R u121 Z3144 121),Z4084⟩,⟨Z1029,(R u101 (R Z1904 u69 69) 101),Z3505,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1107 85),Z2011,Z3616⟩,⟨Z331,(R Z1340 u122 122),Z2413,Z3920⟩,⟨Z551,Z1541,(R Z2829 u56 56),Z4024⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R Z3260 u123 123),Z4128⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R u120 Z2054 120),Z3742⟩,⟨(R u1 Z408 1),Z1421,(R u16 Z2444 16),Z3940⟩,⟨(R (R Z616 u80 80) u108 108),Z1571,(R u120 Z2905 120),Z4045⟩,⟨Z945,Z1814,(R u120 Z3305 120),Z4158⟩⟩,⟨⟨Z157,(R u120 Z1218 120),Z2170,Z3858⟩,⟨Z491,Z1437,Z2613,Z3961⟩,⟨(R (R Z721 u80 80) u110 110),Z1598,(R u58 (R u57 Z2953 57) 58),Z4066⟩,⟨(R Z988 u81 81),(R (R Z1870 u108 108) u116 116),Z3335,(R Z988 u81 81)⟩⟩,⟨⟨Z182,(R u121 Z1277 121),Z2332,Z3897⟩,⟨Z519,Z1496,(R u101 (R u85 Z2736 85) 101),Z3985⟩,⟨(R u16 Z784 16),Z1659,(R (R Z3182 u61 61) u64 64),Z4092⟩,⟨(R Z1039 u116 116),(R u37 Z1914 37),Z3514,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1111 85),Z2042,Z3652⟩,⟨Z343,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2417,Z3925⟩,⟨Z557,Z1545,(R u120 Z2839 120),Z4031⟩,⟨Z920,Z1788,(R u120 Z3292 120),Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u121 (R u106 Z2093 106) 121),Z3762⟩,⟨(R u65 Z440 65),Z1425,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3945⟩,⟨Z647,Z1583,(R u120 Z2909 120),Z4050⟩,⟨Z968,(R Z1839 u44 44),Z3309,Z4165⟩⟩,⟨⟨Z161,Z1222,(R (R Z2195 u44 44) u59 59),Z3863⟩,⟨Z497,Z1441,Z2639,Z3966⟩,⟨Z764,Z1606,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4072⟩,⟨(R Z1013 u28 28),(R u101 Z1889 101),Z3359,(R Z1013 u28 28)⟩⟩,⟨⟨Z186,Z1315,(R Z2351 u42 42),Z3902⟩,⟨Z532,Z1513,Z2753,Z3997⟩,⟨(R u16 Z788 16),(R u101 (R u65 Z1703 65) 101),(R Z3206 u122 122),Z4100⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z3524,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),Z3569⟩,⟨Z288,Z1326,Z2392,Z3911⟩,⟨Z543,Z1532,(R u120 Z2794 120),Z4013⟩,⟨(R u16 Z793 16),(R u114 (R u106 Z1752 106) 114),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4107⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R u120 Z2047 120),Z3668⟩,⟨(R Z400 u80 80),Z1375,Z2425,Z3931⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,Z2850,Z4036⟩,⟨Z926,Z1800,Z3297,Z4140⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R u121 Z2109 121),Z3800⟩,⟨Z462,Z1430,(R u114 Z2586 114),Z3951⟩,⟨Z671,Z1588,(R u121 Z2941 121),Z4056⟩,⟨Z979,Z1845,Z3319,Z979⟩⟩,⟨⟨Z175,(R u120 Z1227 120),(R (R Z2221 u108 108) u123 123),Z3880⟩,⟨Z502,(R u85 Z1475 85),(R Z2646 u123 123),Z3974⟩,⟨(R Z775 u80 80),Z1647,(R u121 Z3137 121),Z4078⟩,⟨Z1020,(R u101 Z1896 101),Z3437,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),(R u101 Z1997 101),Z3578⟩,⟨(R Z294 u69 69),(R Z1337 u122 122),Z2409,Z3917⟩,⟨Z547,Z1538,Z2799,Z4019⟩,⟨(R u16 Z797 16),(R u106 Z1756 106),Z3240,Z4113⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R u120 Z2051 120),Z3721⟩,⟨(R Z404 u80 80),(R Z1391 u123 123),Z2429,Z3937⟩,⟨(R (R Z613 u80 80) u108 108),Z1562,(R u120 Z2887 120),Z4041⟩,⟨Z936,Z1810,Z3302,Z4153⟩⟩,⟨⟨Z150,(R u120 Z1215 120),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3825⟩,⟨Z486,Z1434,(R (R u114 Z2592 114) u122 122),Z3958⟩,⟨Z714,Z1595,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4063⟩,⟨(R Z983 u81 81),(R Z1867 u116 116),Z3327,(R Z983 u81 81)⟩⟩,⟨⟨Z179,(R u121 Z1268 121),(R u101 Z2317 101),Z3886⟩,⟨Z506,(R u85 Z1488 85),Z2667,Z3980⟩,⟨(R u16 Z781 16),(R Z1656 u80 80),(R u121 Z3150 121),Z4085⟩,⟨Z1036,(R u37 Z1907 37),Z3506,Z1036⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1108 85),Z2016,Z3619⟩,⟨Z333,Z1341,Z2414,Z3922⟩,⟨Z554,Z1542,(R Z2830 u56 56),Z4025⟩,⟨Z883,Z1773,(R Z3262 u123 123),Z4130⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2055,Z3746⟩,⟨(R (R Z429 u25 25) u41 41),Z1422,(R (R Z2456 u44 44) u64 64),Z3941⟩,⟨(R (R Z617 u80 80) u108 108),Z1572,(R u120 (R Z2906 u116 116) 120),Z4047⟩,⟨Z959,Z1817,Z3306,Z4159⟩⟩,⟨⟨Z158,Z1219,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3860⟩,⟨(R u106 Z492 106),Z1438,(R (R Z2616 u49 49) u59 59),Z3963⟩,⟨(R (R Z723 u80 80) u110 110),Z1599,Z3052,Z4067⟩,⟨Z989,(R u37 Z1873 37),Z3337,Z989⟩⟩,⟨⟨Z183,(R u121 Z1280 121),Z2333,Z3898⟩,⟨Z522,Z1500,(R u101 (R u85 Z2742 85) 101),Z3987⟩,⟨(R u16 Z785 16),(R u37 (R u1 Z1672 1) 37),Z3188,Z4097⟩,⟨(R Z1040 u116 116),(R u101 Z1932 101),Z3515,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1112 85),(R u120 Z2043 120),Z3654⟩,⟨Z344,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2418,Z3926⟩,⟨Z558,Z1546,(R u120 Z2840 120),Z4032⟩,⟨(R u114 Z922 114),Z1791,Z3293,Z4135⟩⟩,⟨⟨(R u65 Z118 65),Z1180,(R u121 (R u106 Z2096 106) 121),Z3763⟩,⟨(R u65 Z443 65),Z1426,(R (R Z2485 u80 80) u110 110),Z3946⟩,⟨Z648,Z1584,(R u120 (R Z2910 u116 116) 120),Z4051⟩,⟨Z969,(R Z1840 u44 44),(R u120 Z3310 120),Z4166⟩⟩,⟨⟨Z163,(R u120 Z1223 120),(R (R Z2196 u41 41) u59 59),Z3864⟩,⟨(R u106 Z498 106),Z1442,(R (R Z2641 u116 116) u123 123),Z3968⟩,⟨(R Z771 u80 80),(R u16 Z1609 16),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4073⟩,⟨(R Z1014 u28 28),(R u101 Z1890 101),Z3408,(R Z1014 u28 28)⟩⟩,⟨⟨Z187,Z1316,(R Z2354 u42 42),Z3903⟩,⟨Z533,Z1514,(R u120 (R u114 Z2790 114) 120),Z3999⟩,⟨(R u16 Z789 16),(R u101 (R u65 Z1704 65) 101),(R (R Z3207 u110 110) u122 122),Z4101⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z3525,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1077 21),(R u101 Z1988 101),Z3570⟩,⟨Z289,Z1328,Z2394,Z3913⟩,⟨Z544,Z1533,(R u114 Z2796 114),Z4015⟩,⟨(R u16 Z794 16),(R u106 Z1753 106),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4109⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2048,Z3670⟩,⟨(R Z401 u80 80),Z1384,Z2426,Z3933⟩,⟨Z599,Z1557,Z2851,Z4037⟩,⟨(R u114 Z927 114),Z1801,(R u120 Z3298 120),Z4149⟩⟩,⟨⟨(R u65 Z129 65),(R Z1206 u56 56),(R u106 Z2152 106),Z3821⟩,⟨Z471,Z1431,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3952⟩,⟨(R u16 Z684 16),Z1589,(R u121 Z2942 121),Z4058⟩,⟨Z980,Z1848,Z3321,Z980⟩⟩,⟨⟨Z176,(R u120 Z1228 120),(R Z2222 u123 123),Z3881⟩,⟨(R u106 Z503 106),(R u85 Z1481 85),Z2655,Z3976⟩,⟨Z776,(R Z1653 u80 80),(R u121 Z3138 121),Z4080⟩,⟨Z1023,(R u101 Z1898 101),Z3439,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1105 85),(R u101 Z1998 101),Z3579⟩,⟨(R Z296 u69 69),(R Z1338 u122 122),Z2411,Z3918⟩,⟨Z548,Z1539,Z2806,Z4021⟩,⟨(R u16 Z798 16),(R u114 (R u106 Z1758 106) 114),(R Z3258 u123 123),Z4124⟩⟩,⟨⟨Z87,(R u85 Z1158 85),Z2052,Z3722⟩,⟨(R Z405 u80 80),(R Z1392 u123 123),Z2432,Z3938⟩,⟨(R (R Z614 u80 80) u108 108),Z1563,(R u120 Z2893 120),Z4043⟩,⟨Z941,Z1811,Z3303,Z4156⟩⟩,⟨⟨Z151,Z1216,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3830⟩,⟨Z488,Z1435,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3959⟩,⟨(R (R Z719 u80 80) u110 110),Z1596,(R u58 (R u57 Z2947 57) 58),Z4064⟩,⟨(R Z984 u81 81),(R (R Z1868 u108 108) u116 116),Z3328,(R Z984 u81 81)⟩⟩,⟨⟨Z180,(R u121 Z1271 121),(R u101 Z2322 101),Z3895⟩,⟨Z512,(R u85 Z1490 85),(R (R Z2669 u50 50) u56 56),Z3981⟩,⟨(R u16 Z782 16),(R Z1657 u80 80),Z3155,Z4086⟩,⟨(R Z1037 u116 116),(R u37 Z1910 37),Z3508,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2022,Z3620⟩,⟨Z334,Z1358,Z2415,Z3923⟩,⟨Z555,Z1543,(R u120 Z2837 120),Z4027⟩,⟨Z894,Z1774,(R Z3263 u123 123),Z4131⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),(R u120 Z2056 120),Z3756⟩,⟨(R u65 Z434 65),Z1423,(R (R Z2482 u108 108) u110 110),Z3943⟩,⟨Z618,Z1580,(R u120 (R Z2907 u116 116) 120),Z4048⟩,⟨Z962,Z1818,(R u120 Z3307 120),Z4160⟩⟩,⟨⟨Z159,Z1220,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3861⟩,⟨(R u106 Z495 106),Z1439,(R (R Z2618 u49 49) u59 59),Z3964⟩,⟨Z724,Z1601,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4069⟩,⟨Z1008,(R u37 Z1879 37),Z3339,Z1008⟩⟩,⟨⟨Z184,Z1288,Z2343,Z3900⟩,⟨Z528,Z1503,(R u101 (R u85 Z2745 85) 101),Z3990⟩,⟨(R u16 Z786 16),(R u101 (R u65 Z1692 65) 101),Z3199,Z4098⟩,⟨(R Z1041 u116 116),(R u101 Z1934 101),Z3517,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1128,Z2044,Z3658⟩,⟨Z346,(R (R Z1366 u28 28) u59 59),Z2420,Z3927⟩,⟨Z560,Z1547,(R u120 Z2841 120),Z4033⟩,⟨Z923,Z1797,Z3294,Z4136⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u121 (R u106 Z2100 106) 121),Z3784⟩,⟨(R u65 Z447 65),Z1427,(R (R Z2486 u80 80) u108 108),Z3947⟩,⟨Z654,Z1585,(R u120 (R Z2911 u116 116) 120),Z4052⟩,⟨Z970,(R Z1842 u44 44),Z3313,Z4167⟩⟩,⟨⟨Z172,(R u120 Z1224 120),(R (R Z2217 u108 108) u123 123),Z3866⟩,⟨Z499,Z1444,(R (R Z2642 u116 116) u123 123),Z3969⟩,⟨(R Z772 u80 80),(R u16 Z1614 16),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4074⟩,⟨(R Z1015 u28 28),(R u101 Z1891 101),Z3412,(R Z1015 u28 28)⟩⟩,⟨⟨Z191,Z1317,Z2382,Z3905⟩,⟨Z539,Z1527,(R u120 (R u114 Z2791 114) 120),Z4003⟩,⟨(R u16 Z790 16),Z1712,(R (R Z3209 u110 110) u122 122),Z4102⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),Z3530,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1102,(R u101 Z1995 101),Z3572⟩,⟨Z290,Z1331,Z2399,Z3915⟩,⟨Z545,Z1536,(R u114 Z2797 114),Z4017⟩,⟨(R u16 Z795 16),(R u114 Z1754 114),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4111⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u120 Z2049 120),Z3716⟩,⟨Z402,(R Z1389 u123 123),Z2427,Z3934⟩,⟨Z605,Z1559,Z2852,Z4038⟩,⟨(R u114 Z929 114),Z1808,(R u120 Z3299 120),Z4151⟩⟩,⟨⟨(R u65 Z130 65),Z1213,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3823⟩,⟨Z473,Z1432,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3954⟩,⟨(R u16 Z687 16),Z1591,(R u121 Z2943 121),Z4060⟩,⟨Z981,(R (R Z1865 u108 108) u116 116),Z3322,Z981⟩⟩,⟨⟨Z177,Z1229,Z2276,Z3883⟩,⟨(R u106 Z504 106),(R u85 Z1482 85),Z2656,Z3978⟩,⟨(R u16 Z778 16),Z1654,(R u121 Z3143 121),Z4083⟩,⟨Z1026,(R u101 Z1901 101),Z3471,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),(R u101 Z2000 101),Z3613⟩,⟨(R Z298 u69 69),(R Z1339 u122 122),Z2412,Z3919⟩,⟨Z550,Z1540,Z2823,Z4022⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R Z3259 u123 123),Z4126⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R u120 Z2053 120),Z3724⟩,⟨Z406,(R Z1393 u123 123),Z2435,Z3939⟩,⟨(R Z615 u108 108),Z1566,(R u120 Z2899 120),Z4044⟩,⟨Z943,Z1813,(R u120 Z3304 120),Z4157⟩⟩,⟨⟨Z156,(R u120 Z1217 120),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3854⟩,⟨(R u106 Z489 106),Z1436,Z2594,Z3960⟩,⟨(R (R Z720 u80 80) u110 110),Z1597,(R u58 (R u57 Z2950 57) 58),Z4065⟩,⟨(R Z985 u81 81),(R (R Z1869 u108 108) u116 116),Z3333,(R Z985 u81 81)⟩⟩,⟨⟨Z181,(R u121 Z1274 121),(R Z2325 u110 110),Z3896⟩,⟨Z518,(R u85 Z1493 85),(R u37 (R u21 Z2716 21) 37),Z3983⟩,⟨(R u16 Z783 16),(R Z1658 u80 80),Z3158,Z4090⟩,⟨(R Z1038 u116 116),(R u37 Z1913 37),Z3512,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1110 85),Z2029,Z3645⟩,⟨Z335,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2416,Z3924⟩,⟨Z556,Z1544,(R u120 Z2838 120),Z4029⟩,⟨Z895,Z1782,Z3291,Z4132⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u120 Z2057 120),Z3758⟩,⟨(R u65 Z437 65),Z1424,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3944⟩,⟨Z645,Z1582,(R u120 (R Z2908 u116 116) 120),Z4049⟩,⟨Z967,Z1825,(R u120 Z3308 120),Z4161⟩⟩,⟨⟨Z160,(R u120 Z1221 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3862⟩,⟨Z496,Z1440,Z2636,Z3965⟩,⟨Z762,Z1603,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4070⟩,⟨(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),Z3341,(R Z1011 u28 28)⟩⟩,⟨⟨Z185,(R (R Z1309 u25 25) u28 28),Z2344,Z3901⟩,⟨Z531,Z1511,(R u101 (R u85 Z2746 85) 101),Z3993⟩,⟨(R u16 Z787 16),(R u101 (R u65 Z1698 65) 101),(R (R Z3205 u110 110) u122 122),Z4099⟩,⟨(R u21 Z1049 21),(R u101 Z1937 101),Z3521,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1129,(R u120 Z2045 120),Z3661⟩,⟨(R Z352 u69 69),(R (R Z1367 u25 25) u59 59),Z2421,Z3928⟩,⟨Z564,Z1548,(R u120 Z2842 120),Z4034⟩,⟨(R u114 Z924 114),Z1798,(R u120 Z3295 120),Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1187,(R u121 Z2102 121),Z3789⟩,⟨Z455,Z1428,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3948⟩,⟨(R Z669 u69 69),Z1586,(R u121 Z2939 121),Z4053⟩,⟨Z971,(R Z1843 u44 44),Z3317,Z971⟩⟩,⟨⟨Z173,Z1225,(R (R Z2219 u108 108) u123 123),Z3868⟩,⟨(R u106 Z500 106),Z1445,(R (R Z2644 u116 116) u123 123),Z3971⟩,⟨(R Z773 u80 80),(R (R Z1628 u28 28) u64 64),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4076⟩,⟨Z1016,(R u101 Z1894 101),Z3424,Z1016⟩⟩,⟨⟨Z284,Z1319,Z2388,Z3906⟩,⟨Z541,Z1529,(R u120 (R u114 Z2792 114) 120),Z4006⟩,⟨(R u16 Z791 16),(R u106 Z1749 106),(R (R Z3210 u110 110) u122 122),Z4104⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),Z3545,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
