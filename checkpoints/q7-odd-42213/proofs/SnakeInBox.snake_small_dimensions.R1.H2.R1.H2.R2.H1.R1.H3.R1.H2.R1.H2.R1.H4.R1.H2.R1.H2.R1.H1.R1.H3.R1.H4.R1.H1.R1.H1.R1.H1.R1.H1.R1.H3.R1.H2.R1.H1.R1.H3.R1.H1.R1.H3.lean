import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 15503777927) (lf 8255135803)) (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 9003002018649834406084) (lf 3490077)) (node (lf 5838675975) (lf 104465887019174) (lf 1802456) (lf 3195211)) (node (lf 1318945) (lf 34638307647519) (lf 1958123) (lf 3441021))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 647235) (lf 14020088513050138345532)) (node (node (lf 97317584773257) (lf 15772336214) (lf 97317584773257) (lf 97317584773257)) (lf 35737416572945) (lf 119311441764505) (lf 3326247)) (node (lf 119307817394325) (lf 16845889723) (lf 13134550210374361710628) (lf 3195229)) (node (lf 88521357598865) (lf 12819226783) (lf 1648378493627121710) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 5167947789) (lf 3195139)) (node (lf 46731190509587) (lf 7084346957107568115856) (lf 8255152219) (lf 3277107)) (node (lf 102815008776339) (lf 68723570810925) (lf 131407277777063) (lf 3506533)) (node (lf 319523) (lf 1597507) (lf 811059) (lf 136349643374616))) (node (node (node (lf 9731907717) (lf 116561118134336) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 16040714383) (lf 3244301)) (node (lf 117110136283283) (lf 1387141674136125476) (lf 139103053766869) (lf 3244351)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 1908967) (lf 3252619)) (node (lf 125906229469349) (lf 15369674949) (lf 16712114357) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 14564253893) (lf 16980598971)) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 9003002018649834291348) (lf 3244321)) (node (lf 5838921747) (lf 104465887019174) (lf 14765719712) (lf 3342667)) (node (lf 35736342749201) (lf 106115691405471) (lf 68726792429645) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 876635) (lf 1139548161054572732)) (node (node (lf 792721505079378060) (lf 15301697636) (lf 792721505079378060) (lf 792721505079378060)) (lf 106114751783057) (lf 16711885015) (lf 3522857)) (node (lf 118757524668552) (lf 1548349) (lf 9003074085041039229092) (lf 3342685)) (node (lf 10805829777) (lf 4362592305) (lf 1958063) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 12214362166) (lf 22541666164743) (lf 22541666164743)) (lf 3288703013) (lf 15906480325) (lf 3293443)) (node (lf 46731190542357) (lf 3557187603) (lf 14832853147) (lf 3424565)) (node (lf 981886983952621714) (lf 95509714830349899919622172) (lf 1071984270166999206) (lf 3457383)) (node (lf 29140078370853) (lf 1614019) (lf 2007251) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 12885778496) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 14698586323) (lf 3522833)) (node (lf 99516071190661) (lf 103915996881045) (lf 14832803997) (lf 3440961)) (node (lf 6375612447) (lf 139100905971869) (lf 1908965) (lf 3449251)) (node (lf 810742502202318980) (lf 117111747289221) (lf 16443547861) (lf 98966650126366)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 127557845958852) (lf 8389615709)) (node (node (lf 927837191354318991) (lf 126458065109076) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040452239) (lf 118761685926086) (lf 3260709)) (node (lf 5838921735) (lf 8254890043) (lf 15504023779) (lf 3424597)) (node (lf 35736342700049) (lf 12953575607) (lf 15906676941) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957384) (lf 1695939) (lf 16779165886)) (node (node (lf 172051) (lf 15435915366) (lf 172051) (lf 172051)) (lf 97318390276241) (lf 16711885013) (lf 3309867)) (node (lf 32437673631771) (lf 68723570860085) (lf 9003074085041038983332) (lf 3342687)) (node (lf 106113677893777) (lf 4362477601) (lf 16040960177) (lf 10201096216))) (node (node (node (lf 9740061023700435124228) (lf 125356540198966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3020201997) (lf 5436465223) (lf 3416479)) (node (lf 46732801187861) (lf 12550840499) (lf 51133398294557) (lf 3359031)) (node (lf 51131384569883) (lf 139101174472891) (lf 1908841) (lf 3342701)) (node (lf 55528088969221) (lf 1613893) (lf 2056371) (lf 10469531676))) (node (node (node (lf 6198790635083801870468) (lf 14227767363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 1744981) (lf 3211543)) (node (lf 117108525670533) (lf 1098977826827436180) (lf 139103053717709) (lf 3227973)) (node (lf 6375596047) (lf 9298010295745849426076) (lf 16712016041) (lf 3162491)) (node (lf 30239724216359) (lf 56630687948871) (lf 25233924200) (lf 13087522846)))) (node (node (node (node (lf 4630618117) (lf 98967321215016) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 127557845942408) (lf 8389501021)) (node (node (lf 82209907356971112272592904) (lf 138552693194836) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 26941189333009) (lf 14430126278) (lf 3211559)) (node (lf 1677893641) (lf 12819341499) (lf 55531981545509) (lf 3359063)) (node (lf 10625612834976674545680) (lf 12819325111) (lf 15906480301) (lf 117657408552976))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 483375) (lf 1053962173398220994) (lf 8389599297)) (node (node (lf 14161240211) (lf 16644923512) (lf 14161240211) (lf 14161240211)) (lf 11879686289) (lf 2040025) (lf 3522863)) (node (lf 87421711769747) (lf 68723839311925) (lf 13208364209916567371814) (lf 3342691)) (node (lf 12953329817) (lf 106115624304800) (lf 15973810352) (lf 125354526933016))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 7315234829) (lf 5302181903) (lf 3178761)) (node (lf 99516071190675) (lf 1482805) (lf 12839492372788972978204) (lf 3309885)) (node (lf 85835946946058649289785356) (lf 106115557138605) (lf 66527500738601) (lf 3482023)) (node (lf 88255274414894044026257412) (lf 11953940561512599404548) (lf 1126034062429536434) (lf 125354795368476))) (node (node (node (lf 9887797121271134789636) (lf 15301640259) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 186922681532436) (lf 3408153)) (node (lf 7822230220957885309060) (lf 4228309043) (lf 52232909938719) (lf 3162439)) (node (lf 105014166282383) (lf 35738356211759) (lf 909419) (lf 3309947)) (node (lf 56627600613383) (lf 15503843527) (lf 16712007896) (lf 126454441230366))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 118211393151111) (lf 13946297033705294348346)) (node (node (lf 25840603766799) (lf 1597547) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 8117540287063797563540) (lf 3522845)) (node (lf 5838921753) (lf 12752183474) (lf 14765719712) (lf 3244363)) (node (lf 18144022470673) (lf 11732417495893935570990) (lf 1925347) (lf 3506557))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 745551) (lf 139104664395965)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215908654132681342992) (lf 1777879) (lf 3375401)) (node (lf 87971199090824) (lf 12550824091) (lf 13134568226422339960868) (lf 3244381)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 1958119) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 7315628109) (lf 3227907)) (node (lf 46732801122323) (lf 1466419) (lf 8255168603) (lf 3309875)) (node (lf 981871590655615122) (lf 68723570810909) (lf 128108608413863) (lf 3539301)) (node (lf 417827) (lf 565315) (lf 203417839222834) (lf 138548666662936))) (node (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 130855776862350) (lf 3211535)) (node (lf 86321931657349) (lf 1387141674136125460) (lf 139103053766813) (lf 3350935)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 15638257833) (lf 3375481)) (node (lf 99517413499013) (lf 14295801989) (lf 16980549861) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 15637995717) (lf 2056411)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 1761367) (lf 3326241)) (node (lf 3691241479) (lf 1531963) (lf 1859683) (lf 3342673)) (node (lf 18143888220177) (lf 12953575611) (lf 68726792429613) (lf 86871082516496))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 1139548160517701820)) (node (node (lf 792721505079378056) (lf 15772450916) (lf 792721505079378056) (lf 792721505079378056)) (lf 12953460911) (lf 14564384921) (lf 3162411)) (node (lf 118757994471560) (lf 35738222026805) (lf 8707908163813707907236) (lf 3211615)) (node (lf 12953329823) (lf 35738221944865) (lf 16040714415) (lf 98966247473176))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 15906611405) (lf 3318163)) (node (lf 46730922074117) (lf 3959873587) (lf 14698569883) (lf 3473717)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3539303)) (node (lf 55528357437477) (lf 1630403) (lf 2007219) (lf 98966515908636))) (node (node (node (lf 10268844169) (lf 15772155968) (lf 10268844169) (lf 10268844169)) (lf 15906349229) (lf 14295916691) (lf 3178773)) (node (lf 117108257235077) (lf 846776247694688404) (lf 16980353229) (lf 3522881)) (node (lf 2080595983) (lf 139100905906333) (lf 15638241449) (lf 3473785)) (node (lf 1026915284316102788) (lf 125908377182341) (lf 16443547829) (lf 100066161770526)))) (node (node (node (node (lf 106662426886276) (lf 1925155) (lf 106662426886276) (lf 106662426886276)) (lf 819750800968704134) (lf 118760544960648) (lf 8389615677)) (node (node (lf 927837191354310790) (lf 14227955796) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 14497276114) (lf 3309861)) (node (lf 10256632915856673882118) (lf 4228341811) (lf 1053968771944571074) (lf 3473749)) (node (lf 10625612834976808796184) (lf 106115691307167) (lf 15906676909) (lf 100065222246416))) (node (node (node (lf 73735) (lf 105565196386356) (lf 73735) (lf 73735)) (lf 1044931881915941000) (lf 1794255) (lf 2048190)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 14564368537) (lf 3326251)) (node (lf 50029859676187) (lf 68723570860061) (lf 1892455) (lf 3514795)) (node (lf 10805813393) (lf 11806208975238779502624) (lf 15973843176) (lf 13087473688))) (node (node (node (lf 9740061028098481635332) (lf 126456051843126) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 7315234853) (lf 6376005711) (lf 3514795)) (node (lf 46732801122309) (lf 12148170899) (lf 68725718556749) (lf 3522871)) (node (lf 51129505521685) (lf 103916399665309) (lf 66527500755045) (lf 3211631)) (node (lf 55528894341157) (lf 55531042086981) (lf 1859795) (lf 13087506460))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 51132995510293) (lf 3227927)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 139103053717661) (lf 3260741)) (node (lf 6375858207) (lf 1564735) (lf 1908905) (lf 3187075)) (node (lf 56628003282983) (lf 56630687883271) (lf 136905574121688) (lf 116558836432926)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 647245) (lf 8389500989)) (node (node (lf 82209907429028706310520840) (lf 125358687682646) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416622097) (lf 14564384981) (lf 3227943)) (node (lf 18143619751945) (lf 12685107355) (lf 59930162274341) (lf 3359067)) (node (lf 88521357631641) (lf 12819325087) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 876603) (lf 5436448837) (lf 25770819648)) (node (node (lf 945853788618653843) (lf 16912449643) (lf 945853788618653843) (lf 945853788618653843)) (lf 12953460905) (lf 1777817) (lf 3178801)) (node (lf 102815008792731) (lf 35738221912093) (lf 13208337187768711561254) (lf 3375461)) (node (lf 12953329809) (lf 869299194305052832) (lf 15839592624) (lf 126454038577176))) (node (node (node (lf 10268778631) (lf 138550679928886) (lf 10268778631) (lf 10268778631)) (lf 90673421238059478307602444) (lf 7449862223) (lf 3211529)) (node (lf 117108257235091) (lf 33538661834773) (lf 14832853205) (lf 3326269)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 15638257893) (lf 3359091)) (node (lf 99517413531813) (lf 14295867589) (lf 16980582645) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 1531274456545656852) (lf 3490073)) (node (lf 5838675987) (lf 3691405351) (lf 52232641437727) (lf 3227975)) (node (lf 855771900802187406) (lf 35738356211743) (lf 876643) (lf 3342715)) (node (lf 56628540203047) (lf 13893165191) (lf 2056315) (lf 10604077086))))) (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 127008023044231) (lf 2072827)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 9003002018649834406036) (lf 3522847)) (node (lf 3691241491) (lf 12282380454) (lf 1802400) (lf 3260747)) (node (lf 35736342749213) (lf 11732412989545260630046) (lf 2056427) (lf 3383707))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 876623) (lf 1139548161054703836)) (node (node (lf 720655664502898824) (lf 138552827412566) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783081) (lf 16711885015) (lf 3408169)) (node (lf 972865490711117960) (lf 16845856923) (lf 130307766132933) (lf 3277149)) (node (lf 10805829785) (lf 1581121) (lf 16040911023) (lf 86871619387416))) (node (node (node (lf 891803995215036551) (lf 138550545711156) (lf 891803995215036551) (lf 891803995215036551)) (lf 128655344124076) (lf 7315496973) (lf 3252619)) (node (lf 15944596496389) (lf 3691421747) (lf 12765696389844770185242) (lf 3375413)) (node (lf 981886983952629915) (lf 68723570745373) (lf 131407143297191) (lf 3359079)) (node (lf 811043) (lf 581699) (lf 2056437) (lf 86871887822876))) (node (node (node (lf 10268778629) (lf 125357211287616) (lf 10268778629) (lf 10268778629)) (lf 12684992677) (lf 184723389923404) (lf 3244303)) (node (lf 99516339658901) (lf 1387137825643986964) (lf 14832804045) (lf 3375425)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 15638257833) (lf 3408249)) (node (lf 125906229502117) (lf 15369543813) (lf 16980549845) (lf 10603487262)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 15638143175) (lf 2056379)) (node (node (lf 113810124955783) (lf 117661971955796) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 6376054855) (lf 3178789)) (node (lf 5838725127) (lf 4228358203) (lf 6913040483) (lf 3375445)) (node (lf 35736342732825) (lf 106115691372719) (lf 13429788191944845393964) (lf 9663963152))) (node (node (node (lf 13221666949) (lf 136350717116456) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 1695949) (lf 1139544861982818492)) (node (node (lf 792721505079361672) (lf 136354743648356) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702673) (lf 136903762043033) (lf 3195179)) (node (lf 972865490711117960) (lf 35738222026781) (lf 9003056068993060733092) (lf 3277151)) (node (lf 106113677893785) (lf 4362575921) (lf 16040911055) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 116560447045686) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 15906480269) (lf 3326211)) (node (lf 46732801155093) (lf 92484965266054652776169490) (lf 1810525) (lf 3506485)) (node (lf 33537051025429) (lf 106115557187765) (lf 1071984270166769830) (lf 3178861)) (node (lf 29139809902597) (lf 1728707) (lf 2056419) (lf 100066027552796))) (node (node (node (lf 11342585993) (lf 136352327729216) (lf 11342585993) (lf 11342585993)) (lf 15906218125) (lf 14698602707) (lf 3227925)) (node (lf 117110136316053) (lf 1098981675319574692) (lf 14832738461) (lf 3547567)) (node (lf 4228112411) (lf 7084401006900703232156) (lf 15638241449) (lf 3506553)) (node (lf 1026919682631049348) (lf 8412670172895966150788) (lf 16443416757) (lf 105563719991326)))) (node (node (node (node (lf 1409359877) (lf 16643981347) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 127556637982856) (lf 68727732019293)) (node (node (lf 1187857) (lf 15772319828) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 118761685926086) (lf 3326245)) (node (lf 1253401) (lf 8254906427) (lf 1876069) (lf 3490133)) (node (lf 10625612834976808796176) (lf 12953575599) (lf 16980484301) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1925327) (lf 1949886)) (node (node (lf 417811) (lf 138553901154406) (lf 417811) (lf 417811)) (lf 106114751766673) (lf 14564368537) (lf 3391789)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 56631493189671) (lf 3162467)) (node (lf 12953329821) (lf 869299194305052832) (lf 130857723297968) (lf 116558433779736))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 6375989319) (lf 3547567)) (node (lf 83417800140907063963435012) (lf 12550856883) (lf 51132995575837) (lf 3178813)) (node (lf 51129237020685) (lf 139100906021045) (lf 57731273498665) (lf 3285391)) (node (lf 55528894275589) (lf 55531042021381) (lf 1859763) (lf 116558702215196))) (node (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 186923151433796) (lf 3277079)) (node (lf 6641530511650192507012) (lf 1098981675319459988) (lf 139103053652125) (lf 3293509)) (node (lf 86441664369572614550798350) (lf 35738356244535) (lf 16712016041) (lf 3219847)) (node (lf 30239321546759) (lf 12027736546106338197510) (lf 16712106216) (lf 117658348077086)))) (node (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 745549) (lf 8389369917)) (node (node (lf 82209907429036952849072140) (lf 126458199326806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 14564384981) (lf 3260711)) (node (lf 1261025489527668744) (lf 16845873339) (lf 13134568226422340206660) (lf 3391835)) (node (lf 106113677910173) (lf 12819292335) (lf 9298226494919463764140) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 6241755205) (lf 3162371)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 16711884953) (lf 3244337)) (node (lf 120407194837147) (lf 68723839311901) (lf 13208364209916567142438) (lf 3391845)) (node (lf 7084274890716363292816) (lf 106115624206496) (lf 1007715) (lf 10201423896))) (node (node (node (lf 11342520455) (lf 12885450816) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 6375989263) (lf 3326217)) (node (lf 99516339626131) (lf 29140480991253) (lf 16980353243) (lf 3162431)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 15638257893) (lf 3391859)) (node (lf 95119098552453) (lf 15369609413) (lf 16712114405) (lf 10469859356))) (node (node (node (lf 95117487743109) (lf 15435874371) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1531274456545656852) (lf 3522841)) (node (lf 3691241497) (lf 4228309031) (lf 1576312102422429726) (lf 3342663)) (node (lf 104464343359642) (lf 35738356146207) (lf 1007723) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 15503909063) (lf 8389615707) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 8486466157489704943750) (lf 16980599003)) (node (node (lf 9961593105864873598982) (lf 16644595832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 9002984002601856041108) (lf 3178785)) (node (lf 5838725139) (lf 12752183462) (lf 1769632) (lf 3293515)) (node (lf 35736342749209) (lf 106115691405495) (lf 1941613) (lf 3342721))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 745539) (lf 1139548161054703804)) (node (node (lf 792713258540826760) (lf 126459138850916) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702697) (lf 14564384921) (lf 3457321)) (node (lf 118757994471572) (lf 9224227824150620029082) (lf 9003074085041039229124) (lf 3293533)) (node (lf 106113677910161) (lf 35738356260897) (lf 1958095) (lf 10200834072))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 14832738501) (lf 3260675)) (node (lf 29139004497941) (lf 3959857203) (lf 16846135515) (lf 3391797)) (node (lf 981886983818403986) (lf 95507501207548606221221916) (lf 1071984270166999238) (lf 3408231)) (node (lf 1351717) (lf 811075) (lf 2007267) (lf 10469269532))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 14430150867) (lf 3326223)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 16980353237) (lf 3408193)) (node (lf 1302559) (lf 139100905971885) (lf 16712016101) (lf 3424633)) (node (lf 125906229436549) (lf 125908377247941) (lf 16980549813) (lf 92369580261406)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 14564253833) (lf 2072701)) (node (node (lf 927837190414786694) (lf 125358553464916) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 188022797295686) (lf 3195173)) (node (lf 5838921759) (lf 4094124083) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 35736342732817) (lf 106115691372703) (lf 16980484325) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 1679555) (lf 2048238)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 1777877) (lf 3244331)) (node (lf 1269787) (lf 33539064504349) (lf 9003074083391570215076) (lf 3318163)) (node (lf 10805813401) (lf 4362575905) (lf 16040911023) (lf 105563317338136))) (node (node (node (lf 9739988966106397196292) (lf 117659958689846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009381) (lf 1695823) (lf 3350935)) (node (lf 46731190509573) (lf 12282405043) (lf 68725718605909) (lf 3522869)) (node (lf 51129237069845) (lf 106115557187741) (lf 1071983720075411622) (lf 3309933)) (node (lf 55528894308389) (lf 1859779) (lf 2056403) (lf 105563585773596))) (node (node (node (lf 11342651529) (lf 138551351017536) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 14430134419) (lf 3277077)) (node (lf 99516339626117) (lf 1098981675319574676) (lf 16980353181) (lf 3178821)) (node (lf 4228112399) (lf 9298023808194401632412) (lf 2040041) (lf 3539321)) (node (lf 1368103) (lf 1630279) (lf 2039929) (lf 10603749406)))) (node (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 1035927981531652230) (lf 127557845958792) (lf 68727731888189)) (node (node (lf 82208726765350394861289480) (lf 136353669906516) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622121) (lf 14497276102) (lf 3162407)) (node (lf 2214797333) (lf 3959840795) (lf 59930162520133) (lf 3539285)) (node (lf 10625612834976808763408) (lf 12953575583) (lf 16980484269) (lf 13087408144))) (node (node (node (lf 319495) (lf 13087703092) (lf 319495) (lf 319495)) (lf 483373) (lf 1794243) (lf 16779165886)) (node (node (lf 10403094675) (lf 16643981419) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 136903762026649) (lf 3522861)) (node (lf 10404369013426501148690) (lf 35738221977629) (lf 13208364209916567371846) (lf 3309923)) (node (lf 10805780625) (lf 106115624304816) (lf 15973843120) (lf 117657945423896))) (node (node (node (lf 9731907719) (lf 15772074038) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 7449731143) (lf 3383707)) (node (lf 86321931657363) (lf 12282388627) (lf 68725718556701) (lf 3244349)) (node (lf 51131384569877) (lf 139100906021021) (lf 66527500754985) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 11953868503918561476612) (lf 1728691) (lf 117658213859356))) (node (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 186923151433748) (lf 3293463)) (node (lf 7822230220957683957892) (lf 1499191) (lf 9298154428528259072156) (lf 3342661)) (node (lf 105014166282395) (lf 35738356244511) (lf 893035) (lf 3244411)) (node (lf 56628540153895) (lf 14430101703) (lf 16712106200) (lf 125354929586206)))) (node (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 876621) (lf 68726792364093)) (node (node (lf 82209907429036952849072136) (lf 14362173526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941055115281) (lf 136903762043093) (lf 3309863)) (node (lf 88520954912905) (lf 12819325083) (lf 13134568226422340206628) (lf 3178845)) (node (lf 10805829789) (lf 12819292319) (lf 1957999) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7315497029) (lf 3187075)) (node (node (lf 46730922074131) (lf 138555109113976) (lf 46730922074131) (lf 46730922074131)) (lf 12953460881) (lf 6376104027) (lf 3162419)) (node (lf 120409073885339) (lf 33538661785629) (lf 13208364209366475784230) (lf 3457381)) (node (lf 303139) (lf 106115489988768) (lf 1007667) (lf 15771828248))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 16040714439) (lf 3178765)) (node (lf 117108525670547) (lf 33538661720085) (lf 14832853149) (lf 3211583)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 16712016103) (lf 3539315)) (node (lf 125905692598437) (lf 13758931077) (lf 16712114389) (lf 15771861020))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 121510330671253) (lf 3244315)) (node (lf 5838725145) (lf 1396149973036711974) (lf 14832836769) (lf 3162443)) (node (lf 104464343359630) (lf 34638576148511) (lf 1941739) (lf 3416479)) (node (lf 88859811120682653817520134) (lf 14430036103) (lf 8389615675) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd2301c57d0c05 0xd94175c2eb0b96 0xc0a460c0ef03c6 0x99c0b048c3859e) (w 0xe5412248c584ca 0x1dfc39e48c78716 0x18b42e2862a8e7b 0x18b606682e28c57)) (q (w 0xd6c17748c9858a 0x1c663c287189197 0x1df2466c7850da1 0xa34184477d8efe) (w 0x23461ce8631119f 0x18ac1ab836b048a 0x14ac2e3853091a7 0x14c62ea85488a57))) (q (q (w 0x120a46ac5cf0c5d 0x1212241c4890b92 0x12262f286250b9e 0x179446bc6050c49) (w 0x3cc1f1848691b3 0x236e06382e281e7 0x223a34ec7550d39 0x22fa46ec8990b1e)) (q (w 0x1ffa46fc5e10bce 0x4aa470c86f0356 0xe4c12248e3834a 0x143429b43898712) (w 0x12ec25c87c08727 0x239e302862891cb 0x21b2474c0ed0909 0x239a475c7fd0356)))) (q (q (q (w 0x179c47348ed86ba 0x170a478c35d11df 0x18a23adc6570eb6 0x912479c60506ce) (w 0x1da436448f58742 0x1161ff80448d93 0x1b1247bc3970c65 0x23ee17f88f9919a)) (q (w 0xc1a47ec5a30c61 0x15d42fc48ff873e 0x24061cf83028aeb 0x1c3a481c5510a71) (w 0x8e409b49058efe 0x24264808846920f 0x17da485c3fd0929 0x1da4388490d8bb6))) (q (q (w 0x243e30286268e23 0x23a2488c3ff092d 0x19c408948e98bda 0x1ba436482e68ce3) (w 0x15bc2fc46c98766 0x24560ed82449227 0x120a48bc2af0489 0xaec1df491987b6)) (q (w 0x1b4636882fe9237 0x18aa48ec2c505c9 0x192c33b491f8b1e 0x194e32986808c97) (w 0x19de2ed85e5112d 0x1a062f385e51071 0x10ac358872f0e0d 0x16a41224921847a))))) (q (q (q (q (w 0x249610483049247 0x249e07082d305dd 0x4a494c2bb076d 0x76c175492b87fe) (w 0x24be2d485b4925b 0xd7431449318b1e 0xe5c1de49338bce 0x193c35949358346)) (q (w 0x23ec48e46b3847a 0x1b1c3bf876491f7 0x24e62338484926f 0x8ba47dc2c511f5) (w 0xe5c0bf493b8086 0x24fe2e08520927b 0x25061b485e70c51 0x1212339c7610ce5))) (q (q (w 0x97412249438bca 0x251e3bf86c6928b 0x18aa443c8870025 0x1b324a4c4f50b2a) (w 0x1c4a4a5c7150e66 0x148423c873f0eb2 0x253e3028940929b 0xc1a4a8c36905dd)) (q (w 0xe6412249538406 0x1c56399871492ab 0x24aa4abc1b91065 0x6e4431492b8796) (w 0x256e2c3862a92b3 0x1d923b3c7690ecd 0x257623c8769920a 0xc124afc7850e89)))) (q (q (q (w 0x68c09149618bae 0x2596275850092c7 0x141a358c6b10479 0x13242814967834a) (w 0x25ae277894092d3 0x18924b6c4490b65 0xef2469c8d30b96 0xacc2dd496f8576)) (q (w 0x24f24b9c59712e3 0x1fc4009493d8356 0xb3c2f389508fe3 0x6b41b183be92a3) (w 0x25d6035812486c7 0x14b24bbc0e30259 0x1814317497987c2 0x25f63b0864292f7))) (q (q (w 0x9124bfc0070d5e 0x1c0a4c0c35506ce 0x25f6215800712fa 0xbc24c1c01f0445) (w 0x1d843814915922a 0x261e16282fe930b 0x912040c0810149 0x1482052c35706d6)) (q (w 0x193c3264989839e 0x193e16980ba8c9b 0x262e328870f08e9 0x8824c6c2d50bb1) (w 0xb54122498f839e 0x264e30385d89323 0x17d24cac3870771 0x98c2d949978bb6)))))) (q (q (q (q (q (w 0x171431749998b72 0x26642ce499b8bea 0x1834122499d8b66 0x19f632a867c933f) (w 0xefc1de835f0711 0x3243e549a1833a 0x1c4638887809347 0x190e3228643000d)) (q (w 0xbb2322c6570da1 0x19543544657859e 0x1b4632a86d28d53 0x8f232ac6550d9d) (w 0x79432b46cf92fe 0x1abe357823c8da7 0x10aa3c0c5c105fd 0xd3412247038e06))) (q (q (w 0xd941a9824492ff 0x269643587cf06a7 0x16142e8831d1229 0x1b1c3bf8678863b) (w 0x245639e86a48d8f 0xb924d3c26505dd 0x3344d149a9819a 0x26ae16182f29347)) (q (w 0x1a4d6c59b0a51 0x11da31ec63f0c7a 0x1a9a31fc6510e1e 0x16144cf46518eb2) (w 0x6fc0e189a88d4f 0x267e02687988e1f 0x18c24d7c3d108e9 0x3fc3f549b18c0a)))) (q (q (q (w 0x26d61f5852c9367 0x120a054c2b90151 0xe6c31b49b787d6 0x211c105881c9373) (w 0x26f63c286a29377 0x17624dfc0bd08ed 0x26e22ecc3250646 0xa2c04749c18c1a)) (q (w 0x2716037812c9387 0xdba4bfc35912fd 0x12f42fc49c784ca 0x15142a1899a9393) (w 0x266e35482208a87 0x272e17285c10a3d 0x1f324e6c28b0125 0x135c23b49cf8192))) (q (q (w 0x17da4e9c0c913a3 0x159c2fa44b18962 0x275e25285f693ab 0x189c2e8825d05d9) (w 0xaac1de49d984c6 0x4c4099892093b7 0x12c62ef84b08267 0x12524ebc5e113ad)) (q (w 0x974175449588de 0xe4431949dd877e 0xd7445e897e93bf 0xd3c1af8244917b) (w 0x278615b8244869f 0x1fb24f1c2b7077d 0xbb2484c0ff1212 0x279612082d103d6))))) (q (q (q (q (w 0xc124f3c1b5077d 0x12e448949e98086 0x27b601e812a93d7 0xef41df838d069d) (w 0x9141a7899493df 0x26564f782b70556 0x278a4f7c2ab12fd 0x13ac28449e386b2)) (q (w 0x1c46388862093e3 0x1d123a4c7590e91 0x1944bb4745937a 0x186630c852292ef) (w 0x271a39fc7590e7d 0x1d6617882ef0632 0x27824dec2810779 0xee41df8387071a))) (q (q (w 0x278638c8762938f 0x189a4f9c3910601 0x129c09549f58b1e 0x2516141894493ef) (w 0xefc17782f505a2 0x27e6076848685eb 0x276a4fdc0270a59 0x175417649db918e)) (q (w 0x168c2a749fd8b8e 0x168c31749ff8a22 0x171c2ea82f09403 0x17b423389f89407) (w 0x281e2b485b8940b 0x4ca326c64d000d 0x60c0ad815f00e6 0xe344de83009413)))) (q (q (q (w 0x282e1088304937b 0xefc1de838d12fd 0x283e045817e941b 0xdba4aac39d12a9) (w 0x18144684a118486 0x230c144830491a3 0x143429c4289859e 0x269e4d382f09427)) (q (w 0x230a375c6ed0dd5 0x143429d4a1592aa 0x28661c888c2942f 0x234616788d11301) (w 0x7aa50dc6a70c61 0x158420b4a1d87c2 0xf402080a2943f 0x6ac1c483bc9443))) (q (q (w 0x289627384849447 0x289e1b083510489 0xdc2514c0d113a1 0x18c2121c23f0486) (w 0xaac51343718ba2 0x28b61c783069457 0x140a342c6ed0d09 0x100450f4a2f899a)) (q (w 0x28c631c87fe8803 0x18d431985a90d4d 0x10ac4c286f09467 0xb3c480498587b2) (w 0x270447a8a32946b 0x43c42d48f58b46 0x27bc4e349c18ffe 0x173429749ef941a))))))) (q (q (q (q (q (q (w 0xe6c3194a0d8c4a 0x189a51bc6a7048a 0xbbc17a85d10afe 0x7aa17ac35d0772) (w 0x2732014c02904ce 0x1044e149cd8082 0x101e1e584069387 0xfb2289c3cf0a25)) (q (w 0x15fc2ce43ed8792 0x28e62f086568b3b 0x232a502c4a11409 0x15dc2c648cb81ca) (w 0x7fe0e081fe8b1b 0x8020fec1c103f9 0x70c16642018382 0xf661e183d8859b))) (q (q (w 0x16821fac3c507e9 0xf0c1eb45a18af2 0x143e2bd850e87af 0x7620ebc1bf03ad) (w 0x179c47941d9837e 0x28ee251891091e7 0x26b24bcc5e912f1 0x17a44da49ad8bc6)) (q (w 0x27e62f689f8936b 0x2762506c5e31419 0x171418e49d986ce 0x24260818908863b) (w 0x1a469c60511a5 0x190400346498c92 0x1e32380068c83 0x8f2323c6ab0479)))) (q (q (q (w 0x1ad412d423d8d5a 0x96e35b825a8d57 0xb3213fc6b904fd 0x1b0c16646ad8d82) (w 0xb3635f82cc8d6b 0x10aa35bc6ff0855 0x1c1421546b98e02 0x1b06383842a8d7f)) (q (w 0x1312215c7090855 0x1c7426246c38e36 0x1bfe39c850e898b 0x143a380c7370a1d) (w 0x1d742e1450f8e6a 0x170e3af85c28e0b 0x180a383c77b0c05 0x1ddc30147098ef2))) (q (q (w 0x180e3b886028e37 0x1aaa361c7850d85 0x1dfc26246ab8efe 0x1c163bf8704898b) (w 0x1a0a33dc7330cf5 0x1bb433446838dda 0x96e376825a8cd3 0x1b7213fc6ed04fd)) (q (w 0x1dcc34b46dd8ee6 0x1bb63b986f88d2f 0xb32323c7730c8d 0x1dcc35b42cd8ee6) (w 0x143e3b9850e8d6f 0x1a3a301c7730c05 0x1dd4390468f8eea 0x19063ba86408df3))))) (q (q (q (q (w 0x1ae211ec7750479 0x1d8433646b98eea 0x1a6e3b0869a8cdb 0x1bea378c7610de1) (w 0x1d5434846fb8ec2 0x1bce3aa86f28d23 0x1afa003c755000d 0x1cbc37a46bf8eaa)) (q (w 0x1c7639787268deb 0x1b02324c72f0c91 0x1b8c33346c18e5e 0x1a5637186948ccf) (w 0x1972350c6e30d41 0x1b8c36d465d8dc6 0x1a2e371868a8db7 0x4a218c4310025))) (q (q (w 0xf2400943cd879a 0x1b8e40480128793 0x4a390c8830025 0xf2c00943c18782) (w 0xf3e1e780128797 0x4a217c42f0025 0x20840094437886e 0x1cbe43d80128e4f)) (q (w 0x4a399c8730025 0x222c009473590be 0x1ce643b80128e6f 0x4a3aac84b0025) (w 0x1ecc009475d90fe 0x1d8641b80128ebf 0x4a3b8c7970025 0x4421c40138fa6)))) (q (q (q (w 0x2e00584388023 0x1bfa007c00f0871 0x7143804439838a 0x143e0e2850e8dff) (w 0xb92380c5e713b1 0x73c4e547738b82 0x3c00583cc8eeb 0x1dde23588d50b4e)) (q (w 0xb823bcc1cf0a45 0x1dda3bdc1cf127e 0x1224234857f0b2a 0x12262f284e7090a) (w 0x1f8a200c05b0801 0x1b3a3bbc3370672 0x10623bfc2c9058e 0x1dea3c2c56907c2))) (q (q (w 0x221a3bdc9470e7a 0x22e4005800f0022 0x15a41f284188f2f 0x1824159836c8f67) (w 0x163c31586250b76 0xdba3e9c56b0bc6 0xbc429482d10b26 0x7842f58a0305d6)) (q (w 0x16442d948098ad6 0x20de13586289043 0x18344d3836f05dd 0x24dc171484b8ba2) (w 0x78416982f090bf 0x21de4aa830290e7 0x21ee068895d0be1 0x248243fc573082d)))))) (q (q (q (q (q (w 0x14842bb824d087e 0x168c2da48838a3e 0xe8a45cc5631117 0x18144bd8633051e) (w 0x212e2e2884a926f 0x8bc18083991289 0x168c2b185310462 0x81c35343998416)) (q (w 0x22e431885490b26 0x14c62b585110b46 0x24fe2d1820b0a91 0x289c51583950779) (w 0x2884182495d8772 0x276601582ec9397 0x9144f2c9e505a2 0xefc1dc87010506))) (q (q (w 0xa40b24a2185ea 0x7e43674a2b85d6 0x18143194a3d83e6 0xd742f38a20947f) (w 0xac13481ea9443 0x18a42e882ed05de 0x27941774a418c56 0xaa412249e585a2)) (q (w 0x31408e42a9856a 0xad60fb8a12818b 0x290e0e081bf0441 0x215e3c988570551) (w 0x29163c981b10f99 0x256a523c2010441 0xe5c3f54a49899a 0x145c3ad4a4b8722)))) (q (q (q (w 0x15062a08414949b 0x14ea527c397147d 0xfdc2484a5183ee 0x3c008873494a7) (w 0x1840564a558016 0xe5c1dd40ad80f6 0x29661c783b494af 0x6fc0e2851f101d)) (q (w 0x6c40ce878a94b7 0xd1e36a83468363 0x3ca018c1e30061 0xf0c23a40f38bda) (w 0x297e2cb890e94bb 0x1f3a530c597118d 0xe7c51f4a638192 0x299e0ce8a5694cb))) (q (q (w 0x15dc35b874d0b19 0x29ae126858c94d3 0x741eb864d0ded 0xb3c1774a6d8786) (w 0x29c62d1897a94df 0x71c4d54a7390a6 0x29d62bd851e9357 0x29de525835b0769)) (q (w 0x29e60e081bf0445 0x295a53dc3d31315 0xe429d4a7d834e 0x2a0653287ec94ff) (w 0x2a0e13a82711425 0x2a1602580cb0239 0x147c543c73f0ed5 0xbaa544c50d0be2))))) (q (q (q (q (w 0x116c29b4a8b917a 0xd741ad87e2951b 0x179c1ae8a6e951f 0x2a4e1c883b69523) (w 0x17c253fc03714fd 0x262e4c58a958eca 0x19ee33d876d0be1 0xbfa3b6c5a31361)) (q (w 0x15fc5304a9786e6 0x29862d185b88aff 0xd7432b4a998ac2 0x1d9c2f84a9b8bce) (w 0x2a7616783048ecf 0x2a7e21e84430a45 0x2a8617985d10c51 0xbaa551c47314d9))) (q (q (w 0x110c28e4aa5951e 0x2a862f38aa0954f 0x2262554c5a30c69 0x292c1814aab8bda) (w 0x15841fe8546955b 0x143453f4aaf8b46 0x2ace19681589563 0xf2253ac57714e9)) (q (w 0x165c0f54ab5805e 0x2a6c548802b0c56 0x2ae600d8222956f 0x2c008800f0e5d) (w 0x2af62b084149577 0x1532555c5e71555 0xaac122454d8b46 0x2b0603b815c957f)))) (q (q (q (w 0x472435c86b14a9 0x17ec31b467b8cf6 0x15dc2bd851c94ab 0x2b162d3897a9587) (w 0x1d262f887490ed5 0xd9e2f3836714bd 0xc223b5c269121d 0x441e54a5f83de)) (q (w 0x2b2615b83ba958f 0x2b2e14b829d0d61 0x44005800f0e71 0x231c51948a19142) (w 0x12642e98546959b 0x2b3e2b083fd0b46 0x18141b389550c65 0x2b4e0f7822295a3))) (q (q (w 0x89256ac14d0d85 0x16f431047458e8a 0x934124824b0a3e 0x286a56bc77d0e7a) (w 0x2b6615b82ab118e 0x155415a84570a75 0x2a6256dc1f70a1a 0x242a56ec5a315b2)) (q (w 0x125a24ec49d08ce 0xff420b4adf87de 0x18243134ae18ac2 0x25ec1478a3695c7) (w 0x2b42572c367147e 0x189a573c97b0b02 0x2ba612289810b2e 0x1a8a575c3a11465)))))))) (q (q (q (q (q (q (q (w 0xda455046458c8a 0x29e448a85209543 0x121248ac1bf038a 0x14ea24fc467093e) (w 0x155428681f70e8a 0x2bb610a83048e8b 0x18ba55fc2b7157d 0x28522c0c5810b0a)) (q (w 0x231a2c2c7cd0fbe 0x16bc31a47df86ce 0xfbc24c4aef918e 0xfdc1ff8ac695e3) (w 0x151c1468212958f 0xa540564af38a96 0x144e2c18512815b 0x160e20b80270821))) (q (q (w 0x121a57ac3ed0821 0x27641774af781c2 0x2be62b785f293b3 0xab435389b90489) (w 0x169c4ce49b98572 0x165427888d895f7 0x16a41d0863095fb 0x26e64dc85b895ff)) (q (w 0x1fd2580c2d305e5 0x29744384b0381fa 0xde40fd82fe960b 0x2c1e101830083f7) (w 0x11f249fc563127d 0x1522584c3d50196 0x17da2a1c5470a86 0x3a409644ad895a)))) (q (q (q (w 0xd644ee4b0b80ca 0x179c17a49dd918e 0x178c2c7862485eb 0x25761c8895c961b) (w 0x2b62587c4bd0bed 0x129c2494b118b46 0x2c562c885ba9627 0x12f458bc5dd0bed)) (q (w 0xc1401e81289633 0x2c762c3851c9637 0x289c1db85b1121d 0x18aa58fc9b10b52) (w 0x151410a4b218b2e 0x4b22a2c043051a 0x16c1e6405f80be 0x2c9623784929647))) (q (q (w 0x2c9e4f188c70771 0x151a50ec3e31439 0x1bbc1ec4b298b46 0x269c0f54b2b8c7a) (w 0x17b417741eb85e2 0x164c0f28528965b 0x233e14788ce965f 0x2c7a598c0dd0e4d)) (q (w 0xdc44f947df8fbe 0xc0a1b8c20f0b5e 0x7bc1834b1f8722 0x17762ee89d49667) (w 0xd3a4eac56f0be9 0xe5c1dc8635050e 0xeda4d0c9a1033a 0x23c441742ab8556))))) (q (q (q (q (w 0x12bc1f08480966b 0x1b4e1b286d2966f 0x141a598c0ef1661 0x12fc23b4b398946) (w 0x7040e182fe9677 0xee418f8944967b 0xb141714b3f877e 0x2d0e0dc85029683)) (q (w 0x2ad25a2c31f0c65 0x2d1e17582ef05a6 0xb8a5a4c1a50a05 0x16a431a4b4b9296) (w 0x18d4148817e969b 0x2d4625d8502969f 0x12cc4744b538372 0x2d5607e87ee91d3))) (q (q (w 0x17c25abc49b0925 0x40c43a4b598ec6 0x2d76251850096b7 0x1f425afc10310ea) (w 0x18ba5b0c2e3018e 0x2c4c43a4b638b52 0x1ec426587ef021e 0x2d9642484c916be)) (q (w 0x2d945b3c1a516a1 0x21242648b5f0f62 0x2da603287b296cb 0x2ba25b5c1e705e5) (w 0x2db63028881169a 0x2dbe2d683f90a8d 0xbaa5b8c5590a41 0x18e44444b7383c2)))) (q (q (q (w 0x6bc0d2814296eb 0x2de62d3863496ef 0x50c0a28011063e 0x13bc275896716f7) (w 0x2df644086391112 0x2dee27784eb16f5 0x141c5bb80b90925 0x259c3f7810f10ea)) (q (w 0x4400583c096ff 0x2df625d8b7c9703 0xbaa4fac5e313e9 0x12ec5bf4b3f967e) (w 0x2e160dc81269707 0x49a5c3c0d105c5 0xd6c0a34b898976 0x2a1c2904b8b8636))) (q (q (w 0x2122543c5590be2 0x2dc25c1cb651706 0x2dc61e383c3039e 0x2e361fe851115e5) (w 0x155c2ac887d10f2 0x7a25c7c81f0aa2 0xaec49a4b9184d2 0x2e5603781289727)) (q (w 0x2e5e1e383c514a1 0x25fc0a282a51445 0x2cfc18d835b06b2 0xf842434a239102) (w 0x176457782449733 0x257c5cb887d0a22 0x22045c785f10ec6 0x2e45ad881f1092)))))) (q (q (q (q (q (w 0x79c0f281e10782 0x21245c187b10bd6 0xf1c1e18a868bb3 0x288c0d58b54950f) (w 0x176443c8a87103e 0x2d945c187b1038e 0xff42c145d99092 0xaec2b9822a9447)) (q (w 0x2e5c50b881f03de 0x154c2f8876312be 0x21f2543c879078a 0x2b764408a8715ba) (w 0x52455f8b8b14cd 0xbc416882d3028e 0x22042ec8add0bd6 0x2b722ecc84916ca))) (q (q (w 0x51c19189d90bd6 0xf045c5802b01de 0x21245b285d9016e 0xf060d583b88647) (w 0x140a24ec49d10f9 0x276627485d9895e 0x189a2c1c58315e9 0x2b762f1860506c2)) (q (w 0xe5c0a281b51671 0x299c5aa4aef8c66 0x5141cb83c094cf 0xf0642487b114ce) (w 0xf04194835f16c1 0x2bbc2fd875b0d8a 0x22045668241056e 0xb145c187b1078e)))) (q (q (q (w 0x2d9419188351092 0xf062cd8adc8647 0x2e0c3d8832316b5 0x2dd442e43239092) (w 0x18144b54a678646 0x2dec18d88e695bb 0xe845b64aef828a 0x1814577814115d2)) (q (w 0x2d9456e85e71102 0x4e45aa414194ce 0x21c424d894295df 0x56c23c8875099a) (w 0x1b3432987150206 0x63419b80c705c6 0x4bc1e18aef0fa2 0x20d416280b9016e))) (q (q (w 0x21245c187b10282 0x2de533832310ba 0x28fa05cc4a316b5 0x1402097c147063e) (w 0x2d9405c812f09de 0x299c4248b830f62 0xf0c4c440b7816e 0x84092412f878e)) (q (w 0x2bfa010c0e302ca 0x19543a141418c0a 0x6844ba432385ca 0x1d6c36282e28343) (w 0x121422384869287 0x12dc2ef85f692eb 0xc945a244b7910a 0x17de2cf8536864b))))) (q (q (q (q (w 0x259c0d783250289 0x22145b284bd0a0e 0x6d42824325816e 0x2bbe272848294cf) (w 0x17cc2e4849316b5 0x221419287b11092 0x12945ad45f3816e 0x177c274849e95eb)) (q (w 0x33406388710fa2 0x73c191449f817a 0x15c440f4323825e 0x159c43c8323168b) (w 0x15440818875093e 0x20d41628af50be6 0x221419287b11092 0x275c5ad4323816e))) (q (q (w 0x221419287b10646 0x141a05bc849016e 0x100c24b43238352 0x100e275800f064b) (w 0x2ca224fc4a50bf1 0x33423c45678a22 0x168c2a145f38786 0x150e2af85f50b8e)) (q (w 0x17842afc5710be9 0x345bb817e93af 0x2ca62f48b9895eb 0x2bd25adc34305c5) (w 0x51c007831f011a 0x1fbc5a984c909d6 0x1ec40068881021e 0x13245be4af58206)))) (q (q (q (w 0x43c5b387ee96c3 0x1ec457a885d16c2 0x27ac44280b70206 0x13bc2824af59092) (w 0x2bd45b2c1af16c3 0x2db6257850095eb 0x1ec25bdc5cf0c51 0x2bd64248af50206)) (q (w 0x3c18f808d02fd 0x13fc2758143028e 0x23600684c90806 0x2d7a0a3c4cb0925) (w 0x2363d88881011a 0x2343d884ef16bd 0x212405b8af510ea 0xc7e2e78492811b))) (q (q (w 0x22045bb84030a05 0x129c0a384a7001a 0x2dc57a8875011a 0x2364f5888516ea) (w 0x140a0a3c2c516b5 0x25a45bf440389d2 0x1402265c4bb0372 0x6ac28344ff8992)) (q (w 0x217400684ff0286 0x141a05bc0b7011a 0x23442e80b7036a 0x50e2668504816f) (w 0x1ec227fc10f10e9 0x217426580b70172 0x2122046c849011a 0xaec53040b78172))))))) (q (q (q (q (q (q (w 0x132e0f082f08173 0x235e2f1858f11ad 0x2de05b84bb0f61 0x25a60dc863910b9) (w 0x1fba57ac0b70a01 0x40c08787b1034a 0x2d7e2ac85f096b7 0x2dd2242c46b0909)) (q (w 0x1d944828b0509ce 0x12725bbc4cd0be2 0x21d45bb885d150e 0x2c142908b5b038e) (w 0x17c43b289050e7a 0x145426683c70786 0x40c5678874893b 0x2b8427f4a879092))) (q (q (w 0x1ec40d2806f0fde 0x156443e881f150e 0x2bd405b849d0aa6 0x2604487449d9092) (w 0x163c2dd85b3050e 0x2ddc2a885eb1102 0x2dd457a849d10f2 0x6ac5aa87b0893b)) (q (w 0x127442e81b909ff 0x3c5c0449d9092 0x127405b8506950f 0x2b8e2c78ae2893b) (w 0xef2582c5a30b65 0x2a1a5aac9e3118e 0xa0c2db4a879102 0x2dde05e812496eb)))) (q (q (q (w 0x17c25bec46b1651 0x2d6c28347698ed2 0x21f40378ae110ea 0x21e45b88553103e) (w 0x25241f64b5b93ea 0xff4011841101f2 0x40c43e887515c2 0x2d6c43c87b10aa6)) (q (w 0x1544309888913ea 0xb8c2fd85f10652 0x19543ad873f0eca 0x1c5c3868713120a) (w 0xf1c1e180bd08f2 0x3e64388835058a 0x4741f6818113e1 0xff402380670822))) (q (q (w 0x1ec4081887515c2 0x1c4c33e873f16b6 0x21c41e184790e2e 0x207c2a9887d0aa2) (w 0x1c4e4fa88790ab2 0x1f440d784ef02c5 0x252606680d10f62 0x1d942f886050e25)) (q (w 0xf0c4a48479120a 0x3e44388835011a 0x23642480b7093a 0x3e61e18b4b08f1) (w 0x140e0d784ef0a05 0x33406887b10fa2 0x2dc046832901f2 0x127441a8849058a))))) (q (q (q (q (w 0x6e4283408d90e2 0x252606687b10e27 0x3e438686130eb5 0x18e442e894908f2) (w 0xf1c1e1808d1112 0x20d442482c5016e 0x13fa046c871093a 0x18e442e850712d2)) (q (w 0x2dc57a84e71112 0x1042046c08d1092 0x27ac44240b787f2 0x11b4249408d811a) (w 0xfe6237890a81f3 0x265a24ec4a91225 0xda44fa44a98ade 0x169c4d844ff8c0a))) (q (q (w 0x252616288da9093 0x25a62b483e10821 0x58a4cbc5ab0b69 0x14720b1c1ad01ca) (w 0x27c61e383c30aa6 0x24e607684a11271 0x277a570c1ef0449 0x168c46a4af58c0a)) (q (w 0x14b45c8852696b7 0xc0a5b8c5c90ba6 0xe441de8abf05aa 0x2df25bfc08d1102) (w 0x16c09540db81b6 0x2e062c9852a96fb 0x2a1a5bfc1b916fd 0x13ac26e862f0b4e)))) (q (q (q (w 0x178c302858f0c4a 0x2dfc42e86391112 0x2e0e2e88632950f 0x2a1e54385dd1109) (w 0x2d125c5c3c308f1 0x4be2a88879025e 0x34409381af0fa1 0x1c5425e8b8b017a)) (q (w 0x20d4543812f0e82 0x2c3c2ef88710bc2 0x1062097c4bd0bf2 0x21e42ac881f00de) (w 0x177e0978885150e 0x221431c8b7f10b9 0x15442ef4741825e 0x139c2f284808bbf))) (q (q (w 0x13bc58e88d2961f 0x21ec3b287d10e7a 0xf1c1e188810be2 0x139c280487b811a) (w 0x21e443d8871163b 0x22240978885150e 0x4be25d85df0e82 0x22043a08ad11111)) (q (w 0x4be046812f106a 0xbc22efc20b0609 0x4a23a0c0ed0bda 0x12da013c027005a) (w 0x12de5bf885d0c72 0x18942cb89551465 0x234440860509ce 0x12de25b88890bca)))))) (q (q (q (q (q (w 0x20d616785eb05e1 0xbc243cc2a10765 0x21ee2f581e101b2 0x220625d806f0255) (w 0x25c25a2c25f0465 0x179c17849718b26 0x111c2804b7f859e 0x12dc25d802707da)) (q (w 0x14a2013c12f150e 0xe7c184412f8b26 0x2a1e0f08834896f 0x2bea5c5c35b0fa1) (w 0x443994afb885a 0x225644a800f0016 0x286e15989551435 0x7ec1ba80b10d9d))) (q (q (w 0xb4417641fb85fe 0xa9448b4b8f83c2 0x81c1538230922f 0x117c01f8406840f) (w 0xfb25c8c4110832 0x10aa016c02d08fe 0x7a21f6c443097e 0xda43e7402f805e)) (q (w 0x8cc140822e83d3 0x7f2221c98105d2 0x11fe29b853b04f6 0x19325cbc1ab14ad) (w 0x1d7a5ccc0c301a6 0x1efc005800f0022 0x11ac070864e9737 0x2e7e4aa89b0973b)))) (q (q (q (w 0x189413583190489 0x1dfc1714ba18c52 0x2e8e25384968eff 0x2e9635881110c91) (w 0x1c225d3c45107e9 0x21cc3714ba98d82 0x27525d5c05900c6 0x269c50a4bad8bc2)) (q (w 0x2ec631c8814975f 0x1b8a5d9c5f11029 0x254a5dac0d901d2 0x168c5034953871a) (w 0x6e44e34bb79622 0x2ae0db80aa938f 0x204c31c89c7100d 0x2ee63b48476938f))) (q (q (w 0x205a5ddc04d0239 0x2054409863915a2 0x28644034bbd975a 0xc844fa4bbd977a) (w 0x4ac122805913ca 0xee45da87010506 0xd740dc82f5077e 0x125a190c5e71026)) (q (w 0x16544874701807e 0x117c1aa800f13cb 0x125c49b897b01f2 0x2efe2f38bbd1026) (w 0x2efa256c4ad1029 0xc86190870111c6 0x15644088b8d101d 0x2e362a888010aae))))) (q (q (q (q (w 0x2e325dfc355126d 0x2ef41908bb5172a 0x2cf41b98a3e8643 0x2f064668b58971b) (w 0x2ef44028321171a 0x1f92190c5e7095a 0x29e2256c10f11c6 0x1dbc25686a9008e)) (q (w 0x15cc5e1c8010be2 0x2014190880d0aa2 0x2f164868815177a 0x20141908bc31019) (w 0x2f0e4868815177a 0x1640d28bb5024d 0x201408784ad0fca 0xc844068bc3177a))) (q (q (w 0x26045da8b468643 0x1bc10384010832 0x179c40985531022 0xc845e2890d102a) (w 0x27f40378442840f 0x204c2c785291406 0x81c40781e10bce 0x26045a34207978a)) (q (w 0x16cc5da85270b4a 0x203c28884010b1e 0x20042ab85591022 0x204c5e28321040e) (w 0x81e48688150bce 0x2c00780110dc5 0x81e25d82068643 0x204c07e8ae50fc9)))) (q (q (q (w 0x2ef440282070f4e 0x110e2578b1c840f 0x2042256c1e51359 0x167c31a490d8aae) (w 0x7140e18704963b 0x168c29f88109787 0x2bc429f4bc58b3e 0x18d4319859f0b9e)) (q (w 0x2ec229fc1c50382 0x2f1e1038817175a 0x201a5d5cbb51755 0x2e62b28bc70172) (w 0x287c1e880471229 0x203c2ac84a30822 0x20042b08aaf0a22 0x2eb440a83fd0172))) (q (q (w 0x2ef408188048acb 0x2f44e8880a922b 0x11c0958123096a 0x24143f28a790346) (w 0x1dbc3b2810f0d52 0x20545de88050be2 0x1e9c1038817175a 0x20045e38807122a)) (q (w 0x232c3e38565101a 0x20042ac89150f4e 0x2f1c4038bad102a 0x17542e38565101a) (w 0x29825e4c511101e 0x2f245e5c2bb0ac6 0x1f1a5e4cbc7100e 0x3b4072880b13a2))))))))) (q (q (q (q (q (q (q (q (w 0x2f361038817017a 0x48c207805b15e5 0x1e9c0d18bcd024e 0x241408781030fca) (w 0x201c5de88050eca 0x2f242b2880d178e 0x203a0d1c0b90ac2 0x20544098b5f176e)) (q (w 0x20045e38807175a 0x2e3a05cc1a30172 0x4720d1c5eb069a 0x1645d5440f8316) (w 0x27ec37145658bd6 0xf42f588731406 0x245c2b5822b0466 0x2f1c40388130346))) (q (q (w 0x24144e8487383c2 0x1e340c5811d0cf2 0x202c06e87c700da 0x2f401186e301c2) (w 0xf42b287a710e6 0x15ac119822b008e 0x204c0f081a3122e 0x2f1c4038207102e)) (q (w 0xed40d3878c81c3 0x290c53c8295009a 0x3f43b787e50d52 0x20145e388070be2) (w 0x2e44088557177a 0x283a0c5cbad102a 0x29e4026878d034e 0x1dbc4bf87e50d52)))) (q (q (q (w 0x204c2f8818b01fa 0x2ef44028bc7100e 0x205405c88110aae 0x62e0708801175a) (w 0x43c5e689630fc9 0x2f1c4038bbd100a 0x11c2558128834f 0x20442ab86a914f2)) (q (w 0x81e5d688150172 0x2ed42b2c4ab1221 0x11c0d3880d040e 0x1d94354890514f2) (w 0x20042ab85f10ede 0x205405c881101c2 0x2f0459e41a7975a 0x69c3d3818b06e6))) (q (q (w 0x20042ab8bbd100a 0x205405c881101c2 0xdcc29f40e1975a 0x1d8c368895f167a) (w 0x204448a880d0ede 0x17c45de88050172 0x2044070880f0aa6 0x2e65d688150172)) (q (w 0x2c9c4f189db12fd 0x1e9c40981b901c3 0x2e65e388070172 0x14220c5c39112dd) (w 0x16e20d3c4e9036a 0x184c17042078b4e 0x2e440181bf0386 0x203a284c9471786))))) (q (q (q (q (w 0x20445c8855307c2 0x200229fc5510b46 0x16e415d8b11121a 0x204c31c88070a7e) (w 0x12bc2a8880b0916 0x14243b285f11016 0x142425888148a13 0x15bc4e445099016)) (q (w 0x1b8e25d89668a7f 0x271a3c6c10f0fca 0x6fc0e182e10652 0x1e3440280b91006) (w 0x6bc4ca88068fcb 0x1c5451487c70c72 0x200c40987e50d9a 0x14243c688050172))) (q (q (w 0x1f9429f88148fcb 0x1c5430884768fcb 0x1c3c36286cd0eb6 0x14243f287a7019a) (w 0x2e440181c50386 0xe7450d85b88a13 0x2044409876d0b46 0x201428488170aa6)) (q (w 0x1d942f885510206 0x2e4401870f128e 0x205c586880e8fcb 0x156440048738bf6) (w 0x1d942f888730fca 0x11dc38784cd128e 0x70c3ad8509019a 0x1f9605c8803038a)))) (q (q (q (w 0x189429384cd135d 0x20442f1858f0a22 0x15442ac8557101e 0x201c1b187c690e7) (w 0xb9414a83ad01a2 0x1aa432a8a4305c2 0x6fc43985f10ede 0x1d6c2fd8509102e)) (q (w 0x2e440181c50386 0x296a1b1c7e50f4e 0x1f1c4fa84ef12b6 0xb84172832901a2) (w 0x1dbc3b286550e7a 0x205c0df81c30be2 0x21ce05c88030a12 0xf4403784bb0831))) (q (q (w 0x1f1a486c55108f2 0x21cc48680d116ca 0x142440b83631002 0x7140e1875b0bf6) (w 0x1f943d380b91006 0x11dc06887c686c7 0x2e440184cd09de 0x21ce25d89c48fcb)) (q (w 0x2d421b1c3631029 0x1f1c3f2890d835e 0x1c3c17287a701a2 0x6fc0e183630d8a) (w 0x2e44018509102e 0x15644fa880e86c7 0x24560d788728fcb 0xca43e387e51002)))))) (q (q (q (q (q (w 0x17c43d380bd01a2 0x70c38782e505c2 0x17ec05c8803037e 0x241432a875b0eca) (w 0x20541b187170e1a 0x142440b81c50386 0x176c2fa856f06c7 0xd8e284881706c6)) (q (w 0xca43e384ef0c51 0x70c17282e101a2 0x17d605c8803037e 0x18a23f2c9471529) (w 0x16a451344f389e6 0x1e363c687a69003 0x12cc2738b7b1449 0x2d0c40349638bca))) (q (q (w 0x258c07387c7066e 0x12cc05c88030652 0x255451f40e789ce 0x204c47388d904d6) (w 0x205c4b1c4e70bca 0x20141b1880b0a12 0x258c402478d8f1a 0x205c1b1880b0206)) (q (w 0x11da1b1c78d0a12 0x127c40645099296 0x1f1a24fc56f06c6 0x70c17280d10a06) (w 0x200c2f2880b037e 0x204c19045038172 0x1e3624f8bb28643 0x1e342a98aaf1021)))) (q (q (q (w 0x127c40a8363101a 0x171c28189470eca 0x2922281c5e3101e 0xc7c2fa45c78652) (w 0xd8c40680e71016 0x2e440181bf05c2 0xdcc3b640e78386 0x18bc4af8bc4863f)) (q (w 0x39c24b86c507de 0x20340e281c10c0a 0x2034253850306c6 0x179427940e786c6) (w 0xb8438783291016 0x2e440181bf0386 0x25540528b2089e7 0x204c2778a3f073a))) (q (q (w 0x2e3447c84f28a07 0x1e9c28188050c0a 0x165c2dd44f381ce 0xcdc0c686c9052a) (w 0x20144ef8955100e 0x70451f837311f6 0x13cc3e380c71026 0x2e440180e70f4e)) (q (w 0x141a279c605037e 0x126c5124503836e 0x2f440584670bca 0x6fc0e182e50e1e) (w 0x2e44018363101a 0x20543f280e70f4e 0x205c2798551093e 0x39c24f8bb081cf))))) (q (q (q (q (w 0x13ce0dc8b38893f 0xd8c406849f100e 0xd8c59c880c8beb 0x31c0da87c686c7) (w 0xdcc1c8880511f6 0x2e440181bf0382 0x16ec4af89028e1f 0xc8417085990d8a)) (q (w 0x168c2d383431022 0x2b3431a87c70b3e 0x6fc0e181c1036a 0x182c05c8803038a) (w 0x1c3c319860d157e 0x39c2fa87a706c6 0x2e624f88071026 0x1bfa013c0270f61))) (q (q (w 0xf1c21c40e7878e 0x7061e3850e837f 0x243a016c4470059 0x17cc01341c38bb6) (w 0x36e25a80da838b 0xfe2190c5ed1271 0x12bc3c243638956 0x100625d840087f3)) (q (w 0x2ac221cc553142d 0xafc53e449f8aa6 0x176e2f586d28a1f 0x2b8a2f9c5e9166d) (w 0x12ec5b445f58bc6 0x58e1ad81628da7 0x2e3a1f6c57707d9 0x181442546ff8bd6)))) (q (q (q (w 0x1e362a98a888e1f 0x290221ac43515f5 0x6b44ca47a78bce 0x1f1e2f38ae88f63) (w 0x21ea401c1b51329 0x155415a480585a6 0x201e2698a7a856b 0x1f7a1b8c39d06e1)) (q (w 0x156445347df8bce 0x14344c4480b8aae 0x17142d6862e901b 0x204642f85f0901f) (w 0xc340588a7f0d9d 0x88417282e104e6 0x1b443548655130e 0x1b3e05c81f7058a))) (q (q (w 0x1b3c110824b05c1 0x7dc16286a90caa 0x9f432282208d9f 0xad40fb85551506) (w 0x29fc05886488c8b 0x1cf41728521003a 0x23416286a5128e 0x15540e7850d05ee)) (q (w 0x5417248138172 0x23416286550d9e 0x17f42e146cf85ee 0x147c441843f14d6) (w 0x88436787430a42 0x191c3a688130446 0x2b6c17b808d0d62 0x191428681f70aaa))))))) (q (q (q (q (q (q (w 0xad42bc81cf058a 0x18042e146458172 0x29a42ff85c29027 0x9343228813087e) (w 0x1b3c3a185210a3e 0x15e456d82f7011a 0x15541118221056a 0xb92126c50d03ee)) (q (w 0x2e459545c383aa 0x11dc4a582e68c8b 0x189431384cd0652 0x205627787ce9027) (w 0xbfa224c4490c55 0x14e2186c30d061e 0x22ac55d47818f02 0x28ca40bc4dd09d6))) (q (q (w 0x25ec2d4826b1742 0x2b1440b88e70c4a 0x140a40bc6051156 0x28d43ff484b894e) (w 0x3da42fc84510b6 0x25f207bc00d0012 0x2e424780fb07e2 0x1ae439584fc90f7)) (q (w 0x22ae23684989107 0x23e621584cf08e9 0x23ee05c864d0c8a 0x2e431e866b01a9) (w 0x92612481d88cd7 0x1dc202fc0e900bd 0x1e74007800b0022 0x424088866a8f3b)))) (q (q (q (w 0x13b428249038206 0x258e24d8b0e9273 0x1dd24bec20b13e5 0x1dbc3b286550e7a) (w 0xfd24c4c0cd0be2 0xb1c31649c78dfa 0x4ce05c81328c5b 0x28f24e4c0b91411)) (q (w 0x2e431e49db8172 0x1e05c80068c7b 0x1932320c0b90c81 0x2e4321464d8172) (w 0x192605c86488c87 0x1aca358c0b90d61 0x2e435746b38172 0x191e05c86468d5f))) (q (q (w 0x248211ec0b90479 0x2e456549218172 0x27ee05c8aa293c7 0x7ea504c0b914d9) (w 0x2e43bf41fb8172 0x283e05c8b988eff 0x214a05cc0b91749 0x5d250bc8510aa6)) (q (w 0x73c4124a1b810a 0x283c2154a259136 0x147c21f858c947b 0x29060e7850d101a) (w 0x1a4a521c63d0cb1 0x2ea252dc1d70c92 0x241438284770982 0x29e6326842a94db))))) (q (q (q (q (w 0x2b324f3c34f13cd 0x1e923dfc3670f7e 0xe5c53dc7ad021e 0x163c2dd4a7d8722) (w 0x1126223844894ff 0x26c2544c1cf05c9 0x9411548019002 0x31c3ea4a958462)) (q (w 0x19043384aa3819a 0x2ac6058866a8ce3 0xc1c18182031321 0x2aee4aa86369323) (w 0x1d92565c337170d 0x156c2a44ae38c7e 0x2bce5e082fe95d3 0x266e5af899b0edd))) (q (q (w 0x155c16281f715e5 0x2bee0fb898695e7 0x271a587c1f70449 0xbc29349c78c9a) (w 0x119c4b1402f8a52 0x25864b0849292c7 0x147a593c48d0871 0x276a595c24f04ae)) (q (w 0x13a59bc2c70592 0xe7c3194a439486 0x17c44f0848e967b 0x2d0e5bb847693c3) (w 0xb825b4c9db0441 0x71c1734b77838e 0x2e1e0e782e096f7 0x89a5c6c2c705c1)))) (q (q (q (w 0x11fa5c7c1cb053a 0x143424f848d0206 0x7441ea852088ff 0x2e661f9843883a3) (w 0x40432641f983f2 0xe3c1de4ba581f6 0x2eae19482ea9753 0x21fa078c0f1136d)) (q (w 0x16f429c49b780de 0x9dc13e8538975b 0x8841618a5e9763 0x2ece32a86a905c2) (w 0x88a5dac4ab1729 0x1b3e0e7850d0d9e 0xfd401a803b0449 0x2ede5d2842a8077))) (q (q (w 0x1c6424780391561 0x2ef601385f10ec6 0x11d25e0c64508e9 0x1bdc21583d9097e) (w 0x10414582149787 0x67c25b839f02fe 0x1f6c56e88b4978b 0x2f2618b86c2978f)) (q (w 0x180428e875b13f6 0x1d44286887b0b1a 0x1c6405f80cb174a 0xf4c55384748a3b) (w 0x89428e89da8c03 0x2fc0658119171e 0x216c5e287fe8a3b 0x1f124fdc6390fc6)))))) (q (q (q (q (q (w 0x13bc553c7cd096e 0x141411281ef13f6 0xecc0c081870236 0xb0c35a8313061e) (w 0xeca08dc6a90dd6 0x1c6c18a8311022e 0x46c3ad471b8986 0x1aa4375851d0e36)) (q (w 0x143430082d90ede 0x19243b289050e7a 0x257c0fc80cb0c86 0x18e45e385f10ec6) (w 0x1d6a08dc0bf0192 0x14762be823b0d5a 0x32c16c80070236 0x257c0fc850d017e))) (q (q (w 0x18e45e385f10ec6 0x115c2d0411b8192 0x1e3410d8a130872 0x2a0c3a8875714d6) (w 0x161c1b4862a8873 0x27c43e88889099a 0x2e9421c46ad94ba 0x1d8c4af86ad0e37)) (q (w 0x143430080cb0192 0x17c43b289050e7a 0x27ee2778aa093e3 0x23e637b83d911f1) (w 0x1412550c36911cd 0xc3c1d98bcd8302 0x13043ad86b50626 0x2e94324872909b2)))) (q (q (q (w 0x3ec28684cd05b2 0xf0c3b1876f0dd6 0x11e41ea8477087a 0x2f3e2f88765120a) (w 0x15e453a821d1425 0x257c0fc8bce843b 0x2a325e7c5f10ec6 0x1474215887b07e2)) (q (w 0x3ec546cba5000e 0x7e431c8bcf09a2 0x1d8c4af87190a1a 0x11dc21e83c305b2) (w 0x1d94482847907aa 0x67c2824bcf8be2 0x14125e9c4cd17a3 0x1343cd8bd58352))) (q (q (w 0x2f4c3ed818d023a 0x1dbc33e8bcf0ff2 0x241423b84cd01fe 0x1f9a5e7c5f10eca) (w 0x206c16780ff178a 0x190434c847e97a7 0x134424f80fb10f6 0x20ac4148bd30f92)) (q (w 0x1d8c4af8719179e 0xf5423b843d0786 0x17c43b2890508f2 0x1d8c4af871a979f) (w 0xf5423b843d0786 0x17c43b2890508f2 0x257c38c8a8c8e37 0x133c5e9c0fb151b))))) (q (q (q (q (w 0x257c28681f90e36 0x11dc21e83c30ec6 0x1d94482847907aa 0x1c9426c471b8be2) (w 0x2f543fc4bd78d7e 0x2f3c150871b0f36 0x11dc26680ff05b2 0x1c6e2f88765120a)) (q (w 0x2e9459d872909b1 0xf0c3b18719091e 0x241423b8479087a 0x29c43d0479b8eca) (w 0x6a453887fe979f 0x1340d4c505179e 0xfbc3cd818d023a 0x3fc3b7867d082a))) (q (q (w 0x11e41e88477099a 0x15842f88765120a 0x2f5621184d8979f 0x1ca43cd803b8076) (w 0x4745d2818d0dfa 0x1aa433e8bcf008e 0x11e421e83c30ede 0x17c43b2890508ee)) (q (w 0x11e41ea86390a66 0x2f3e2f88765120a 0xee37e87290075 0x11dc26680ff0351) (w 0xa842f88765120a 0x6a638d8bcf0c72 0x20ba38dc639105d 0x18e4568c58115a2)))) (q (q (q (w 0x46c0d4c1a91036 0x2f3e53287e28237 0x18e435685330235 0x241439e81a90192) (w 0x27c208dc5f10eca 0x46e0d4811b0c72 0x8e413b834b0765 0x4645c782250402)) (q (w 0x190436b8699022e 0x32c05f80c90c86 0x1aa437581010c72 0x12da13bc5f10ede) (w 0x3fc11287ef03de 0x1aa404682cf0232 0xb6413b85f10ede 0x1f6c4fd88b484ef))) (q (q (w 0x168c1cf86348d5b 0x27c642d87ff0daf 0x1f343e2839f0ed9 0x71c35689f113f6) (w 0x1aa408c80ff0446 0x32405e85f10ede 0x27ee2bd851c8d5b 0x190434c82010d59)) (q (w 0x40414b80bf0196 0x21f2356c63904ee 0x9dc14a86ad1532 0x26e208dc1a90236) (w 0x9de2c085610b46 0x3243e48add0e35 0x29e208dc11b0352 0x6a615a81090af2)))))))) (q (q (q (q (q (q (q (w 0x2b8208dc1030235 0x29641c78307052a 0x216c43787ff151e 0x21f60e382ec8d5b) (w 0x21f43c649b9844e 0x1d441b489b914d6 0x2ada43ec5e70586 0x26e63e687cf151e)) (q (w 0x604356851510fa 0xda43d3487d823a 0x26e628a89b90a2a 0x1ffc54782bf14b1) (w 0x216c470886f0f42 0x1d6c43e804d1372 0x133426084d1099e 0x1aa433e811b08ee))) (q (q (w 0x18043b180ff0ede 0x1d94482873d0a1a 0xd740f4487d8be2 0x14844d5875a83d3) (w 0x1cf43b184730982 0x1ad24d5c0bd0eca 0x1f3a4dcc5bf1792 0x12da547c7cd1432)) (q (w 0x25ac5474ab795a6 0x26ac4dc875b0bf6 0x1d8c16c85e703d2 0x67435649ab8be2) (w 0x1ab643787ff0fc6 0x26e62fe89b90eb5 0x4644d586ad099e 0x1924546887d0192)))) (q (q (q (w 0x14340e88601174a 0x1aa43b1811b05b2 0x1d9439e89050ede 0x3fc08080fb0be2) (w 0x26ae540884690fb 0x1ad2476c5e711da 0xd743d343138626 0x2b861c788c29503)) (q (w 0x133407f811b11d9 0x17c43b2890508ee 0x83c13b808e9793 0xe7c25b817f0422) (w 0x1fb443382cf033e 0x141213bc7cf108e 0x2b843ff4bd98356 0x1faa5edc85b10de))) (q (q (w 0x9dc5eeca1917b2 0x113c5e48bdb13a2 0x11e426683d5138e 0x1d94482811b08ee) (w 0x17c43b18719091e 0x21f407f810101f6 0x89c138820084ef 0x7a41754bc98446)) (q (w 0x32405e811b17bf 0x190434c8bc9038e 0x9dc08c80fb0196 0x1dbc354810110fa) (w 0x13b44354be18be2 0xd4c1754be389be 0x219c16784b7041e 0x160454788470fda))))) (q (q (q (q (w 0x1fac287879297cb 0x2a3c5f2835b1432 0x1e422884590132 0x2f845ed8807138e) (w 0x197c5e481c70396 0x464320863d0d32 0x2f406480cb022e 0x40407f887d04ee)) (q (w 0x1aa408d848f01f6 0x1c643b2876f0cd2 0x11da13bc5f10ec6 0x2f4a0a1c1810286) (w 0x7e413b82d91676 0x18040e8876312be 0x1d94482873d0a1a 0x2b743e6450f8be2))) (q (q (w 0x179c0f48a6f10fb 0x1f3c5e287ec97a7 0x16845094bdb908e 0x1d8c4af89f303de) (w 0x215c026822697c3 0x18841dd851b052a 0x1f3442d835b036a 0x2f4c5ed8a4b17c2)) (q (w 0x1ad4187830b0472 0x1d4c23a875b0586 0x108c07f84bf0986 0x2fc54686410c92) (w 0x180428780bd0192 0x14cc28681f903a2 0x1dbc354811b05b2 0x1d943be873d120a)))) (q (q (q (w 0x9dc2f8876312be 0x1c7c22a86b68a1f 0x10f459d84d90f36 0x1d94482847708f2) (w 0x2edc27d89aa8f37 0x11e421e8b3b10d2 0x17c43b2890508ee 0x21540e38a9a951b)) (q (w 0x13ec4764a9b94ea 0x2a3454d8bb711db 0x10f42668b3b0e7a 0x241423c83d508ee) (w 0xc2546c5f10eca 0x91403d80ef00c2 0x270c09c813b0e6a 0x5f418480410516))) (q (q (w 0x1fb41cf819f02fe 0x274422784fb0f9e 0x211c4378bb7059e 0x10f41e88b3b10d2) (w 0x1d94482847708f2 0x2f72018c5810be2 0x241423b84cd09f6 0x8444f9407b8eca)) (q (w 0xbac07780dd0e42 0xb3c4e887dd06b6 0x215445d88b1038e 0x1d9439e890514ea) (w 0x1ec5db428b8be2 0xf5454680310516 0x11dc23c8b3b087a 0xc62f88765120a)))))) (q (q (q (q (q (w 0x190434c81191791 0x32c3b786a90202 0xb341a3407b817e 0x1464310875b061e) (w 0x12fc26184750a36 0x1d943be89050ec6 0x21a40658bb68517 0x72c1458765100e)) (q (w 0xc406480bf00f6 0x1cd2166c2d90be2 0x270c09c8225015a 0x5fc0be81ef0422) (w 0x4640cf839f0612 0xb3422784fb0fda 0x1f3c2f8876f0d52 0x219c16780310192))) (q (q (w 0x2f45ef886f108e 0xc403d81c70192 0x17c413b850f0236 0xb3650c8854815b) (w 0x4ec1dd809910ad 0x197c0da817d00f2 0x2a3c31e87eb06b6 0x40408b81191432)) (q (w 0x114c22e84fb1496 0x1dbc33482cd176e 0xa2c3b288070196 0x72c05e81c7154a) (w 0xc406480bf00f6 0x143c05682d90be2 0xbaa018c11b04ee 0x2f406481c71716)))) (q (q (q (w 0xf1c42e84790a42 0x1ee39e89050786 0x1d9403d81030061 0x1f9a018c11b0be2) (w 0x286440d407b95c2 0xc408d80ad903a 0x46e0da8b608063 0xc213bc3970ed9)) (q (w 0x8dc35a40318206 0x3ec322428b83b2 0x1c6424783c50202 0x15a453f4347887a) (w 0x5c00f8ab6878f 0x211c3f682cf0c8a 0x3ec081876f0d52 0x123c1e280ff0202))) (q (q (w 0x11e421e87630e32 0x17c43b2890508ee 0x214427f87cc8a1f 0x2a141d8822689ff) (w 0x12da390c017003e 0x216c3ff885d859e 0x143c390834694ff 0x1aa433e847708f2)) (q (w 0x1d8c3b289050ede 0x14cc5e2450f8be2 0x89411a82008e43 0x2a365e4824903b2) (w 0x1f3c390c2cf0e41 0x1a4c54688470fda 0xf1432086990c92 0x1aa43b18719091e))))) (q (q (q (q (w 0x2a6e16c85f10ede 0x8d412783850765 0xe1612481d9046e 0x13fc1678add154d) (w 0x2a9431c8a7e954b 0x2a6c1c2822303de 0x190432486df0d26 0x32406581170232)) (q (w 0x1bac01882d90a1e 0x3ec081876f0d52 0x123c1e280ff0202 0x143e2f887630e32) (w 0xa5436fc35d077d 0x2a14113818114ff 0x19f43228017003e 0x40407d876f0d52))) (q (q (w 0x1d8c38c848f078a 0x241423b8479087a 0x2a3a54dc5f10eca 0x1ffa53bc3a514ee) (w 0x2f22516c85b145a 0x274453b46a18d42 0x6040f78295145a 0x7c5428223044e)) (q (w 0x11e454d8347002e 0x1dbc354867d08ee 0x3fc0818765120a 0xeea54dc5f10ec6) (w 0x21c1c4809710ae 0xbcc123823505a2 0x71c12481d904a2 0x179c3b7866905b2)))) (q (q (q (w 0x2a443f5819d06ba 0x29fc11340978b02 0x1fac3e6819d012e 0x2a341f886631522) (w 0x190434c86490d26 0xb643b786a9078a 0x17c43b18719091e 0xe260e382ea812f)) (q (w 0x21c04c81b10775 0x88c1138271052a 0x2a3c525835b0712 0x134c23a843b0882) (w 0xfc404b86ad11f6 0x1a6434989fb151a 0x190432480070cc6 0x32406581170232))) (q (q (w 0x143c1d28a9b017a 0x3ec08080ff078a 0xc416c848f0206 0x24143b786690d52) (w 0x17c43b187190eca 0x3ec1e18644812f 0x211c42e87ec822f 0x3fc08183b10363)) (q (w 0x89c11181ef150a 0x45c00b86a9003e 0x19f40808477087a 0x241423c80310ede) (w 0x29da287c5f10eca 0x1aa411382950302 0x28b2356c5f10ede 0x143c35689d10dbe))))))) (q (q (q (q (q (q (w 0x89c0c081ef052a 0x5c00f8a850446 0xc408180ff022e 0x1dbc33e81010d52) (w 0x241423b8479087a 0x1052287c5f10eca 0x18e40d844158ad2 0x136422d853d03de)) (q (w 0x257c3b289051786 0x1c7c32680ff0192 0x1d8c00389fb0c7a 0x1a643248693151a) (w 0x40406580bf0c82 0xb643b786a90206 0x123408c85f1097e 0x1ab420d84fc8d5b))) (q (q (w 0x1cac07f8097097e 0x143c06580bf0c82 0x45a356c0310202 0x3fc27e41178202) (w 0x107408086410e56 0x1ab423a81170836 0x17c43b289050062 0x143c05f80cb012e)) (q (w 0xa541c48226817f 0x2a3c1ad81b514ee 0x2fc07f8103074a 0x2f42f8876f0d52) (w 0x2fe28781190192 0x14cc347869d1519 0x13f45e2872b0e5a 0x1fbc213842105b2)))) (q (q (q (w 0x2fc3e8808d059e 0x40c08080ff0232 0x17c43b786a90062 0x143c06580c9012e) (w 0x2fe39884fc812f 0x2a3208cc1b30a09 0x190432486990d26 0xe2620e8bc28367)) (q (w 0x7dc58782490445 0x108632489c70d26 0x892287c8f110b5 0x216a356c2230492) (w 0x2dac39344ff89fe 0x83c09c8b3106a6 0x12dc5e2817d0422 0x17ac3e4819f073e))) (q (q (w 0x3fc3f38031104e 0x25c081881b059e 0x5c322420f8b02 0x4740c6820e8fa3) (w 0xc407d81010fa2 0x10f43b7867d103e 0x1d94482847708f2 0x5ea107c0970be2)) (q (w 0xa0402082450276 0x296418385db1662 0x206c3f38a6f071e 0xd6c2f5810301fe) (w 0x3fc3f3819d0b02 0x3fc03d881a82f7 0x25c107881d0206 0x206c532871a80f7))))) (q (q (q (q (w 0x3fc0bd881d0fce 0x1f2401888270206 0xc604b807b0192 0xb9c1638b2b0691) (w 0x290203dc833039e 0x25e0e782e7066a 0x20c40bdc9010fd1 0x1d6c161807b012e)) (q (w 0x108c26089c70a1a 0xf1432486d909b2 0x25e30f82e680f7 0x1fa20cec989039e) (w 0x195403d819d17a2 0x3fc08081030e7a 0x11dc23c843d099a 0x1d443948765120a))) (q (q (w 0x1c6424783c5174a 0x17c43b780fb0ec6 0x40407d86450296 0x1d8c38c848f078a) (w 0x241423b8479087a 0x21ba107c5f10eca 0x874215471b9356 0x257c3b2873d138e)) (q (w 0x211210ec3c50ec6 0x1fbe41887e914ca 0x73c40fc33705cd 0x1ec38d87ef10af) (w 0x3fc081873d0caa 0x1ca40808477087a 0x123c1e28ba50ea2 0x1dbc07d87630e32)))) (q (q (q (w 0x17c43b2890508f2 0x27440ce87ca80f7 0x11dc3b7865500f6 0x83c2f88765120a) (w 0x1f345e787c480f7 0x3ec03d8644841f 0x1c6424783c50202 0x11dc23c843d0ec6)) (q (w 0x1ee2f88765120a 0x133403d8bcd1509 0x24143b7867d08ee 0x2cf203dc5f10eca) (w 0x20c43f4817b0ba2 0x3fc081807b019a 0x443b0407b8062 0x21765ec87e88e37))) (q (q (w 0x241423b84cd01fe 0x163247dc5f10eca 0x28b6173825784ae 0x195447d8989039e) (w 0xf145d287510ede 0x10f43b18719091e 0x1d94482847708f2 0x11e43b183470be2)) (q (w 0x17c43b2890508ee 0x13340ce885c868f 0x11e421e83470c8a 0x24143b7865508ee) (w 0x3fc08080fb0eca 0x1d8c38c848f078a 0x2c3b043478be2 0x13b426f8139001e)))))) (q (q (q (q (q (w 0x2f640be863508c2 0x20c409cc38f127a 0x268c0da85810fd2 0x3fc0818347019a) (w 0x23ee21484d8868f 0x32c0a1c1431509 0x1dbc33e807b068e 0xc42f88765120a)) (q (w 0xd1e08187ee80f7 0xb0c3cd83371211 0x73c4d482e70aee 0xf0c3b786551312) (w 0x17c43b2890508f2 0xd1e07f83469353 0x10f408b49a99352 0x45a52cc47708f2))) (q (q (w 0x11dc23c843d1352 0x45e2f88765120a 0x1d8410a80610a81 0xa3402089c30a8a) (w 0x174416b863702fe 0x113c0bd839f11fe 0x1fa44208ba50856 0x20c407f87e9033e)) (q (w 0x19540ce81030f96 0xf0c1e88b3b0ede 0x274423b8479087a 0x1d94482807b022e) (w 0x1fba03dc0310be2 0x1d442c6411781fe 0x145c1738b2b174a 0x19541a38989039e)))) (q (q (q (w 0x11e421e83c30e7a 0x1d944828a5908ee 0x1f2a0bfc5f10ede 0x5fc4e8819d14ce) (w 0x11dc2668a5900f6 0x1d94482876f0caa 0x45a03dc0310be2 0x1ad208bc103019a)) (q (w 0x18e408b417f8c92 0x16040da8138822f 0x20cc41880ff0fd2 0x3344d181170206) (w 0x1c6a03dc07b0062 0xe2208bc00b001e 0x13345ec41398846 0xd1e0818830833b))) (q (q (w 0x2414065867d0285 0x1ec2f8876f0eca 0x1a6429b8bc880f7 0x9c4490823d08b6) (w 0x2402065c223044e 0x74c17341438586 0xce440841d3866a 0x2994480882f0586)) (q (w 0x206c40c80cd103a 0xc407f87e70206 0x67423b438980f6 0x1d944828819019a) (w 0x3fc3f383890be2 0x1cd2018c07b0062 0x59402d80291602 0x179c0f48021024a))))) (w 0x21bc25d81af01ca 0x2df439a40218f9e 0x41c3f681a51616 0x125815e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(16,4624934141284984243526670511243292),(19,548888),(20,125355601207437),(22,125359158239381),(23,604186074354943536044875022504),(24,6198651001501764984857),(29,555390006766091927471543128739875767263260),(34,968365188880334983),(47,7969808679346279424133),(61,50779349004302458756079641),(64,7563885732482690171016),(70,1491011),(75,93091900287288364071419924),(82,1139539361270186141),(84,779210706197266572),(85,792717656788680840),(86,815243895826202664),(91,1044962121640173764),(92,2150150839503328814783444000325636),(95,1837520880809918494),(98,10330320812410021150725),(101,147287522707013276751996913413756431298425727676533876182610935814),(109,125908376821907),(112,128655813943456),(115,222108194734179),(120,8449599696438547423365),(121,972894631594729605),(123,954862087519248519),(124,14698610903),(139,8634058124478226268212),(140,14765236369),(141,16980123805),(146,65289078624149930934534163),(151,9003056068993060544676),(153,2150128559605231334346751075393563),(156,8276064949556819588051823053258756),(160,16979976351),(161,12282224691),(163,11363757329598631878676),(177,8117436686676624883865),(189,824257699801104414),(191,163425616602537183589726994436),(197,106115154387104),(208,972864940955304081),(209,1031430430090764457),(211,118761551569053),(212,3991973603655482048055875720232058106662666244),(216,7084364967100782395422),(217,3300651863796856685990537217635618789364121604),(223,224307217989731),(224,213861857525859),(225,139104932954300),(226,186922681524277),(232,107598235323386772274356229),(233,11363649248705133256724),(235,10773348923201055662084),(236,10773348927599370608644),(245,73752887527039391577047172),(252,108203325431501441642864647),(253,3456759802610970310560007358970267057571020804),(254,10846928735012546469894),(255,10847144912192706764806),(256,10847144912193109417990),(259,15570952368),(263,702629715214843932),(270,37272495583982195404823334027807910945160658206724),(286,1769972931565568044),(289,1135011022027219100),(292,10773348927599706152964),(294,7261835529744121302002566739337252),(299,1639378441399271485),(301,130870204740245898366582796),(315,139103724642463),(319,130870278536229392593764366),(324,12282405039),(325,8194816467083355486296141260275716),(340,1053948428160475281),(341,106115624304815),(346,13208364209366676987945),(358,106115019661366),(373,103366241058964),(378,1139516820744831124),(390,1396149423549374502),(393,14905252968024146075666),(398,9261116804849248575636),(399,16980435007),(400,990910129817165977),(401,14496817297),(402,118761685901447),(419,819754094066827289),(423,1053948428361777309),(425,1053946228801650845),(433,127008022667411),(435,16980025517),(440,127006546518191),(450,435614272394344895560249314996095111380996),(457,13208364209916567396422),(460,1053969318680010888),(480,139103590424749),(483,16980418736),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(491,1459212463857246212),(492,1459221259950268420),(502,15053034108739421585474),(506,1468229558850871302),(508,15369674888),(512,15503401095),(513,118761551298717),(515,1035945575865442438),(519,10330307299411780313096),(522,125907370541192),(528,27038940065497935760720324146815004708817416011780),(533,15053020595190753755202),(535,112709740839044),(536,113809252466820),(538,138554036224207),(539,120406322233476),(540,67797889194714520402310277521419411497),(545,2072789),(548,139101979844796),(575,59488916139411384282406208302727102489),(577,990910679573102740),(578,9003002018649833898131),(580,139102718173332),(586,118761685827731),(590,2040023),(591,1612355193965158407),(596,2072825),(598,9335097462319832539309),(600,2040021),(603,100617260679327),(610,15385134048311526514714),(613,9003042531802678108308),(633,14429986969),(639,6715430062539263098908),(641,14496768145),(644,169880721203220),(647,8117436687227991064630),(649,15436906723),(654,124836348752408469752414226),(661,1062977070777794724),(664,1040457420756091049),(671,2039961),(673,2040039),(674,131404995559591),(678,127558852591782),(687,16712106153),(690,14429659271),(691,127558852845766),(698,16711876777),(703,139104127295679),(704,235),(705,8560316189677756973254),(706,815246101023473692),(710,1639378441399271468),(718,1135037413527748780),(720,201218077605934),(737,11363649242107861958661),(739,139095536541757),(748,14765695136),(749,1031424932129906845),(750,2040037),(751,127005875388585),(761,125908847075538),(762,139103590383803),(763,13208945174268498165830),(768,107606942200102012205047885),(769,1751968433023172666),(780,107599010100150316762169380),(789,139104060407996),(790,11363577188362718978073),(798,1751936540138848260),(799,229254349103124),(800,1769950938648330244),(801,1787965337157812228),(802,30225949706249592599789572),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,945855437886095507),(808,3481897),(809,3514653),(810,3547445),(811,1098981675453816996),(814,3350793),(819,3350799),(820,3547409),(821,163423802254450952530827460612),(822,3252501),(824,19949268407122526182883332),(825,3252503),(827,139104663568468),(829,4464580457792821952520),(830,3547417),(832,139104663273524),(833,3547421),(834,3547423),(837,3350817),(839,3219749),(840,3285285),(842,3350821),(843,3186983),(845,3252519),(846,3285287),(848,8296238419832624837505483630772230),(851,16845750444),(852,3547433),(853,126034501461787381667758092),(854,6004316231099598000573751083728900),(855,1783483730447679532),(856,1819512527466643500),(857,1842030525603495980),(858,14905230450026009223186),(859,14352044320389790793794),(860,14499618272979467206722),(863,14794766178158820032578),(864,14942340130748496445506),(865,15237560095721850101786),(867,2531609),(868,160950945671151468505186172948),(871,589428548463732511108972005697780283940902),(872,3547447),(873,15369183365),(875,15503646879),(877,3350845),(878,3187007),(879,1139516820744962208),(881,1302681),(885,3547457),(886,3187015),(888,3252549),(889,3285317),(890,3318085),(892,3219805),(893,3252551),(895,1031427681311695017),(896,118761685328007),(897,14610298737421724516418),(898,229256362475570),(899,1837536825943212090),(900,1819522427433730106),(903,1130509071734243476),(904,12581242475300793319484),(905,14497095833),(906,3514709),(908,3383639),(910,3318109),(912,6752323574879898280039),(915,756685010740740136),(919,1026900988382969956),(921,954843394345042004),(922,864771401797632064),(923,1134987379439861884),(924,963850593599782998),(926,3416421),(927,3481957),(928,959366238378950809),(930,31133566412661804285370376),(932,24093073512),(938,819735405523927094),(940,623995531359238162279860240532),(941,227057339220018),(942,1035908187637710950),(943,684627416702812184),(944,810728206269186100),(947,28253823080),(948,22885113960),(949,1139544858761207973),(950,16980435134),(952,657604719426961424),(953,1387163114612752404),(954,881506399244266231986032812052),(955,1134992872366907445),(956,107598382910851808959569961),(957,126034354072493372836585513),(958,3416445),(959,51177427936563469212387987540404125700),(960,886458763938104537795170590758),(962,125908578640008),(966,544994935452770340),(971,1117012568181407864),(973,513166414500880521990613024570865698897924),(974,981897982155816976),(979,9335079442970970595496),(984,1053948427958984857),(985,125908578009221),(991,1139516820744765464),(995,9335178529859219923118),(1000,30225949706249592599814150),(1001,76473007690308537493561500),(1007,139103925969077),(1010,20737630312),(1015,810716106271916062),(1016,711649014467035166),(1024,1139539361538752701),(1025,128655813959837),(1026,1031423831812808851),(1027,1878069770868924493),(1028,76170776109298042581254292),(1029,1035953266741813289),(1030,107598235332395619655786537),(1031,16443564239),(1032,4464580473187864035348),(1033,626473226745202337637497864212),(1034,1139532214645030940),(1035,139104597344356),(1039,11363487112520337170452),(1040,130857454837965),(1050,1031424932129833108),(1051,9335178535360200933549),(1060,16980238526),(1061,14429659281),(1067,93091014645392451370721300),(1070,990898032973611038),(1071,1134975279442591774),(1077,981897982156210240),(1081,92919471218836),(1083,128655142830252),(1084,96716463925156081215733777),(1085,465523892308108917260761160676294680166404),(1086,1139510773430009884),(1087,118760544739464),(1088,11342708889),(1089,32040039506528530462162974),(1091,1116972980930379896),(1093,129757943226544),(1098,981901280825409620),(1104,981902380337037398),(1109,14698602694),(1116,129757875667113),(1118,869298644079460476),(1120,99517413433477),(1121,12752183477),(1122,6383316631413488566420),(1123,128655814025388),(1124,11363577188362450542617),(1125,9002880402216092672153),(1126,3383607),(1127,131403921899695),(1128,1139539361270259893),(1129,9335115479466718453917),(1130,1949907),(1131,16980418780),(1132,139104060408021),(1133,11363464594523139842073),(1134,1067469668241670228),(1135,134702322122872),(1136,1134995625105424414),(1137,118757927362696),(1138,14563606552),(1139,139104597278908),(1140,990909030104211609),(1141,1116981226327506974),(1142,626464157476630468185081511990),(1143,139102986404021),(1144,139102986444981),(1145,139102986346669),(1146,128658364006559),(1147,16778797215),(1148,67797524113813001131334822133936701444),(1149,12839492380485755699228),(1150,16779108542),(1151,12282282143),(1152,12282380447),(1153,26296571794562482897592324),(1154,3416405),(1155,10404369007379187195922),(1156,864788990829002777),(1157,127008090284242),(1158,14765236377),(1159,139104597409980),(1160,14497276039),(1161,2040024),(1162,92919269892244),(1163,1053948428160475305),(1164,990910679573176468),(1165,106115489931424),(1166,1387138925356941332),(1167,139103590645948),(1168,262470492037476332793191841836),(1169,131407344517292),(1170,100617260703879),(1171,1098995419684708499),(1172,106115624304809),(1173,118210855846020),(1174,846776247359185044),(1175,129757942775983),(1176,1139538264442929327),(1177,1139548159443738805),(1178,106114684543129),(1179,1139516271324741790),(1180,13758627997),(1181,8560185559446818193543),(1182,12953313422),(1183,127008761110697),(1184,1139548159443640477),(1185,4501446939737518915604),(1186,1053947328648847525),(1187,3416373),(1188,11363464595622852796441),(1189,2793781),(1190,31435797993682745161973780),(1191,139102986346653),(1192,1139511323186667668),(1193,106115154436265),(1194,128655679742124),(1195,810736453880905780),(1196,963858841211682880),(1197,139102986403949),(1198,1139539361538695328),(1199,3383655),(1200,118761685704870),(1201,139102651064516),(1202,16980312269),(1203,14496817305),(1204,125908578640070),(1205,139104999612573),(1206,130857454641349),(1207,106115624149152),(1208,127558718169257),(1209,139103791587497),(1210,9002984002601856114836),(1211,972865490979594373),(1212,1044961022799683748),(1213,2072814),(1214,1040437629077045417),(1215,1053948428361834670),(1216,1139539361270243502),(1217,89464347885020807342129157),(1218,262473514794756239832709087236),(1219,1396149973036736550),(1221,544992735691186244),(1222,9224471039422762541239),(1223,89464348029142593159110694),(1224,1053946778691666089),(1225,9335151503865624019122),(1226,1053948427959009437),(1227,1062977069301235887),(1228,15973810349),(1229,36573843420999817516859428),(1230,9298230998519359766732),(1231,7895855029175781105673),(1232,128655813763229),(1233,810733700538114069),(1234,7084401004151520624668),(1235,1098977826827509908),(1237,1139516263136411678),(1238,9335097462319832473764),(1239,186930197921877),(1240,16980492478),(1241,819741999438938137),(1242,8560320698775009263749),(1243,118760544739481),(1244,68629589685390789185838208370570854418),(1245,8523260544995784310824),(1246,869295345343258784),(1247,186926976696405),(1248,1135007172259709015),(1250,972870438983245972),(1251,30830486412040401280090116),(1252,3166850113202627131669033295454382120826470417),(1253,55314924080981030422544519),(1254,113260906135695),(1255,6715317451105014849557),(1256,1531292598487195668),(1257,1531292598487195673),(1258,2040052),(1259,16711590057),(1260,14295498909),(1261,2150190453584585897409895756611588),(1262,8633945526239661129876),(1263,16778797239),(1264,544992735825420358),(1265,14905446628855839596585),(1266,139104597156028),(1267,1053948427489362077),(1268,109413689344135),(1269,249),(1270,972869339471618183),(1271,1053948427959181472),(1272,1135034108012314654),(1273,106115154460838),(1274,139105000005820),(1275,118208238657672),(1276,7969952822025031950489),(1277,15238812103562534223890),(1278,124807187701924),(1279,127008962560166),(1280,2048231),(1281,124806717800596),(1282,968391031027835033),(1283,15973785776),(1284,3099395315889445421062),(1285,127005875388551),(1286,9335115476717939490980),(1287,15089819494550180372486),(1288,9298023808193663434908),(1289,13208364209916567396390),(1290,128655142854828),(1291,8486529194685113376822),(1292,12953510069),(1293,389327891109150983242244042177918917541894),(1294,959375034069352613),(1295,127008090144904),(1296,76473192193778621430956192),(1297,1044962121640239237),(1298,8412679160296561352741),(1299,1139539361538744494),(1300,1531292598487392285),(1301,564567155771003225575670390932),(1302,901313440463150630997365915668),(1303,14496825437),(1304,1134993975636664350),(1305,1556652),(1306,12282405023),(1307,128654538801311),(1308,1121499673590669476),(1309,1761415),(1310,2150158272886700134584118252052486),(1311,2072766),(1312,7383678546517717019819654160678953),(1313,19948161548430509430849540),(1314,7121262956098378498064),(1315,49187399129987718660769329979488239622),(1316,139100838273117),(1317,106115690315806),(1318,15237560103968791109682),(1319,16980123807),(1320,108202698242201285109932073),(1321,118761685926095),(1322,15973466235),(1323,869298093987987615),(1325,247607956756593339174915981316),(1326,186923151433795),(1327,104465887019047),(1328,15571148976),(1329,7084252332579876970517),(1330,16980041887),(1331,14765531293),(1332,37480722203628425615786028),(1333,1639378441399271473),(1334,567611593208238103180267554874140695871508),(1335,1098981675453816980),(1336,2072807),(1337,139100435562550),(1338,1603340298196131876),(1340,262470492037476332790507159556),(1341,819742003801284632),(1342,869299741644218392),(1344,9335079442971306139816),(1345,13208337187768912715823),(1346,10330559509787811454981),(1347,1031424932129874068),(1348,11363649242107862130708),(1349,7121258459652959666300),(1350,3300910509964962717898521519793856967237222404),(1351,815237298756435996),(1352,1139516820879220884),(1353,106115490046128),(1354,1044931881915957381),(1355,1396220891536703526),(1356,1892528),(1358,12282405030),(1359,13134550210374026240036),(1360,1139544860908757149),(1361,954848886466486293),(1364,1892542),(1365,134702322122836),(1366,869295345342267422),(1367,15503999191),(1368,19949194611139032291262468),(1369,703169589535524665697258078220),(1370,108312969494662),(1372,89464347758918367367462917),(1373,1126030764431302828),(1374,127006882168968),(1375,128655813984433),(1376,386605299826214757733571640212996665507844),(1377,1603340298196131908),(1378,2072783),(1379,8634058129426028748932),(1380,869299194305028256),(1381,11363577191111095369757),(1382,15705055404),(1383,1892567),(1384,824258248886419496),(1385,10921224649951181832200),(1386,1022575348155624620311491878933),(1387,126035128849273411609174061),(1388,130857588760753),(1389,13208332683068297371689),(1390,16980025501),(1391,14497275975),(1393,207264116547604),(1394,139103925870751),(1395,16980041909),(1396,1071983720276967590),(1397,11745460383),(1398,8486326530506415734918),(1399,972894631259308180),(1400,14430126151),(1401,4464575970687882534953),(1402,16980123831),(1403,73752444949314404689027219),(1404,16712106200),(1405,11437445230550093045801),(1406,16980287693),(1407,16778649759),(1409,963857187447693337),(1410,15839592679),(1411,855784546461147305),(1412,12544240884268098854917),(1413,972877036053012613),(1414,139105000005852),(1415,89464348038150891925479432),(1416,128658364178609),(1417,14430126233),(1418,127558718431408),(1419,16711983320),(1420,16711983257),(1421,7969817696441138839687),(1422,1556591),(1423,12953510066),(1424,139102986404013),(1425,950343643813716100),(1426,14497276051),(1427,108203325431501442180112422),(1428,1031443076219551892),(1429,13134550210374361653293),(1430,959370086871089300),(1431,9003056068993060610221),(1433,12752183335),(1434,8117436686677362835496),(1435,2150190453584401461496005454520324),(1436,1761440),(1437,1531276106215890964),(1438,16778715295),(1439,70729281737444505093890196),(1440,1387141674270367764),(1441,102766664381343384522686549),(1442,8560140525649903517832),(1443,9002898420463094104198),(1444,120960775872665),(1445,1535760461839351828),(1446,1556655),(1447,104465350000799),(1448,14765260953),(1449,14765531289),(1450,1053948427824922784),(1451,14430150866),(1452,27649843304),(1453,1892563),(1454,1802455),(1455,206716307021865),(1456,16979853469),(1457,2048175),(1458,16979828889),(1459,14765252761),(1460,3300654586388159899674493626128887334977028100),(1462,1802453),(1463,127558852821199),(1464,70126147096801536703266948),(1465,1031427680908943508),(1466,130857722962095),(1467,1387199398966370354),(1468,1695934),(1469,1387199398966370324),(1471,1139511323186725012),(1472,1044961020786090148),(1473,1556659),(1474,118760209064084),(1475,11363649245956354228265),(1476,10738671764),(1478,1387141674538803236),(1479,89464348029149190027550728),(1480,8818588628805050089668),(1481,106114214781081),(1482,118758598451348),(1483,106115489988767),(1484,108203325431501441642840071),(1485,981897982155882520),(1486,117110136324243),(1487,1139541563313414316),(1488,76473782561669116780339374),(1489,14430027929),(1490,1842020080779730948),(1491,1468229559052197894),(1492,869295345208918175),(1493,99516809379901),(1494,13208422760010325221414),(1495,9003065050900527988884),(1496,13208337187768711503919),(1497,8782753830908295178455355725520932),(1498,118208842637460),(1500,544992735691186196),(1501,10330361346455935025169),(1502,2454429081982990209009982887862276),(1503,9334917296341552373918),(1504,6896266881057855160135903675990020),(1505,67797524066769466065293509006912405508),(1506,8486326530506013008029),(1507,1035927428419862556),(1508,6004321182859828938078344638955526),(1509,15503728809),(1512,14765252765),(1514,12839492372788234780700),(1515,307041169708493860410606764060),(1516,14765531295),(1517,569510453078413958819977871388),(1521,995408780232728640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac3d18add0f85 0xecc0c08b50833b 0x1ad421c830f03d3 0x2d4324864d0626) (w 0xc4e4af850d0eb6 0x27c42f38aa1041d 0xc4c4e38bc7020e 0xe421e84cd004e)) (q (w 0x83e0ce8719091e 0x8840e5834b03d1 0x1d6c17c82cb13c6 0x271c36c850d03ee) (w 0x8410781090c92 0x123c01c84cd004e 0x860ce85150e32 0x674010890d0f95))) (q (q (w 0x108c26084d1099e 0x1aa437587630062 0xf5426685f10ede 0x1eb453287a48043) (w 0x83e084810703d3 0x26c45cf83a114f5 0x10ac1f887bb0b5e 0x239c4c0820f0c9a)) (q (w 0xe401385e711e6 0x1e92189c581091e 0x41c1fa87ad0e42 0x1c0c32686fb0212) (w 0xd2e01c80270856 0x151c4cc85cd1575 0x1eec3d685610b46 0x2f443d243898b02)))) (q (q (q (w 0xfc41c4810f0787 0x1f0c4e887a30696 0x133401887ab0626 0x1c6424783ef087a) (w 0x11e401083d50ec6 0x17c43b2890508ee 0x60410d83b28697 0x16345a88a130f1a)) (q (w 0x8e419683150b42 0x26ac3ad8a6d046e 0xfd426c885f0a1a 0x1d4c08480b5020e) (w 0x193437d871f0e9a 0x10ac38186b70d72 0x257c3b786eb004e 0x11dc21e84cd0ec6))) (q (q (w 0x241423c83d50072 0x28521c4c5f10eca 0x1604437884711e6 0x1b662c08a148a83) (w 0x12ec37dc5610821 0x1b64390c8530e37 0x25ac2c2474d91e6 0x1616266860511e6)) (q (w 0xeca3a6c3d10e99 0x5d4098815113c6 0xdcc38f84d9030a 0x41c46186490c7a) (w 0x15043a6885b10be 0x1a143758031004e 0xfbc21e84cd0ede 0x1d8c38c848f0072))))) (q (q (q (q (w 0x54601083d50be2 0x1d3625d8b490fd9 0x69420885610ff1 0xf444c4c4bb16a2) (w 0xfbc2668151021e 0xd2c1c483f108b2 0x241423b84790042 0x1c6424780310eca)) (q (w 0x20fa0a8c5f10ec6 0xe261f783f10df6 0x193408481070fdd 0x54425d83890856) (w 0x10f41e88031004e 0x1d8c38c848f0072 0x11dc23c802107aa 0xd2c2f88765120a))) (q (q (w 0x2d4308875a82a3 0x14341f8842b0c9a 0x6bc3ed43898072 0x1bee25d8b510df6) (w 0x1bea4d4c3651455 0x1d8c01880270712 0x10f41e884cd0be2 0x1c6424783d507de)) (q (w 0x274401085f10ec6 0x11e423b834b02a2 0x862f88765120a 0x4ac06c805b0e6d) (w 0x2a0425d8b0b024e 0x255c5a841518372 0x43c5ec87a48697 0x1eac1c4ca190f5a)))) (q (q (q (w 0x3941ad8a2a8df7 0x845a986fa9387 0x241423b84cd0062 0x271a010c5f10eca) (w 0x2d4003851d0352 0x1094214857b0eb6 0x9c1ea80210afa 0x11e421e895f0062)) (q (w 0xe43b2890508ee 0x17c43b18719091e 0x133446b87c28043 0x168c52a451d8f72) (w 0x7043dd839f0eb6 0x1bbc1f887ad0f4a 0x261408480b5020e 0xe4013864507b2))) (q (q (w 0x285608c878893e3 0x5c00f82270542 0x274426787a313e2 0x123c3b786a90a3a) (w 0x10f426687630e32 0x1d94482847708f2 0xe243d7451d8be2 0x11dc26687ab0a3a)) (q (w 0xe262f88765120a 0x49632284bb0249 0x20ca28ec0e512a1 0x49601c843d024a) (w 0xda402388e30f89 0x1d6c29a88e70d5a 0xfc44c284c109a2 0xf6437b8695099a)))))) (q (q (q (q (q (w 0xda625d85e7087a 0x180c1c28239148d 0x1d6c2c282a1031e 0x2a340738423009e) (w 0x1bd405a836907ea 0x424083885f0fde 0x1b7401380390c8a 0x1a5437786ed0d2e)) (q (w 0x10f41ec86f70cba 0x1502092c027024a 0xda6419874d021e 0x20f21c2c30509fd) (w 0xe1227fc84511ae 0x1304268875b0586 0x4cc1bb8174870b 0x13640898085030a))) (q (q (w 0x248438f86730cce 0x9c35b87030856 0x14d435081be810b 0x4c40ba45358446) (w 0x1364089818506ee 0x1a7c37c823d0c96 0x11641f88bc90d32 0xe429a8385010a)) (q (w 0xa8411181ef04e2 0x2622042c227053a 0x13fc042810f03ee 0x5c00f822306d2) (w 0x1aa437581250006 0xf44266876f0d0a 0x1c6424783ef087a 0x2eba042c5f10ec6)))) (q (q (q (w 0x17ac0728125859e 0x20cc4328a8f108e 0xda631c823d8b02 0x1f440fb89830c89) (w 0x68625d81a0870b 0x43c08483851311 0x9c04289d106d2 0xf44266876f0d52)) (q (w 0x241423b8479087a 0x123c01c83ef0eca 0xe242f887630e32 0x1ffa042c0310042) (w 0xda60dc86df126a 0x2cfa1c2c4cd16a5 0x6bc072816306b6 0x14d62c083a5151e))) (q (q (w 0x14d441888030f95 0x6e45aa45358b02 0x180e42e85858b02 0xc41c483850109) (w 0x17c43b2890508ee 0x18e445d40858042 0x11dc266838591ae 0xe262f88765120a)) (q (w 0xbb41dc86091289 0x22ec1ae89330dbe 0x6e446587dd13a2 0x17ac161838910d2) (w 0x1ef442088a90eb6 0x84042857d0af6 0x241423b84cd0062 0x16042f887630eca))))) (q (q (q (q (w 0x1f3c28e88468043 0x7cc490408590de 0x25043ec42ed87e2 0x1f0a1c4c60511ae) (w 0x270a28ec7ab0f7e 0x2143d7465d835a 0x199e08f8412810b 0x29e2108c2110a95)) (q (w 0x152e06784d109aa 0x89a339c0151571 0x2b4a350c0150036 0x2ef418280150036) (w 0x150442384d7059e 0x17c43b786a9099a 0x1504087874c8a83 0x21f22a0c4cd0f5e))) (q (q (w 0x2a7442d46dd953a 0x7bc36e86390dbf 0x2ef400a801b0446 0x1b762f8876f0d52) (w 0x278c112809d009d 0x5d41be83770402 0x152c228845907e2 0x1c32d869913f6)) (q (w 0x53c33886410c92 0x1b74067815302aa 0x1a1435480b1004e 0x123c01c876f0cd2) (w 0x5562f887630e32 0x253c36ecb670f89 0x1e8a37cc60f033a 0x2d9c3ff47bf942a)))) (q (q (q (w 0x15f42bd875a9007 0x1b7648686dc90bb 0x1a8415088cb8f7e 0x1dbc35484cd177a) (w 0x24862f88155021e 0x1e2a49ac7bd0625 0x2d424a0c1a5036e 0x253e1508941099a)) (q (w 0x1abc0e583f1037d 0x2174110875b0a96 0xde417c82fd0e12 0x55c0a983b306ea) (w 0x190c32684d709a2 0xe405880cf0c92 0x13344a7893482af 0x33c26a84d1021e))) (q (q (w 0x1aa438c848f02ae 0x17c43b1876f0dd6 0x200c3e14375804e 0x248426b837506f3) (w 0xc42a08155021e 0x2d0a0aac4cd0042 0x1d9448280470976 0x1c260dc82f486eb)) (q (w 0x1aba49aca910f5a 0xcd417342998532 0x92c173494f8392 0x2e243d549518392) (w 0x15a42084983817a 0x28b43ba49898976 0x6e409149c3839e 0x1de42e3877a93e3))))))) (q (q (q (q (q (q (w 0x257442845c788ea 0x27452147798b02 0x954515c227142b 0xd2212ac0270496) (w 0x6e45c44a2d89a2 0x2144194a478f86 0xbb434d8bc8810b 0x159a176c2230d5e)) (q (w 0x73c32245678ab6 0x270c3224a55887a 0x1d4452a82e70c3a 0x1dbc32a80270c9a) (w 0x11dc23c843d0e7a 0x123c01c8765120a 0x29562f887630e32 0x29664288a650fed))) (q (q (w 0xca430e8379123e 0x41c17282e3039e 0x28b253bc4cd0592 0xeb432382ed0daa) (w 0xb1c30e895104e2 0xb941738223044e 0x9c52a81cd002e 0x123c53b8039087a)) (q (w 0x11dc23c87630e32 0x1aa432a8765120a 0x21a230ec5f10ede 0xb0c4548b1f070a) (w 0x15dc42a885d0eea 0x1dbc32a87630c3a 0x241423b84cd0e7a 0xf621c2c5f10eca)))) (q (q (q (w 0x10f426c87250de6 0x1bbc1f881c08c3b 0x185c3ad83d9130a 0x8230ec43d0c3a) (w 0xeca1c2c031070a 0x8941be8a430312 0x192432189e30d5e 0x1b5601389db004e)) (q (w 0x1f640d78b510f71 0x1f8a379c8d70f72 0x73c37987c3121a 0x254631c84cd01a2) (w 0xdcc3798bb310b5 0x89c52181890766 0x1bac16382db13c6 0x18e401386490d52))) (q (q (w 0x271c20d803a945b 0xcd4195822113b6 0x34451682e1075a 0x195435480c301a6) (w 0x9c50785f10ede 0x1dea01dc639099a 0xec54f852304ae 0x17c43b2873d12a2)) (q (w 0x1d4406180d30ce2 0x11cc0138039141e 0x107c47d403b8c72 0x1ca406886390076) (w 0xee0138039141e 0x23e43ad83f101cd 0x2e7a12bc4d30c22 0x16044aa46118b02))))) (q (q (q (q (w 0x95e12b863a91f7 0x1d94482876305ba 0x34c06186490be2 0x25460138a0f0f0e) (w 0x255626984cf0e05 0x28b64288b1f10c9 0x1ebc43384bb143d 0xa6250fcbb30722)) (q (w 0x27fc4294299853e 0xa641108a1f03de 0x2f240238a43145a 0x18ec26988f907e2) (w 0x241416182c705b6 0x1e1c32183ef0eca 0x34c3208699141e 0x1dbc35489510186))) (q (q (w 0x1d8c12b80270be2 0x19242f88765120a 0x283c3c380d30186 0x1ec443448f9804e) (w 0x16043de88550fba 0x1dec30f863a92a3 0x254447c81cf0a46 0x1cf406884730076)) (q (w 0x283c3c385f10eca 0x1f6201dc0270072 0x15a4295461f89de 0x1bcc30f88f98b1e) (w 0x262445749ff838e 0xfbc06889ff0f86 0x241401d847507a2 0x27fe31c85f10eca)))) (q (q (q (w 0xb6c4f186ab0da9 0x1b560138649058e 0xeb419a832b16d1 0x11044e386d505c2) (w 0x27fc322841b087e 0x1dbc32a86a90dd6 0x30c06980390ce2 0x241401d8475004e)) (q (w 0x235a36ac5f10eca 0x22a445d89ff89de 0x18e406886d50fba 0x8740b684c48dab) (w 0x8040c483f10766 0x89c11082351486 0xb6c28f89e30b1a 0x1bac2df85c1058e))) (q (q (w 0x1924338876f0d52 0xe432086990ea2 0x1cf40e78a75004e 0x9e404e42018eca) (w 0x1e43578a43174e 0xcac11382211482 0xb841d683af066a 0x73c1e98a750402)) (q (w 0x1aa406886390daa 0x1cf43b786690caa 0x198450787510dfa 0x34c06180390c86) (w 0x123c01d8475004e 0x1d9448287630e32 0x27c443242018be2 0xfbc20a421d8f72)))))) (q (q (q (q (q (w 0xf443b18719091e 0x11c3b2890508ea 0x9d41128047043a 0x16f435789db0a72) (w 0x1aa431d86210bfe 0x190c4af877d0ede 0x106c4e3843f12a2 0x1d9448284750c8a)) (q (w 0x1c6424780270072 0xb7c10ec5f10ec6 0x34c06180bd0392 0x9c01c8a0f0f0e) (w 0x1d8c38c848f0076 0x9d606882010be2 0x1ee43ec87b110c9 0x276a1d7c58110a2))) (q (q (w 0x271c4a8821d0662 0x241423a86450836 0x123c01380390eca 0x18ec2f887630e32) (w 0x10541a0825a882b 0x1914220843f0442 0x123c01c876f0d52 0x11d401387630e32)) (q (w 0x18ec2f88765120a 0x88c14c8a4284b7 0x190c10e84150662 0x123c01c802712a2) (w 0x1dbc35487630e32 0x87612d863b0be2 0x4d41c181991435 0x87411b8235053e)))) (q (q (q (w 0x1b84338868504b6 0x190c344867f0cca 0x1dbc322841d0836 0x1d8c38c848f0072) (w 0x17c43b2890508ea 0x1e1c05e8275004e 0x30c0698039141e 0x1c64247803b004e)) (q (w 0x34410085f10ec6 0x1eb44f88846826b 0xb8416183048333 0x1aa411081ef0caa) (w 0x1eba10ec5f10ede 0xe44564425b86ea 0xc1416a824504b6 0x9bc13c809d0302))) (q (q (w 0x1dbc33480790d5e 0xd042c081ef0cc2 0x186c198878d174e 0x290c0cc821d0652) (w 0x1aa41138221008e 0x34c06186430ede 0x73c06889510dfa 0xec23a813507a6)) (q (w 0x18ec05e8765120a 0xe450787870402 0x17c43b18719091e 0x6661c28031004e) (w 0xa641388a430445 0x87601386430d5e 0x2b5c10e83311719 0x30c069863b0332))))) (q (q (q (q (w 0x1e1c3b786550d52 0x25440138039141e 0x4d40e780d10402 0x1d8c38c848f0076) (w 0x17c43b28031070a 0x4d65218bc88077 0x666266815509fd 0x8061d9816d02b9)) (q (w 0x764124833b04a2 0xcb44ed4249830a 0x2740b783b30676 0x9c11382211486) (w 0x4c40ae416f830a 0x271c0b783ad13c6 0x191420d843b0882 0x61434989fb0492))) (q (q (w 0x2ac43388649000e 0x9c0cc8475003a 0x18e41d2803b0062 0x1aa437583850162) (w 0x24143b786690d06 0x1c6424780390eca 0x20fa0b7c5f10ec6 0x11641f88175063e)) (q (w 0x5540a7854b108a 0x1a140588031004e 0x1c6424780390ede 0x1aba124c5f10ec6) (w 0x89212dc37706fa 0x5d404182791486 0xecc196814d0d5e 0x9c321825b030a)))) (q (q (q (w 0xa840988ac08107 0xf4c04183ad13c6 0x19844fd824908ea 0x190c3248007030a) (w 0x6c0e58ab10ce2 0xe9401d8031004e 0x1bac1c280b10c72 0x1dbc34186850d52)) (q (w 0x123c01c8765120a 0x5bc2f887630e32 0xa8405587908263 0x88c1108047052a) (w 0x168c2a781ef139a 0x142c2868ac5107e 0x20c4422852114ca 0xc40aa84730f56))) (q (q (w 0x18e41d2803b070a 0x1d9439e876f0d52 0x1d8c38c848f07de 0x2ae098816f0be2) (w 0x290c19d80730401 0x2c401382270106 0x10e409a4083830a 0x190434c80830542)) (q (w 0xf4c55886710c9a 0x29d40558475003a 0x123c01c816f0262 0x241439e871912be) (w 0x1bac35486850d06 0x1dbc3b287630162 0xc401386390be2 0x5d2041c03b070a)))))))) (q (q (q (q (q (q (q (w 0x54c0a7854b08b2 0x4c647d83068157 0x4c43d6898910a1 0x271c2d0853903de) (w 0x18842de86450836 0x1e1c3ab83ef0c76 0x11d41e880270c9a 0x94c1c180ab0263)) (q (w 0x91c11b8235049e 0x1b8434989fb03b2 0x19c43218649000e 0x2c4013801b1562) (w 0x1df4482876f0d0a 0x123c01c895f0eca 0x2ae2f887630e32 0x1bea09ac5411065))) (q (q (w 0x53e09a84cd0a6a 0x291c49a89571305 0x4d40a784d70a3a 0x1e1c31d414f817a) (w 0x11d400e81538c9a 0xe43b28905029e 0x1d8c38c848f004e 0x1aba0aac0b10be2)) (q (w 0x5ac0ae83450666 0x290c0f98183013a 0x9c32182270442 0x17fc199862082d7) (w 0x91c1a2813082df 0x5bc01386430d5e 0x4c411a821c8263 0x271c0aa816b02de)))) (q (q (q (w 0x106c21d843f0882 0x19c4003864513f6 0x53c23a801d1562 0x1aa405880270156) (w 0x24143b786690d06 0xe44af87650efa 0x17c43b18719091e 0x1ebc38d88668157)) (q (w 0xf4438d883e8263 0x55450c872082ab 0x28643d6416b87a2 0x4c40b587ab02eb) (w 0x26e4215416b87a2 0x18ec0b583f10a1a 0x1924003878713f6 0x11d400e83d30c9a))) (q (q (w 0xfbc01c80ab029e 0x2c44828719091e 0x9c2f887650ec6 0x20c01d83850062) (w 0x20e20d8bd48077 0x119404cc0990545 0x53e50a82248157 0x9c4ed821d0441)) (q (w 0x53e013814e82d7 0x80611081f10d5d 0xb841d683350656 0x10f43224249858a) (w 0x7ea129c47708f2 0x20c5e041fb83ee 0x7ec4e3825b8836 0x9240e781c904a6))))) (q (q (q (q (w 0x1aa436886391596 0x1d94482876f0caa 0x17c43b182c510ba 0x92632687290c86) (w 0x9d626083110e0d 0xc7e48e81cf04a5 0x95a199c74d0f5d 0x19243b182c510ba)) (q (w 0x2414124864d0f0e 0xc401385f10eca 0x9c0a94257839e 0x14e413e80b886eb) (w 0xdd431085bd0bfe 0x10fc4e381f715f6 0x95c23a86450836 0x1b440e781c905be))) (q (q (w 0xb1442e895f0efa 0x241418f82490ec6 0x17c43b786550eca 0xc401381090222) (w 0x1d6c0b580e684af 0x54c30983310682 0x9c32482c510ba 0xcc410e820082a7)) (q (w 0x2e9c22c82550c76 0xb840a9824d138e 0xc7c068819304ae 0x1bf43c386890492) (w 0xc4013864d0c86 0x1aa4088810f0212 0x24143b786690caa 0xb1442e895f0eca)))) (q (q (q (w 0x24720a9c5f10ec6 0x802124c0d3039a 0xb8419a832b13c6 0x1ca412d4201858a) (w 0x1e405542578c9a 0x92c186821c8157 0xc360138a2a84b7 0x266186821f0131)) (q (w 0x1dbc32a824902a5 0x23d43fb41538be2 0x18ea18fc581114e 0x106c322847502ae) (w 0x76411081f7138e 0x1924349864d0f0e 0x5721bac1110212 0x108409b8a43031e))) (q (q (w 0x11d4322841b083a 0x1bac087876302ae 0x24143b786830d52 0x190c33f85f10eca) (w 0x18ec01381110212 0x19343c3824f04a2 0xdd411b81090222 0x241438c848f177a)) (q (w 0x1dbc37586a90eca 0xdde01385f10ec6 0x39c21187070eb5 0x8840fb82fb138e) (w 0x1bac1ba823706ee 0x1d94482876f0d52 0x17c43b18719091e 0x424324864d177a)))))) (q (q (q (q (q (w 0x18ea11bc111004e 0xe940cc43758542 0x1d8c38c848f02a6 0x1fa20ccc03b0be2) (w 0x4d428e836911ee 0x1d6c23a85fb0332 0xbec20d80e70c8a 0x290c356842103ee)) (q (w 0x43c11b829506ea 0x1d94482876f0d52 0x1c6424781530042 0x19343c385f10ec6) (w 0x9c08486490d26 0x66601d81110062 0x8d431085a11759 0xa6411081d9049e))) (q (q (w 0x10840b781f71486 0x106c20f843f138e 0x66426b84750c8a 0x1df4482876f0d52) (w 0x845de895f0eca 0x1d8c38c848f02a6 0x19343ab86430be2 0x9c08486490d26)) (q (w 0x66601d81110062 0xbe4361814d0765 0x18ec0fd818f0b7e 0x290c0e5854b0856) (w 0x2c3c4cd85790c02 0x271c0fb82b50a1a 0x9c326878712be 0xbec13f86ae829b)))) (q (q (q (w 0x1f0a0fdc2cb05f2 0x106c5a887ab0626 0xa4a11ac4250846 0xe842d4808b055a) (w 0x3c0aa87c70fe2 0x2e6c00580110f3a 0x22e2c084dd09d6 0x27043e181a10f41)) (q (w 0xfbc045823482ab 0x55424783f1089e 0xecc0f78181031e 0xc54188830b05fe) (w 0x43c17b85fb0e0e 0x42401381110c9a 0xcb41d941a18846 0x7c417e818f0d5e))) (q (q (w 0x146411382211486 0x2f40fd81a10eb6 0x116422b84250c86 0x1b4439e8199029a) (w 0x55c23a81090222 0x2ef43b786eb0d52 0x1c6424781530042 0x241401880270ec6)) (q (w 0x53601d85f10eca 0x290c17e818f0765 0x72c19d8b8f0442 0x4440848027029a) (w 0x2ef43b786a90dd6 0x123c0a980210062 0xec2f887630e32 0x19343c3863b0332))))) (q (q (q (q (w 0x42401880270222 0x168415a414d8076 0x55e3268757138e 0x8d44a083130f55) (w 0x22c21284230836 0x113c1f781550c0a 0x86c291848f07e2 0xc2c16582ff03de)) (q (w 0x106c2128a6b13c6 0xbdc1d4829702ae 0x1cf43b786d1021e 0x8405e895f0eca) (w 0x1d8c38c848f02a6 0x6643a886490be2 0x19343c3814d06ea 0x42401880270222))) (q (q (w 0x19343c3863b0076 0x42401880270222 0x2b54310408b8076 0x6a44cd85fd0a36) (w 0x123c4af89c703ee 0x5bc357414d8e32 0x8940e5851b03e2 0x2af43dd4155844e)) (q (w 0x4c40aa804713e2 0x1aa40a6842507e2 0x123c1f7877d0ede 0x190c05e87630e32) (w 0x201c01381110212 0x2ef426b847507a2 0x5362f88765120a 0x55e4e38a8302ad)))) (q (q (q (w 0xefa0d0cb970f49 0x86e0d081fb8372 0x1dc151890702b9 0x17fc526415d832e) (w 0x57414c82cb02de 0xfc4098821b0652 0x2b5c0ab8423084a 0x11d41e8814d052a)) (q (w 0x22c31c84d7100e 0x1dbc341810f0332 0x257c3b2877d120a 0x54c0108bbd07de) (w 0x17c43b18719091e 0x1af4344867f0cc2 0xec08881090c86 0x1fa2045c031004e))) (q (q (w 0xa8449087bf16ce 0x180c37d4131899a 0x43c0188131026a 0x1aa43508295019e) (w 0x7423a84cd0ede 0x123c0a980210116 0x1d9448287630e32 0x2192010c03b0be2)) (q (w 0x219201dc86f11ae 0x24cc01d408b8ef2 0x2a3c3e5413189fe 0x19343a889c2826b) (w 0x1fa20a6c3d50592 0x13620a9c83f04ee 0x193439281cd103e 0x41c086842b0d7e))))))) (q (q (q (q (q (q (w 0x235c4548a5909f6 0x5cc43c4157899a 0x69451887770f42 0x2d440c081af036e) (w 0x133401381570f86 0x2cec3b786550dd6 0x241423c8477087a 0x29620abc5f10eca)) (q (w 0x2dec506415d91ae 0x5ce2c7891f0652 0x65e06884cd0de5 0x1ee43ec861f1219) (w 0x25ec18c89228333 0x27d447c82651466 0xf4410dc5810c0a 0x65c23a80d10332))) (q (q (w 0x66625d8506832f 0x3443f18235835e 0x65e0cb82378f86 0x55c2f88765120a) (w 0x20a0abc0310042 0x29a419b874f0e3a 0x253c1738a9f0b1a 0x73c23b87751676)) (q (w 0xa4e0d287c484ef 0x283a14bc19916ca 0x13ec27c842b021a 0xa8c14b81e88547) (w 0xa5e068802707a6 0xa5c39e89050b8d 0xa5e39e81cf14ea 0x1d92156ca710ff1)))) (q (q (q (w 0x88a14bc5f1052e 0xa5c11b42f98066 0x241439e8277046f 0x17c43b786550eca) (w 0x9de01880270042 0x55a14bc03705f1 0x6e4432415784ee 0x22e0b987b90116)) (q (w 0x22c4378b530f85 0x11dc23c84cd07a2 0x5ce10d861e8117 0x1e8a045c1970115) (w 0x2a7c0a6411b8236 0x73c23b847905ca 0x22c0e78297046e 0x1cf401086a902ae))) (q (q (w 0x1dbc32a8765120a 0x22e01880270be2 0x1f0c42d87b10fc5 0x19320a6c58110de) (w 0xb941ea83ed0592 0x73c23b84790eea 0xb2427d867082af 0x11e4172815707aa)) (q (w 0x94a0abc1cf004e 0x241408882490212 0x17c43b786550eca 0x1cc412b84fc832f) (w 0xb1442e8138846f 0x283c06882370273 0x2414013810f0186 0x840cb87630eca))))) (q (q (q (q (w 0x4443b786550492 0xc4013808b0be2 0xc3410f80aa832f 0x197c232825500f2) (w 0x21c013863d0d76 0x190433181cf03e2 0x18f4343819307a6 0x96c4c74087804e)) (q (w 0x1c2c04340ab839e 0x21e162885d0156 0x117412a80790131 0x2ac0f8808708a6) (w 0x21741e9810f0326 0x283c06881cf058a 0x18f435d86870cbe 0x1362043c0270186))) (q (q (w 0x11d204cca9f097e 0x3440e78099010e 0x8040138a0f0e52 0xb8406186490c86) (w 0x4440cb81cf123a 0x22c162824910ba 0x1d8c0108031004e 0x19a432a86a90da2)) (q (w 0x1d9439e89050ede 0xb2432240878be2 0x41c27e408b804e 0x10ac35c864d0e56) (w 0x2ae37b83d88133 0x1bbc0e081f30a79 0x116c05586b307b2 0x185c30e875b0132)))) (q (q (q (w 0xb9417181c90662 0x28a44af808b10ba 0x11e459d847709a6 0x19543b28763120a) (w 0x22e01385f10ede 0xf6437882991195 0x13ec0198037044a 0x9c1638951130a)) (q (w 0xf6437a80e68133 0x1d6c22d80370a7a 0xb8c30b861d130a 0x257c045809910ba) (w 0x134c31c84cd1452 0x241423c8b3b08ee 0x1aa432a87650ec6 0x22e01385f10ede))) (q (q (w 0x9c44a882ed0195 0x89c2e082c70682 0x5c17282e70446 0x18e40458001039a) (w 0x11dc23c8b3b09a6 0x1dbc32a86a9004e 0x2414514876312be 0x1912045c5f10eca)) (q (w 0x16fc2398621087e 0x34c16e829705b6 0x19c204cc0270186 0x34c14b80ab8546) (w 0x32e26980270186 0x11d4065863912a1 0x1dbc35482dd0132 0x1d944828a290efa)))))) (q (q (q (q (q (w 0x1f3a04cc08b0be2 0x39e3d780cb846a 0x65e28885a315d1 0x1eec42987b10fb5) (w 0x9c0f789db032e 0x29140cc41cd8b02 0x53c14c89df0f5a 0x5a40b880e7039a)) (q (w 0xb7c31085fb0bfe 0xebc01386430392 0x9e40b4809c839b 0x8745e48221009e) (w 0xcc41a086b102d6 0x192427e81cd05c2 0x190434c863d0cb2 0x10ec21f8441004e))) (q (q (w 0x18e41ec841b083a 0x9c50786f70e62 0x1dbc33486550d52 0x1d944828a290efa) (w 0x26442e80c301a6 0x22c23985f10ec6 0x18cc5258bda809f 0x14ac2e285cb0ab6)) (q (w 0x188428585870a5e 0x73627c84c30eb6 0x18ca100c0d31309 0x1d6c2fd80e71496) (w 0x14f41ec86ef0382 0x115422d84fb006e 0x34c4af80270402 0x8d43e641c190ba)))) (q (q (q (w 0x17ec07389df0f5a 0x7340e0843f0c42 0x2414514877d075e 0x18e40e383d10eca) (w 0x1dbc354829705be 0x1d8c04c8473009e 0x84043808b0be2 0x13ec089404f8062)) (q (w 0x283c003842b0cea 0x1e06180d3004e 0x1ae4395810d09f9 0x17c43b1885d004e) (w 0x1eea0e0c4d3097e 0x292c31a85a316a6 0xdc29e84cd01ce 0x70422a845b09f6))) (q (q (w 0x12fc26980070c72 0x26442e804f08ea 0x257c01080310116 0x24140438a290ec6) (w 0x2aa003c5f10eca 0xa5c0ab80d30186 0x1c0e7880714ea 0x1aa40108031004e)) (q (w 0x1cf4482876f0caa 0x1e04385f10eca 0x11e426981090c89 0x9243b2890508ee) (w 0x17c4088876f0caa 0x22e0fb853c809f 0x7c44c38273029d 0x197c0e480790172))))) (q (q (q (q (w 0xb8204cc0270c7a 0x1d6c2ff80990c2e 0x18e40c9808b037e 0x114c22e845b09f6) (w 0x1b44269895508aa 0x28a44af86690d52 0x1d8c42e8765120a 0x18f43438643141e)) (q (w 0xb14088804f0186 0x1dbc32a8249004e 0x241409c40998be2 0x283c3b786550492) (w 0x1d943b18111009e 0x106c1ec40ab8be2 0x11d408780ab017e 0x13c50786f70132))) (q (q (w 0x21c0108031004e 0x19541248765120a 0x1c2f881110ede 0x263c1398986809f) (w 0xd0432486b103e2 0x247417080c30662 0x2174088804f039e 0x21c00382c50492)) (q (w 0x1d8c36886a90caa 0xc401385f10ede 0x13e1828846800f 0x13c4f9850f1061) (w 0x13640ac83b1009f 0x89c35f8725099a 0xc3c11181ef004e 0x5c00c86b5062e)))) (q (q (q (w 0x1bbc1ec8003003e 0xb0c01386c10d6e 0x2cec3b786830d52 0x241423b8479087a) (w 0x2f22043c5f10eca 0x19d400f80170d3a 0x14dc05a81130ce2 0x21c22a845b09f6)) (q (w 0x1aa44af85c1004e 0x1d9448284790ede 0x1a4c14540878be2 0x26437a83d88133) (w 0x21c0028001052e 0x241423b8479087a 0x17c43b787650d52 0x21e00380210062))) (q (q (w 0x22ec04ccae710a9 0x2d600388410157 0x21e05a808716b1 0xa744f181331565) (w 0x2f24111822703e6 0x193400f80170032 0x1cac27e8185020e 0x1ae42158bd70d3e)) (q (w 0x217a05ac43d0d82 0x9c05a84fb02ba 0x1aa40038031099a 0x1d8c42e876f0d06) (w 0x11e40108b3b010e 0x17c43b2890508ee 0xf6437a8692816b 0x401980370d5a))))))))) (q (q (q (q (q (q (q (q (w 0x20c457a88328173 0xb3c4998846817f 0x216a061c5d1017e 0x13c0618845059e) (w 0x7c00b822303de 0x9c27e81070c9a 0x133435c842b0e56 0x11dc21e80b9016a)) (q (w 0x1d9448284791676 0x1aa43b1808710ba 0x8400385f10ede 0x217a027c031004e) (w 0x13c27d87ef11da 0x133421e80b9016a 0x1aa4482847708f2 0x842f8876f0eca))) (q (q (w 0x133427f404f800e 0x304086854a810f 0x1bcc26a809917ae 0x13ec25f84cd004e) (w 0x2d6266815d010e 0x22bc42d85eb0249 0x45a061c581108a 0x13fc26e84eb158a)) (q (w 0x744c240d38b02 0x214208bc4f909f6 0x16ca092cae70436 0x494061413388be) (w 0x11d406983d1017a 0x241405e80c3016a 0xa5a05ac5f10eca 0x2cc0bf8835038e)))) (q (q (q (w 0x9c11d885d1152 0x1b8c3e240c3817a 0x8401880b4824b 0x1fb2027c04f000e) (w 0x21c23b40b5946a 0x21e2f88765120a 0x260409cc5af12f5 0x9ac586831e82af)) (q (w 0x179c30286290c4a 0x7062ad852682bb 0x57622d808b02b9 0x235c45441cd88aa) (w 0x1d8c4af81cd1106 0x239c0ab886683e7 0x55e2c085e711e2 0x193400f80170445))) (q (q (w 0x7cc04342018212 0x11e421e84cd1676 0x17c43b2890508ee 0x43c1bc8027021e) (w 0x1d944828477099a 0x65c41f40878be2 0x255c0cc41f3907a 0xee2111c7ab043f)) (q (w 0x89e2c081b913ba 0xd60fa80350d59 0x34a0fac1110c81 0x7dc1fa4237800e) (w 0x1bbc01a82010dda 0x10a45e183d90d2a 0xd9c47a4035883a 0x1aa401380348403))))) (q (q (q (q (w 0x17c43b289050ede 0x2a5c31a423b803a 0x22c29d859f0b82 0x2bfc51b425583ee) (w 0xbcc1238355126e 0x278c11081c703b2 0x1d6c16182cb05f6 0x257c17b8255037e)) (q (w 0x19342f383a5017a 0x2c431e868d0c92 0x1604302801d004e 0x1c3b786a90da2) (w 0xc42f887630222 0xc421484c30476 0x7d20ecc0070042 0x76427e872b0212))) (q (q (w 0x740108031004e 0x1d7410087f083b3 0x1374007800b0022 0x734045858109d6) (w 0x764227845508b6 0x21c2f8876312be 0x84003804f021e 0x1be20e6c2370062)) (q (w 0x13f439581f5019e 0x11d405884bf099a 0x9c0878765120a 0x12340ae80870be2) (w 0x24140e68475099a 0x17c43b1895f0eca 0x84003804f021e 0x13f20aec2370062)))) (q (q (q (w 0x7d43958035806a 0x24143b786a9039b 0x76608485f10eca 0x8840e3855b0a59) (w 0x1d6c16582fb13c6 0x22ec45a81bf0a22 0x6fe42288af0bd6 0x1cac27e84c304aa)) (q (w 0x4440fa864d0c92 0x1b4401381d90162 0x1d8c4af876f0d52 0xf440ae810f0be2) (w 0x1c0278087003a 0x18ba0ecc0310042 0x19242d181bf0bf6 0x22c05888b50c9a))) (q (q (w 0x106c22a845b0172 0x9c1e8801d03b2 0x1d8c4af876f0d52 0x13c0ae80870be2) (w 0x6fe0188021000e 0x6fc23a84cd1005 0x1d94482815d0f86 0xc4027810f0be2)) (q (w 0x1eec384886682bb 0x42401381cc837f 0x54c41941cd803a 0x54c53881be82a7) (w 0x2f44af81cd04aa 0x1fa45278832837f 0x21ac3848b9a839b 0x7340ab84dd09d6)))))) (q (q (q (q (q (w 0x6fc227845504aa 0x7020dfc0bd12be 0x160446341c18a22 0x7662c08244839b) (w 0x292100c58111a5 0x16041a940a58b02 0x8ee2c0897e846f 0x2672122c581069d)) (q (w 0x160447a42478b02 0x95e2c089ee84ab 0x289a12dc5811289 0x16044c042718b02) (w 0x9e62c08a3684ef 0x21da145c58111a1 0x16041cc429d8b02 0x2e2c0800a8547))) (q (q (w 0xaa216dc5811441 0x160400742a98b02 0x462c08010801f 0x2b6216ec58115c9) (w 0x160456642df8b02 0xbe62c089dc85db 0x2afa17dc5810fbd 0x160407042fd8b02)) (q (w 0xc362c08b1081c3 0x2652187c58112b9 0x160456343118b02 0xc562c08b3e8627) (w 0x1ec218bc5811341 0x16045d0431f8b02 0xcc62c08916865b 0x279a19dc5811321)))) (q (q (q (w 0x1604400434f8b02 0x11d4266813086a7 0x1aa436881bf0c0a 0x1d8c3b289050ede) (w 0x21c0ae810f0be2 0x84003860f009e 0x1d6a098c21900f6 0x9f417f41bf8596)) (q (w 0x22c29d85a10b82 0x29c4458427d83ee 0x74084864c8597 0x86400380b886d3) (w 0x2e62f8876f0d52 0xdd601380b10ce1 0x30e42080c310a9 0x1ec00e80b906e9))) (q (q (w 0xcc35640b98432 0x1a3c1ba8377806e 0x106c20e84fd0e56 0x1c010807b0172) (w 0x17c43b786a90432 0xa6404e40b9803a 0x6cc321816f1486 0x2c40b481711562)) (q (w 0x10fc220810d004e 0x30c05c81170876 0x840138473003a 0x1dbc33486a9009e) (w 0x17c43b187650efa 0x27610c807b000e 0x354337869106ed 0x44a002c0050002))))) (q (q (q (q (w 0x6c5e4869f0c96 0x141ba8003002a 0x2c611e87ae8007 0x2f2205cc0271561) (w 0x1a6c05c80150036 0xc27d895112aa 0x27423a84d7000a 0x1dbc3b286a9120a)) (q (w 0x9c003804f0be2 0xe10c802100f6 0x1ec01381110c89 0x7400180c10432) (w 0x1ec01380071206 0x1600e80030432 0x18d41dc85af1179 0xddc1b4409d872e))) (q (q (w 0x13f439587310d1e 0x1420d841d003a 0x1ec01380070042 0x17c43b786a90432) (w 0xa1c11d40058006 0x760dc8227077a 0x1205cc35b0771 0x1eea002c003021e)) (q (w 0x7cc2c287b9032e 0x19cc14a81ef0666 0x1c26b89030d42 0x1dbc354807b004e) (w 0x1d944828475099a 0xc2f88219000a 0x1334098807b06f2 0x1d94482800508ea)))) (q (q (q (w 0x6fa002c2190be2 0x43c00240c38bfe 0xa5411040038006 0x2d44234005838e) (w 0x6e40d587a4816b 0x17ac3ac83028227 0x45e4238865059e 0x5d40b4c1b90331)) (q (w 0x1c111811702e3 0x2f4098821900f6 0xd6c53741178296 0xbe400e8634832f) (w 0x1e8a0d9c1b9003b 0x17ac0d987ad032e 0xc0a058c3af0162 0xe440cbc9df0ba2))) (q (q (w 0x2c441888330367 0x864003807b022e 0x116c13e40b1817a 0x115401a41178116) (w 0x7d43a9872b022e 0x19ac26b84750042 0x1ec01386a90ce6 0x257c0888219000e)) (q (w 0xc0fb81090ec6 0x2414058876f0da2 0x2c408785f10eca 0x11c25d812c806b) (w 0x44431e868d0d5a 0x1dbc35481090ce6 0x43c47081f70be2 0xc01a804f0f86))))))) (q (q (q (q (q (q (w 0x1ec0138007017a 0x32a001c1310432 0x17c43b2890513a2 0x1ebc098886f0006) (w 0x38201ac21900f6 0x45e01a80b18372 0x1ec08b8a670f45 0x13344e880350432)) (q (w 0x17c43b2890508ee 0x2c3b040358006 0xd41a587aa822f 0x1d944828477099a) (w 0x86403d80070be2 0x21c02740358006 0x1ec0038021006a 0x1f12001c0030432))) (q (q (w 0xa01ac7cd146a 0xc10c815d0c72 0x220c08686428007 0x201c013804f8e06) (w 0x8400185f10eca 0x2d2043c21900f6 0x30404384f902e2 0x1c0108223019e)) (q (w 0xef2043c21900f6 0x292c0898225052a 0x2d41ba80370066 0x1aa4111808709f6) (w 0x1ec06785f10ede 0xce10c8021000e 0xcc07381710445 0x2ee410c800700f6)))) (q (q (q (w 0x7442868bc88067 0x35400080150036 0x39c5a98174802b 0xcc26684d70446) (w 0xce10c807b000e 0xbac014831502c1 0x14540d680e506b6 0x210416688688053)) (q (w 0xce10c80070066 0x56336869b0029 0x240a019c6390065 0x1c23b847507aa) (w 0x241410c807b004e 0xc0198b5f0eca 0x21e0848032806f 0x2d63d282550f75))) (q (q (w 0x141206ac65d0249 0x255427d80e70226 0x8401382970c86 0x13345af876f0d52) (w 0xdc043821900f6 0x39a096c00307aa 0xa643df822301aa 0x13ec0f88193029e)) (q (w 0x1abc03c845308ba 0x190c330868912aa 0x19a43548021004e 0x13343b288070ede) (w 0x86403d80070a2a 0x72c1ea8037010e 0x1d8c09685190186 0x444019800316be))))) (q (q (q (q (w 0x1cf430c40798066 0x2d7c3b28079006e 0x6c48140378006 0x1c03c8479006e) (w 0x241410c807b004e 0xc0198b5f0eca 0x1abc0f8899a8037 0x162c0618037843a)) (q (w 0x1dbc35487630a2e 0x1e6013864316be 0x2d7c3b786a9006d 0x188201bc0270c86) (w 0x147c01b85bd068a 0x1aa414b807902de 0x1d943be873d0ede 0xc340d0403796be))) (q (q (w 0x219a03cc7af0f76 0xbac11140879402 0x130c31080d58652 0x71c05e80070e06) (w 0x84403877d0a36 0x33c01b80270c86 0x241423a89d10182 0x6c26b8b5f0eca)) (q (w 0xcc001821900f6 0x1ebc11d8078825b 0x27c447e886680f3 0x554023822300f2) (w 0x17ec17f837304e6 0x9bc26b86210b7e 0x13ec56d80d503e2 0x1c32186af025a)))) (q (q (q (w 0x1aa43688021004e 0x71c05e895f0ede 0x1d8c28c80c30396 0x30406780370a36) (w 0x11d410c807b13a2 0x1df400d84d7120a 0xc0198b5f0eca 0x2eaa00dc0330222)) (q (w 0x135c4e88621017a 0x29d40e380290fba 0x15f43de884110d2 0x1c03d801b0aee) (w 0x1df439e89050432 0x18e40018b5f0eca 0x53449a80be8037 0x11dc05e80c1010a))) (q (q (w 0x1c2f88765120a 0xa600d821900f6 0x217c3f789351355 0x216c1b888b48067) (w 0x211201bc9351516 0xde01b8079817e 0x20cc4378b7f108d 0xa5c0fc81c7006e)) (q (w 0x13ec27c87030c86 0xf4c01480270066 0x1ec003802107aa 0x1aa400d80030432) (w 0x2f43b1895f0ede 0x17c43b2890508ee 0x17c43b2890508ea 0xce0a988448053)))))) (q (q (q (q (q (w 0x257c01bc1f7164d 0x1ffc04e88b4810b 0xce019811305b6 0xcc3d786e30fd9) (w 0x1d8c28a8219010a 0x13e4381403396be 0xf4c013803309f6 0xcc08886428067)) (q (w 0x11d401383d50212 0xc5af8765120a 0x84003801b0052 0x1472014c21900f6) (w 0xa2c3d3403382a2 0x1e4019886f108e 0x145400d8029099a 0x86403d80070006))) (q (q (w 0x1ec5a9851c8067 0x1c00d8029099a 0x7440d440798432 0x143456d81f90c02) (w 0x241410c807b004e 0x1d8c4af87650e7a 0x21ba042c00316be 0x1c03c883302ae)) (q (w 0xcc04284cd0036 0x8640108029097e 0x6bc4bb87368053 0x12ec00a87e3015e) (w 0x43432640158f86 0x10ac58d80150182 0x13e416784bb0e06 0x1f0c42f885b09f6)))) (q (q (q (w 0x9c0038021108a 0x1dbc354801b00f6 0xf5423b80bd0e7a 0x1d94482847507a6) (w 0x5600182190be2 0xce00580110ea9 0x1e625d89670fd5 0x276167828b05dd)) (q (w 0x1e62f381e900f2 0x30432181f914e5 0x11dc3b1895f10fa 0xf4c27d870307aa) (w 0x17c43b2890508ea 0x9c01084f90006 0xa72057c21900f6 0x30e16780bf934e))) (q (q (w 0x241423b80bd015e 0x1e42f385f10eca 0x241423b80bd00f6 0x5410c85f10eca) (w 0x1f2c060804e802b 0x13e425d8507035e 0x543d587ef09f6 0x8403d8027000e)) (q (w 0xf4c1ea84770036 0x17c43b2890508ea 0x18ca00ac0030432 0x13e30288f311f6) (w 0x1e63d587c30f5a 0x1e4057c4bb0a01 0x133400d807b000e 0x220a00ac219002a))))) (q (q (q (q (w 0x4439b40c1821e 0x35637189c0819f 0x1ec3e1801505ee 0x1eea086c01b0432) (w 0x43400a808514e2 0xbaa096c21900f6 0xe6c13b81d90ed6 0x13e43d28a3f0742)) (q (w 0x1ec3d585e7025a 0x2f40868021000e 0x17c43b2890508ee 0x16b44bd412d8432) (w 0x44007875c8263 0x13ac538814f8016 0x1b8c156415189ba 0x1d8c4af8021006e))) (q (q (w 0x4b4001810d002a 0x5408782190be2 0x4b60878014806f 0x28fc0a9c3a104f1) (w 0x1e940abc8f302ab 0x24da0b0c7ab02bb 0x179c473835516ce 0x4b40b082f7074a)) (q (w 0x540868037099a 0x86403d80070052 0xa4538883e8053 0x43401b84bf010a) (w 0x5410c8021000e 0xb2c15a8098802b 0xc2f8876312be 0x86400388410af2)))) (q (q (q (w 0xe00d80151176 0x1e00180310f51 0x564298a1910cd 0x26f400dc23b0771) (w 0x1eb40898397059e 0xe4a010c7af0f4a 0x220c22a845b0e92 0xa623a8a5d07a6)) (q (w 0x13f4396869d08fd 0x116c1c940318006 0x1c344af803108aa 0x26ec0d840298052) (w 0x292c0da80b88063 0xc09a80150062 0x2aa201bc0c905b2 0xdc23b407b9496))) (q (q (w 0xa42f88765120a 0x1a7c11c81fc8053 0x14e41f9864902fe 0x5fa01bc50d0726) (w 0x168411c827b1732 0x2cc5d28757006e 0x1c144af8b0908ee 0xc3b28763120a)) (q (w 0xde16c85f10a1a 0xdc00a807b0061 0xa421184270986 0xcc200ac0210006) (w 0xe5c1de83b9069a 0x1ebc3d281130043 0x1c00a81030053 0xd642e28656802b)))))))) (q (q (q (q (w 0xb3c14e89df03b6 0xc408787ac8063 0x246a01bc7af000e 0x153203dc35b036a) (w 0xda042c20b0ac6 0xcc200ac01501fe 0x44c4ef83bd0c1a 0xc5c3f440378f5a)) (q (w 0x2ee406680999346 0xde0038a4b006e 0x24e42d384df1735 0x28a43d180b38a0a) (w 0x17c431a8765120a 0x1e943d58113072e 0x5401b81030f86 0x1ebc0668bb8806f))) (q (q (w 0x241451440b99066 0xd3c50987a30e8e 0x233c19887bb03de 0x18342cf897d13e6) (w 0xe444ef86350ba2 0x28f423b410d8f5a 0x4443b28905100e 0x1f0c3d5810d0be2)) (q (w 0x43605c8007004e 0xef41dc82a50489 0x4d60da812d8722 0x13ec27c80ff0219) (w 0x5600a80b9006e 0xde08a811301c1 0x52086c0bd1771 0xc5c3e44161806e)))) (w 0x5be3f3881901a2 0x2f408a811310e5 0x540b0800302de 0x2c3))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,10921269719486788083750),(3,6198790622437203173461),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,343029883642659921338645378717059549667392),(13,869299193835274400),(14,869294244623491220),(16,869294245227528351),(19,548888),(20,6678482546587062222872),(22,125359158239381),(23,604186074354943536044875022504),(24,106115154485417),(25,8043708269823003770934),(26,815237298085150748),(27,106115020038174),(29,990897479460094016),(34,968365188880334983),(39,139102986363061),(47,7969808679346279424133),(60,8117252007748908253208),(61,106115020169373),(64,7563885732482690171016),(65,1567320846287626268),(66,127006882062505),(67,137451839209536),(69,108202919607636518030991401),(70,1491011),(75,93091900287288364071419924),(76,58337312007106950760439829),(78,1139544858425729172),(82,139100905914525),(84,779210706197266572),(85,99514124689462),(86,815243895826202664),(87,1802393),(88,12953493657),(89,1076448282409107480),(90,774702705636786200),(91,1044962121640173764),(92,475423382355823875017520357440),(95,1098978926540505236),(96,262472003637522255042868428855),(97,134152700993684),(98,10330320812410021150725),(101,105563384447004),(103,76170370343991457789018236),(105,1139509670093553716),(106,1135007171924164695),(109,125908376821907),(112,12953493664),(115,105557411463192),(120,8449599696438547423365),(121,972894631594729605),(123,954862087519248519),(124,14698610903),(134,671102871911759957),(137,106113676853272),(139,65894058146388948185825332),(140,14765236369),(141,1139516818797592600),(146,85772174868508),(150,869295344739156125),(151,9003056068993060544676),(152,16980435151),(153,129757943029959),(154,106115154387101),(156,16980435119),(160,16979976351),(161,12282224691),(163,11363757329598631878676),(166,9297717494691404152856),(167,1035947774888738918),(168,139103053660262),(169,12819202207),(170,16979951775),(171,139102986346655),(174,9335043392731057733656),(176,23020802974587659137140252146776233089941127806997),(177,8117436686676624883865),(180,1581209),(181,3300654586388159879863221498903696558469988356),(185,1139532214913761308),(189,824257699801104414),(197,106115154387104),(203,12953567415),(204,1310873),(206,684615316571127832),(209,1031430430090764457),(211,118761551569053),(217,1581239),(224,1099008066954502340),(225,139104932954300),(226,186922681524277),(230,12953575596),(232,107598235323386772274356229),(233,11363649248705133256724),(235,10773348923201055662084),(236,12483674284),(244,1139494272232570904),(245,73752887527039391577047172),(252,108203325431501441642864647),(253,106115489988761),(255,10847144912192706764806),(256,1139540462862262429),(259,15570952368),(263,1139494274447114259),(264,8560329705973257527431),(269,16980418756),(271,98966314680372),(282,1286297),(283,103915996954781),(285,106115557138606),(289,1135011022027219100),(290,106115557081245),(291,1135037963552194764),(292,11363577185613537157125),(294,7261835529744121302002566739337252),(297,841829452995792693763126640644),(299,106115154485408),(301,105015844151461),(312,139101174472878),(314,1837536825943236669),(315,139100905971886),(316,11678351519),(319,130870278536229392593764366),(324,12282405039),(325,139100905988277),(329,725165312181518364),(331,1333122667058069511),(334,12282380460),(337,127005875314824),(340,106115355779217),(341,106115624304815),(365,9335079428127093751968),(366,16980025503),(367,15973490865),(373,103366241058964),(374,1581228),(378,1139516820744831124),(381,16980123829),(382,12953534641),(390,15503728817),(391,139101174423712),(392,106115154313373),(393,981902929958592644),(394,7121289988698373578900),(395,12953313437),(398,9261116804849248575636),(399,106115154288793),(400,990910129817165977),(401,14496817297),(402,118761685901447),(406,9335178535359059845294),(408,106115355779241),(413,104465886970025),(419,819754094066827289),(423,106114684666013),(425,139101174481085),(433,127008022667411),(435,16980025517),(452,1139531664151314460),(457,13208364209916567396422),(480,139103590424749),(481,990878239885082648),(483,16980418736),(484,108311694327940),(485,109411205955716),(486,116008275722372),(487,124804368744580),(491,1459212463857246212),(508,15369674888),(512,15503401095),(513,118761551298717),(515,1035945575865442438),(519,10330307299411780313096),(533,15053020595190753755202),(535,112709740839044),(536,113809252466820),(538,138554036224207),(539,120406322233476),(545,2072789),(548,139101979844796),(577,990910679573102740),(578,9003002018649833898131),(580,139102718173332),(586,118761685827731),(590,2040023),(591,1612355193965158407),(596,2072825),(598,9335097462319832539309),(600,2040021),(603,100617260679327),(613,9003042531802678108308),(633,14429986969),(641,14496768145),(644,169880721203220),(647,8117436687227991064630),(649,15436906723),(654,869278299288141848),(661,1062977070777794724),(664,1040457420756091049),(671,2039961),(673,2040039),(674,131404995559591),(687,16712106153),(690,14429659271),(691,15504023750),(698,16711876777),(703,139104127295679),(705,8560316189677756973254),(718,1135037413527748780),(737,11363649242107861958661),(748,14765695136),(749,1031424932129906845),(750,2040037),(751,127005875388585),(761,125908847075538),(762,139103590383803),(763,13208945174268498165830),(776,139104194322604),(782,37726193089227854568617788526395095973850318602244),(789,139104060407996),(790,11363577188362718978073),(798,1751936540138848260),(799,229254349103124),(800,1769950938648330244),(801,1787965337157812228),(803,1751958533056086060),(804,1823994134176776196),(806,1842008532686258180),(807,945855437886095507),(808,3481897),(809,3514653),(810,3547445),(811,1098981675453816996),(819,7969885260331690958997),(820,3547409),(827,139104663568468),(829,4464580457792821952520),(830,3547417),(832,139104663273524),(833,3547421),(837,3350817),(843,3186983),(851,16845750444),(852,3547433),(853,126034501461787381667758092),(855,1783483730447679532),(856,1819512527466643500),(867,2531609),(868,160950945671151468505186172948),(871,589428548463732511108972005697780283940902),(872,3547447),(873,15369183365),(875,15503646879),(876,12282405036),(877,3350845),(878,120956546957340),(879,1135006623040766006),(881,1302681),(885,3547457),(895,1031427681311695017),(896,118761685328007),(897,14610298737421724516418),(898,229256362475570),(899,1837536825943212090),(903,1130509071734243476),(904,12581242475300793319484),(905,14497095833),(906,3514709),(908,3383639),(915,756685010740740136),(919,1026900988382969956),(921,954843394345042004),(922,864771401797632064),(923,1134987379439861884),(924,963850593599782998),(926,3416421),(927,3481957),(928,959366238378950809),(930,31133566412661804285370376),(932,24093073512),(938,819735405523927094),(940,623995531359238162279860240532),(941,227057339220018),(942,1035908187637710950),(943,684627416702812184),(944,810728206269186100),(947,28253823080),(948,22885113960),(950,16980435134),(952,657604719426961424),(953,1387163114612752404),(954,881506399244266231986032812052),(955,1134992872366907445),(957,126034354072493372836585513),(959,51177427936563469212387987540404125700),(960,886458763938104537795170590758),(962,125908578640008),(966,544994935452770340),(971,1117012568181407864),(973,513166414500880521990613024570865698897924),(985,125908578009221),(1000,30225949706249592599814150),(1001,76473007690308537493561500),(1010,20737630312),(1015,810716106271916062),(1016,711649014467035166),(1026,1031423831812808851),(1027,1878069770868924493),(1028,76170776109298042581254292),(1029,1035953266741813289),(1030,107598235332395619655786537),(1031,16443564239),(1032,4464580473187864035348),(1033,626473226745202337637497864212),(1034,1139532214645030940),(1035,139104597344356),(1040,130857454837965),(1051,9335178535360200933549),(1060,16980238526),(1061,14429659281),(1067,93091014645392451370721300),(1070,27716837426),(1077,981897982156210240),(1081,92919471218836),(1085,465523892308108917260761160676294680166404),(1086,1139510773430009884),(1087,118760544739464),(1088,11342708889),(1089,32040039506528530462162974),(1091,1116972980930379896),(1093,129757943226544),(1098,981901280825409620),(1104,981902380337037398),(1109,14698602694),(1116,129757875667113),(1120,99517413433477),(1121,12752183477),(1122,6383316631413488566420),(1124,11363577188362450542617),(1126,3383607),(1130,1949907),(1131,16980418780),(1132,139104060408021),(1133,11363464594523139842073),(1134,1067469668241670228),(1135,134702322122872),(1136,1134995625105424414),(1137,118757927362696),(1138,14563606552),(1139,139104597278908),(1140,990909030104211609),(1141,1116981226327506974),(1143,139102986404021),(1144,139102986444981),(1145,139102986346669),(1149,12819292332),(1151,12282282143),(1152,12282380447),(1154,3416405),(1156,864788990829002777),(1157,127008090284242),(1158,14765236377),(1159,139104597409980),(1160,14497276039),(1161,2040024),(1162,92919269892244),(1164,990910679573176468),(1165,106115489931424),(1166,1387138925356941332),(1167,139103590645948),(1170,100617260703879),(1171,1098995419684708499),(1172,106115624304809),(1173,118210855846020),(1174,846776247359185044),(1175,129757942775983),(1176,1139538264442929327),(1179,1139516271324741790),(1180,13758627997),(1181,8560185559446818193543),(1182,12953313422),(1183,127008761110697),(1185,4501446939737518915604),(1187,3416373),(1188,11363464595622852796441),(1189,2793781),(1190,31435797993682745161973780),(1193,106115154436265),(1195,810736453880905780),(1196,963858841211682880),(1197,139102986403949),(1199,3383655),(1200,118761685704870),(1201,139102651064516),(1202,16980312269),(1203,14496817305),(1204,125908578640070),(1205,139104999612573),(1206,130857454641349),(1207,106115624149152),(1208,127558718169257),(1209,139103791587497),(1210,9002984002601856114836),(1212,1044961022799683748),(1213,2072814),(1219,1396149973036736550),(1221,544992735691186244),(1222,9224471039422762541239),(1223,89464348029142593159110694),(1225,9335151503865624019122),(1227,1062977069301235887),(1228,15973810349),(1231,7895855029175781105673),(1233,810733700538114069),(1234,7084401004151520624668),(1235,1098977826827509908),(1236,564567155512712779746717704340),(1237,1139516263136411678),(1238,9335097462319832473764),(1239,186930197921877),(1240,16980492478),(1241,819741999438938137),(1242,8560320698775009263749),(1243,118760544739481),(1247,186926976696405),(1250,972870438983245972),(1252,3166850113202627131669033295454382120826470417),(1253,55314924080981030422544519),(1255,6715317451105014849557),(1257,1531292598487195673),(1258,2040052),(1259,16711590057),(1260,14295498909),(1263,16778797239),(1264,544992735825420358),(1266,139104597156028),(1268,109413689344135),(1269,249),(1270,972869339471618183),(1273,106115154460838),(1274,139105000005820),(1275,118208238657672),(1276,7969952822025031950489),(1278,124807187701924),(1279,16980418717),(1280,2048231),(1281,124806717800596),(1282,968391031027835033),(1283,15973785776),(1284,3099395315889445421062),(1285,127005875388551),(1287,15089819494550180372486),(1288,9298023808193663434908),(1289,13208364209916567396390),(1291,8486529194685113376822),(1292,12953510069),(1294,959375034069352613),(1297,1044962121640239237),(1298,8412679160296561352741),(1300,1531292598487392285),(1303,14496825437),(1305,1556652),(1306,12282405023),(1308,1121499673590669476),(1309,1761415),(1311,2072766),(1316,139100838273117),(1317,106115690315806),(1320,108202698242201285109932073),(1321,118761685926095),(1323,869298093987987615),(1325,247607956756593339174915981316),(1327,104465887019047),(1328,15571148976),(1329,7084252332579876970517),(1330,16980041887),(1331,14765531293),(1334,567611593208238103180267554874140695871508),(1336,2072807),(1340,262470492037476332790507159556),(1342,869299741644218392),(1345,13208337187768912715823),(1346,10330559509787811454981),(1347,1031424932129874068),(1348,11363649242107862130708),(1353,106115490046128),(1354,1044931881915957381),(1356,1892528),(1358,12282405030),(1361,954848886466486293),(1364,1892542),(1365,134702322122836),(1366,869295345342267422),(1367,15503999191),(1370,108312969494662),(1374,127006882168968),(1377,1603340298196131908),(1378,2072783),(1381,11363577191111095369757),(1383,1892567),(1384,824258248886419496),(1391,14497275975),(1393,207264116547604),(1395,16980041909),(1397,11745460383),(1398,8486326530506415734918),(1399,972894631259308180),(1400,14430126151),(1401,4464575970687882534953),(1402,16980123831),(1403,73752444949314404689027219),(1404,16712106200),(1405,11437445230550093045801),(1406,16980287693),(1409,963857187447693337),(1410,15839592679),(1411,855784546461147305),(1414,139105000005852),(1415,89464348038150891925479432),(1417,14430126233),(1418,127558718431408),(1419,16711983320),(1420,16711983257),(1421,7969817696441138839687),(1422,1556591),(1424,139102986404013),(1425,950343643813716100),(1426,14497276051),(1428,1031443076219551892),(1429,13134550210374361653293),(1430,959370086871089300),(1431,9003056068993060610221),(1433,12752183335),(1434,8117436686677362835496),(1435,2150190453584401461496005454520324),(1436,1761440),(1438,16778715295),(1440,1387141674270367764),(1442,8560140525649903517832),(1443,9002898420463094104198),(1445,1535760461839351828),(1446,1556655),(1447,104465350000799),(1448,14765260953),(1451,14430150866),(1453,1892563),(1454,1802455),(1455,206716307021865),(1456,16979853469),(1457,2048175),(1458,16979828889),(1462,1802453),(1463,127558852821199),(1464,70126147096801536703266948),(1465,1031427680908943508),(1466,130857722962095),(1467,1387199398966370354),(1468,1695934),(1472,1044961020786090148),(1473,1556659),(1474,118760209064084),(1475,11363649245956354228265),(1480,8818588628805050089668),(1481,106114214781081),(1482,118758598451348),(1485,981897982155882520),(1486,117110136324243),(1489,14430027929),(1492,869295345208918175),(1496,13208337187768711503919),(1498,118208842637460),(1500,544992735691186196),(1501,10330361346455935025169),(1503,9334917296341552373918),(1506,8486326530506013008029),(1509,15503728809),(1512,14765252765),(1515,307041169708493860410606764060),(1516,14765531295),(1521,995408780232728640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee20b7cb930fd1 0x21cc40e416182c2 0x1fb405e81a50006 0x58600a81611772) (w 0x26fa0b8c111141d 0x6e43b2801d120a 0xd640e641758be2 0xee20bfc3bd077e)) (q (w 0xa94157823b039a 0x64e0dc817f82fe 0x283c18f81111035 0x11dc514842b0f92) (w 0x17c43b28905100e 0x9c001882f1032 0x1da451441a1822a 0xefc1af81cc8353))) (q (q (w 0x21ca0d8c2bb077a 0x6840dc8bb9017a 0x58427d84f902ea 0x15cc20c4161802a) (w 0x12ec1e881a180de 0x7c625d8b94837f 0x14020f9c003103a 0x7d62b98419005a)) (q (w 0x14540f98121023e 0x5840cc8003103a 0x6ac3e24015802a 0xd641764121836a) (w 0x7ce3dc816196e6 0x7cc06481610fb1 0x5400380bd00f6 0x164c0e6407b9772)))) (q (q (q (w 0x15ac31a85b502c3 0x1e8c0da80b30576 0x1c3dc87ab01a2 0x45a059c01500f6) (w 0x81c08bc011001e 0x15ac282893909be 0x33441e81b50576 0x1c00a80b31346)) (q (w 0x77c097407b80f6 0x1ec5dc40b38ad6 0x1f240d6819880f7 0x11dc0ba881901a2) (w 0xc2f88765120a 0x16410b412f80f6 0x5d6119822b1172 0x15ac0e681df0b26))) (q (q (w 0xe541c882bb107a 0x164c2b5817483e7 0x9140e687d903be 0x3441ca83910576) (w 0x6e41df83bd03e6 0x1ec09780b10576 0x77c5c0407b802a 0x1ec5dc40b18ad6)) (q (w 0x2a1c081884680f7 0xc40e87af017a 0x5403d88650172 0x2f40f840159772) (w 0x1ec00a8003103a 0x8dc2e88b62802b 0x17ac5b9880905e2 0x23ec519407b83c2))))) (q (q (q (q (w 0x1bfc18c8632825f 0x81415981d90d4e 0x1cd402c822f0466 0x20140f0807b01d2) (w 0x545dc407b8ad6 0x48417a8098802b 0x147407f80c9017a 0x34408d40998c1e)) (q (w 0x545dc8099019a 0x46e19883b48133 0x5d600580110e4d 0xd440e683310779) (w 0x6e40f9c91b06c2 0x2660b4809883fb 0x25ac3e780c91771 0x26430287af0172))) (q (q (w 0xe845a640b9802a 0x886286851e843b 0x24da04ec5e70139 0x76c0aa422385a2) (w 0x179c17782eb0446 0x50449b4155813a 0x2740aa835504ee 0x55605e8003103a)) (q (w 0x3443e788151219 0x2e45dc81551066 0x1eb200ac099002a 0x2e64188099819a) (w 0x5563d280cd0fd1 0x33e005800f019d 0x7c4113c1030f85 0x1d944828477017a)))) (q (q (q (w 0x18e4417885b0be2 0x18d211cc0150006 0x220a11ec5a702a6 0x18e400a425581fe) (w 0x13ec27c825484df 0x11d41e98a350ffe 0x22242f88765120a 0x4a212ac23904de)) (q (w 0x7d40f842738976 0x20bc0fac4bb00de 0x12ec4db427b8006 0x1f0a143c3ef04fb) (w 0x9bc28a825504f6 0x22bc0868a8684ab 0x9bc417823904aa 0x24543f142398006))) (q (q (w 0x2f406680d10f86 0x21143b2890508ee 0x9bc41782390be2 0xe4c05a42398006) (w 0x2d622a845b09f6 0x30427c82dd0f49 0x11d41e98367016a 0x1d943b1890512be)) (q (w 0x23411c87ad0be2 0x324081887c816b 0x17c43b2890508ee 0x14aa05ac239016a) (w 0xf4412ac56b0b1e 0x17c43b2890508ea 0x1c11c87b903c2 0x5cc1c4426f816a)))))) (q (q (q (q (q (w 0xf4423b80c90472 0x17c43b2890508ea 0x2fa05ac0b504de 0x1d944828477017a) (w 0x2b9c05a40bf8be2 0x13e406040b58472 0x1b8c3f380c189f6 0x45401380031036)) (q (w 0x12ec0d04173816a 0xf4c0df81728343 0x143429040b5816a 0x2d605a898a82e7) (w 0xbc413b81410445 0x5060f085e716e6 0x209a137c3a1169d 0x50440b421b8436))) (q (q (w 0x2f41e8821b0bce 0x1d94482847708ea 0xe9400180b50be2 0x2fa00ac239002a) (w 0x8e400a82cf0bce 0x1e8c06887aa802b 0x2f440aa40b59346 0x2d427783d30182)) (q (w 0x20f406687b8817f 0x11d404680bf11ae 0x11dc05a84ef0172 0x542f88765120a) (w 0x2d943e640bf8472 0x241423b883101a2 0x2fc00a85f10eca 0x2d9411c41418472)))) (q (q (q (w 0x259c3f44155817e 0x20f425d83d30182 0x34408781248183 0x11d404681550182) (w 0x17c43b2890508ee 0x2fe0a080bf002a 0x8e428a860f01a5 0xa4a060c0bf002a)) (q (w 0x27fc3e440d3835e 0xca45bb41258006 0x34409289f504aa 0x50405f80c1058a) (w 0x1dbc32a82390c0a 0x241423b847507a2 0x2c8205fc5f10eca 0x13bc060c8fb014a))) (q (q (w 0x1d944828477016a 0x49651f839d0be2 0xacc0a0c5730b75 0x206447d81558b2e) (w 0x7c43e4421b8006 0x66406880bd035e 0x17c43b2890508ee 0x4940018a3f0436)) (q (w 0x5611c8015017e 0x1e8a05fc1030785 0x1faa092c7cd0206 0x49405f821b97a2) (w 0x1eb205fc015099a 0x18e43d7412581fe 0x49608781248473 0x89c42d40bf817e))))) (q (q (q (q (w 0x2fe00a80bf09ae 0x133405f81570fd5 0x40c0ae4255802a 0x2fc00a84cd04aa) (w 0x7440e40bf824a 0x58c1ad8314803b 0x55c3f3412581ca 0x133436e415d905e)) (q (w 0x239a0b1c0bf002a 0x1ffc12ac5e7177e 0x207213dc1b9034a 0x9bc13b4293966a) (w 0x179c47886290fda 0x5fc43742998c0a 0xa4e00182930532 0xa66001887302b9))) (q (q (w 0x1cdc02c84bb11c5 0x364001815d0ffe 0x24da14cc29901d2 0x18a41aa827704de) (w 0xe9414c86050bce 0x58c26b827b0526 0x58e05f8015099a 0x7213dc639108d)) (q (w 0x1f2407281af0c72 0x1f3a00ec4d70006 0x6e40d782938c72 0x394439429989ae) (w 0x5405f8299003a 0xab60bf8292854b 0x135c00e8299054a 0x95200ec0bf002a)))) (q (q (q (w 0x54266885b0a1e 0x43c00e816302ce 0x176c4d4401d82c6 0x3940d7829d017f) (w 0xb3c00180070f92 0x95631c87ec82c7 0x48412a819f0525 0x1334282801509ae)) (q (w 0x23ec19d4121802a 0xbac14cc1db04ab 0xad647d8b06854b 0xb2e1678365134a) (w 0xa941b282b5046d 0x24943af42a5859e 0xa9406e80ef01fe 0x5426684d702c6))) (q (q (w 0x48600e82cf0242 0x59417582670db1 0xc4090829284cf 0x133426b801d02c6) (w 0x8dc4964121802a 0x99a15ac39d11f6 0x6bc09286390596 0x6e4149412581ca)) (q (w 0x58c0908125055a 0x7400a84cd09ae 0x496027882e8243 0x24043ff41638006) (w 0xbdc03c804f01fe 0x249439b4079859e 0xb3c0f880d901d2 0x48403c804f02c6))))))) (q (q (q (q (q (q (w 0x7600e8015099a 0x13e00e81030f55 0x1fa203cc6391065 0x4865a881a5021e) (w 0x740278015099a 0x67c07f87e8809f 0x1f2c26687ab0a0a 0x58e00e801509ae)) (q (w 0x6bc00188731031 0x5426b87cb02c6 0x12ec0954267803a 0x35c071876100b2) (w 0x1f2c0b18267035e 0xc40c801509ae 0x55440c40d7803a 0x18cc47d88450006))) (q (q (w 0x20c406b88450c0a 0x76200ec01d009e 0x190a027c2a70566 0xb9423c801f0212) (w 0x195408882c502e2 0x35e3b289050ede 0xb24171832b14d9 0x11e41ea850d0c86)) (q (w 0x283c23c40e3920a 0x220c27e843d0e62 0x35c3914155897e 0x4440aa80830e52) (w 0x211a06bc765120a 0x1fb20b1c7eb17b2 0x1334282819f036a 0x17444ef4171802a)))) (q (q (q (w 0x5c43e287cf1202 0x18e400a84cd02c6 0x26c125834882c7 0x1b6c3458195058e) (w 0x1ca408e82e505ce 0x20c00b801f0032 0x55423c845308ba 0x19f432a8669120a)) (q (w 0x1e6c3b787650002 0x7400a80cd0be2 0x20e0f487c28033 0x1a5c32381ff04fd) (w 0x14dc1d583a7066a 0x117422d871f058e 0xb943b982e708aa 0x45eb84d9023a))) (q (q (w 0x1e6c21e8017003e 0x257c0e284790032 0x1d8c33e8655120a 0x3342f8876f0eca) (w 0x12fc00181630106 0x1eba000c01d002a 0x663d187ad026a 0x1c00080ff0c72)) (q (w 0x28fc1ce80c08137 0x1e8c3d6809b0f86 0x54266800101fe 0x26e0d587ea8003) (w 0x238430289ab13be 0x299445a40c18a0a 0x18d40de85a310a6 0x2541d983730a0a))))) (q (q (q (q (w 0x9443bf80770536 0x198433f813702b2 0x170400f85370c86 0x2b2c0c6862d05ce) (w 0x3ec06083a5066e 0x220c22a845b0202 0x24144af81c508f2 0x1d8c37586550d06)) (q (w 0x20c2f8876f0eca 0x3440a584bf099a 0x426a84d7003a 0x2bd43d74083802a) (w 0xe4a04ac7ad0f86 0x1ee43dd80e307e6 0x235c32a895f1402 0x17c43b787650ec6))) (q (q (w 0x1c0c302897b0b3e 0x3fc01387c3012a 0x135c26a808309f6 0x12fc266800101a2) (w 0x211a000c01d002a 0x20e40d87cd0362 0x2563e4831f1039 0x3063e681af0105)) (q (w 0x38e0dc81af0f9d 0x2ba09bc4cd0a0a 0x60008015099a 0x20bc40d8a650fcd) (w 0x211c0f9885a82ab 0x1e8c53387ae82b3 0x40818137099a 0x35a09bc639002a)))) (q (q (q (w 0x23400a8137021e 0x7400085f105ee 0x1d6c28c81d681af 0x193431e87070d1a) (w 0x7c197833f0212 0x135c48e82e308f2 0x195448280d701a2 0x2343b787650ec6)) (q (w 0xbdc2f88111058a 0x12fc001801d0002 0x4ec08d4001802a 0x7650c8908802b) (w 0xe441db82af0675 0xc056881881af 0x46e22f862e815b 0x138c4354137880e))) (q (q (w 0x5c62cb820082c7 0x193428c82750eb5 0x6c60278206832b 0x9dc02785a90b6d) (w 0x18142ca862706aa 0x170c0ca41d78bce 0x65623c82e505c6 0x76450982d514bd)) (q (w 0x1db42cf85a91052 0x5c441388fb0c22 0x99431541e991ae 0x15cc15985970466) (w 0x211c0da808283e7 0x273c3d640838296 0x76167801c83ff 0x5fc04dc0ff0135)))))) (q (q (q (q (q (w 0x92e3d688471062 0x7650c801d0f5d 0x3fc1c88b8302f5 0x92c00e87ab1066) (w 0x43c014401d800e 0x1c00e81030f56 0x211c0c98830803b 0x36407487348053)) (q (w 0xc1450c820903e2 0x5ee0568029059e 0xa44ab818b1065 0x6a014c17b015a) (w 0x43c3f3839704de 0xc40e88190372 0x2b60d288808037 0xde08780370fda))) (q (q (w 0x5ee10282a70451 0x18142f382770c51 0xa401b801a8327 0x43c0b74037803a) (w 0xa400d80371066 0xb743f5401b803a 0x763d6885b01fe 0xa63ff80ff0f85)) (q (w 0x741678901013a 0x7600d8639021a 0x1e8c06e80ef0ebd 0x1f3407f821a806f) (w 0x21ec429409d8f5a 0x47413b80170272 0x3240c6862908f2 0x21f42f384d509a2)))) (q (q (q (w 0x13343d6885b0c0a 0x5e2478039078a 0x95448088f30051 0x241438c8017059e) (w 0x1dbc3b287630cfa 0x7426686390be2 0x5e003801b0002 0x1eac07f86390fdd)) (q (w 0x1f0a00bc01b002e 0x1e943d5863905ba 0x5c081801b021e 0x761678924802f) (w 0xa60018ad11035 0x1c3438c8287091d 0x3be0f880bd08ee 0x1b8c3f340298052))) (q (q (w 0x241423b80bd03e2 0xa408785f10eca 0x6c00b86390006 0x3bc40c40298002) (w 0x400b80290006 0xc092881a8053 0x4362b985b881df 0x3ba092c2090e6d)) (q (w 0x18e401484cd03e2 0x1b7a09cc0170036 0x5ea092c85b024a 0xba413b875500b2) (w 0x4942f388e70516 0x3bc09c80d901d2 0x5c31c8029099a 0x6fc23c40ef8036))))) (q (q (q (q (w 0x5740f880bd024b 0x17c43b2810f120a 0x5c31c800301de 0x3be01484cd0036) (w 0x20c412a806f03e5 0x3bc42280031032 0x5c31c8029099a 0x133407781210036)) (q (w 0x94a00bc0170052 0x146430e401b803e 0x7c30b84cf0eb6 0x28a423b8479091e) (w 0x6a014c91d05c6 0x11e423b82e5032a 0x33406880188037 0x20e04187cc81df))) (q (q (w 0xb9430b85190eb5 0x2ab448441219022 0x7c30e413981fe 0xf1440882e50242) (w 0xb0c09c80828243 0x28a426780190242 0x1d8c3b786550006 0x1d94482847908ee)) (q (w 0x5c00380ef0be2 0x211c04d81588033 0xb0c00d40838f5a 0xe41e280fb0272) (w 0x1f0c1b080d68243 0x20c12a81210f5e 0x1954482801901de 0x17c43b787650ec6)))) (q (q (q (w 0x44f08017000e 0x5612280148033 0x1e8c05a8a290035 0x29f40be826f002a) (w 0x195448287a50226 0x1d943b1810f0212 0x44404687af0ede 0xbdc08182c50be2)) (q (w 0x1c00b82d90032 0x662778170802b 0x64041c8fb147d 0x33405c80b50f86) (w 0x5c00a863905b2 0x82c29c87ba8033 0x1844184859f03de 0x5c42e082c311f6))) (q (q (w 0xca448f87b8811b 0x13340e282e3032a 0x1eea05cc7c308ee 0x190c38183f1010a) (w 0xcdc26882e7003e 0x83c05c808d0f46 0x195400387ad0f86 0xfbc0e2895f0ede)) (q (w 0x1c6424786390072 0x10f426680010ec6 0x241400c847908ee 0x5c00a85f10eca) (w 0x21ec55e8852810b 0xb9c08e801f008e 0x27419b84d1031a 0x7143b786550cfa)))))))) (q (q (q (q (q (q (q (w 0x1c64247803907de 0x11dc21e84cd0ec6 0x1d94482847907a2 0x50c00d408d8be2) (w 0x1fe204ec7ff038a 0x167c0f7820b0a72 0xb0c47d86110612 0x257c00d85970b82)) (q (w 0x29943e28201038a 0x1dbc32a8007013a 0x1c6424786390072 0x241423b84cd0ec6) (w 0x3ec07f85f10eca 0x5400c8085011a 0xc0a003c001002e 0x14414d83b306e6))) (q (q (w 0x19240e9865b0d62 0x47400f87d10c82 0x63416182c705ce 0x2340038acb066e) (w 0x11e421e808501f6 0x1bac001801908ee 0x7143b786550cfa 0x123c01c8765120a)) (q (w 0x542f887630e32 0x52003c001002e 0x2d843e140198c72 0x2b2c3d1819f0032) (w 0x17c43b78655058a 0x5c00a810f0f4a 0x252003c0070206 0x2f400180c110e6)))) (q (q (q (w 0x1c00b80d101c6 0x594276800e802b 0x7641548261011e 0x91409d813d0776) (w 0x9bc0be863508c2 0x1f9c3e48397127a 0x540878873103a 0x34407180bd0006)) (q (w 0x141200ac007002e 0x3040a6830f102a 0x32a00cc0e3022a 0x30404a80e30316) (w 0x1c00b81a90006 0x241438c80288037 0x1dbc3b287630caa 0x400d82c50be2))) (q (q (w 0x1c08a8027002e 0x6e4187401b802a 0x207440d882f0053 0x9f4151813680a3) (w 0x11c403781f101ee 0x18140dc88470916 0x2362d6886a810b 0x1440dc808510dd)) (q (w 0x52c02888810006 0x296a00cc0030032 0x11e400f824f032a 0x241448e82e308ee) (w 0x1d943b181090caa 0xb142f881110ede 0xc00a801b0032 0x454013801705b2))))) (q (q (q (q (w 0x13bc0f44015800e 0x7c440d882f0f92 0x17c43b1895f0006 0x6606880bd0c72) (w 0x21cc4178b610f91 0x34400c810f01a6 0x5431c8003017a 0x27a00cc017000e)) (q (w 0x114422c86b10536 0x196c38181d300a6 0x1904324864304a6 0x134416382e7003e) (w 0x1e3c0838acb066e 0xe401381550f92 0x6e23c8477087a 0x17c43b289050249))) (q (q (w 0x6040d781b70036 0x19a432a81150006 0x1d9448286390ede 0x3c0ba40518be2) (w 0x257c0f487c880a7 0x241400c8477099a 0x18e4001882f0eca 0x21600a85f10ec6)) (q (w 0x6c03584bb0825 0x554042814b030a 0x195408a80031036 0x18e41f7876f0cd2) (w 0x1d94482847907a2 0x1d8c38c848f0032 0x1c00a80010be2 0x3c019401b802e)))) (q (q (q (w 0x144440801a8067 0x43b18719091e 0x542f88019000e 0xcd452d401b802e) (w 0x24741718195003e 0x11e400d82c50212 0xe431c801908ee 0x19544828719091e)) (q (w 0x17c43b787650ec6 0x1c08a8027002a 0x60008003002e 0x177a003c38703b1) (w 0x28bc23b4015859e 0x660dc8256802f 0x8aa003c38d000d 0x8200dca9503da))) (q (q (w 0x14e4458401f8356 0x15ec2bc81ef0416 0x21a431c80aa8043 0xc41588550062) (w 0x132a013c0011082 0x2b0c23c88a9017a 0xc42f588a88063 0x40c3de40319586)) (q (w 0xb0c01883d10342 0x1d94482873d0e0a 0x20ac2bd857d0be2 0x442080270006) (w 0xc60da8310804f 0xe631c8b651175 0xe443481ad0259 0x17c442e87628073)))))) (q (q (q (q (q (w 0xe43ee4051858a 0xe606680d10f7a 0x3fc23c81bf0f79 0x29943b287fb120a) (w 0x20ac31c85f11176 0x9c02888550006 0x1d24010406b8002 0x14442a886913e6)) (q (w 0x1ac43489df0ba2 0x2154001882b0072 0x6000802700a2 0x28a426b83430e21) (w 0x1f8406487c08007 0x9e25c85748043 0x221a01cc39d0659 0xb3c07480d9124a))) (q (q (w 0x1ae26f879680a3 0x105a042c1030f81 0x166c0ec408f8ada 0x2764d681d8812b) (w 0x1bc13e85731275 0x1bfc4fe809c813f 0x8bc119828104ee 0x2760f0806f0ada)) (q (w 0x2ae03180590e6d 0x2e6072823705d5 0x30626f84ed0021 0x18d426f85a70f2d) (w 0xcb2065c5051272 0x34e51f897b051e 0x70a06bcaeb04f1 0x27c09b40ef8b2e)))) (q (q (q (w 0x1c3c501893f04fa 0xe940288299054a 0x21b2028c0010916 0x1f0400080510032) (w 0x664eb800110b2 0x407f89010ff9 0x275c0008859059e 0x1c344af839280a3)) (q (w 0x660288018813f 0x2b4028c10f0ff9 0x660008019010a 0x2b61aa804f0b75) (w 0x6c2035c4ed00d5 0x1414065806b0736 0x281a035c573033e 0x14aa065c5a9054e))) (q (q (w 0x27d2084c59107ba 0x44630280cb04ee 0x62089c39b009d 0x9c421401993ae) (w 0x16a42dc41218002 0x482096c245024b 0xfec00740198032 0x137427581168243)) (q (w 0x1bc0d7812a826f 0x27a41e5412b8976 0x4ee4a58aca8273 0xa8c0a1c207080d) (w 0x1bc159857304fa 0x95409581f101ee 0x6416c848b08e2 0x28a2095c0010f82))))) (q (q (q (q (w 0x141a09dc2c50276 0x1f840d7814d91ca 0x21b409588590276 0x43e08019117e) (w 0xc2c385ba8257 0x28cc3f085fb0566 0x1ff41cf806b0c66 0x15cc08180ff10b2)) (q (w 0x4ac45f80010032 0x2394389412b8002 0x4ac000813b8f82 0x216419488c882ab) (w 0x56615d8ba914ae 0x1f8436687151451 0x1ae0d5806b02b2 0x1ac0acc0ff0ff9))) (q (q (w 0x5540958001117e 0xeca013c0270032 0x164c2dd406b86e6 0xfcc1f88a788257) (w 0x1f0428a81f482ab 0x13ac3cb415d8002 0x7f4436416589ba 0x3445b287e082df)) (q (w 0x1f040d2814c82e3 0x5d608787fd029b 0x117c472806f011d 0x1374275879712f6) (w 0x181412a859b0c4a 0x42f187c110b2 0x16ec304804e811f 0x5ee2b5858f161a)))) (q (q (q (w 0x1f8406885091595 0xb140bd84cd09de 0x5744568019011e 0x9c0b78001004e) (w 0x265a047c0010f82 0x5761ab80a5009e 0x40ac8a65004d 0x9e0008859011e)) (q (w 0x9a0b7c32d0c65 0x2162013c08f0206 0x13ac019408f8206 0x13d40b1417b89ba) (w 0x6564af824c82c7 0x5e3668715002d 0x1d0c39d86a90329 0xb1428681cf0a3e))) (q (q (w 0x6a60e68a3e832b 0x16a430841ad8782 0x6fe052836b0363 0x1f9a0e1c65505cd) (w 0x5c17241c58356 0x5e0dc82c502e2 0x239400b802910b1 0x210c0e780010f82)) (q (w 0x1f0428a81b905b6 0x12a40008027105a 0x5c0d688ac802f 0x16d200bc4a90002) (w 0xc342d1876d0afe 0x5c0b8c5510053 0x221a0f4c4a91166 0x79c29641ed80b6))))))) (q (q (q (q (q (q (w 0xa43dd41e787ca 0x16ea0f7c0170aa2 0x7c62c785f505fa 0xd4413882fd125d) (w 0x1544405858f13ea 0x7f441441f38c0a 0x5c0f7817103e6 0x7cc414401783d2)) (q (w 0x4ea0f7c17103d3 0x7c43dc413b8952 0x7c60f8882683e7 0x7cc0f882bb03f5) (w 0x155c2a980010aa2 0x7ce00b813b0002 0x1ee413883311261 0x209a0fac3510f52))) (q (q (w 0x1d44e441fb9262 0x7f40fd407582be 0x154c2ab855105fa 0x7d41a882710002) (w 0x154c2ab855103e6 0x5e00b813b0002 0x1cf423b8a490ee9 0xa209dc947120a)) (q (w 0x29943fe40298ac2 0x5c57a808e83e7 0x8640f741f58952 0x26a0fdc0010aae) (w 0x154c0f4409b8206 0x5c62a881f102e2 0x292a0f4c02910a5 0x7c608183b701fe)))) (q (q (q (w 0x7ec00081710576 0x1dba0b8c01703ea 0x80c00d41c38386 0xb9a0fec8510037) (w 0x40c0f442018d8e 0x154c0f783310036 0x6e00085510a2a 0x7f20d8c1b11035)) (q (w 0x40c0d883311262 0x42a882710036 0xd741a8836103f6 0x5e00b81f502e2) (w 0x27d42da86070119 0x149c132825d0892 0x163c2888529005e 0x155c43288670bc6))) (q (q (w 0x6e2a882190ab2 0x2d12046c15d02c5 0x2d04423825504ca 0x34423b87170caa) (w 0x1334194808d0f9e 0x219401d858f13ea 0x1bc53888670aa6 0x20cc2a8860f0f5e)) (q (w 0x4302801b103a 0x6e00b84a910da 0x43028553010d 0xee00b84a910da) (w 0x6c08180ff1355 0x16942d9401b802e 0x163c2fa81d9010f 0x2340438276811b))))) (q (q (q (q (w 0x155c4338511095a 0x27d2043c58f0aa2 0x78429485cd015a 0x21942c78087103a) (w 0x21b400085510076 0x6c2f384a9002e 0x6e03281ec802f 0x1cfc01dc5550441)) (q (w 0xb9c40986cb0b0e 0x41c0f94087839e 0x22dc19a832b02d6 0xec5248476811b) (w 0x1b2c366873f0e2a 0xf5414b808d05ce 0x5c09d894d0d4a 0x3442868555039e))) (q (q (w 0x3fc3e08b650fc2 0x1402046ca650ffa 0x21c31180ff11ca 0xca40df87e101a2) (w 0x181453287fd011a 0x22b453888b31086 0x40c0ba40878952 0x12a4043808d90b2)) (q (w 0x14a2056c5dd010f 0xc0a017c02f04ba 0x13bc12f836d0632 0x17342ea8b0d13ea) (w 0x163c2f183c7005e 0x21c00b83a50ad2 0x20b2043c0ad011a 0x252043c0870952)))) (q (q (q (w 0x294314862b0c12 0x2994047409589de 0x1bac035408f829a 0x2b60e482e080d7) (w 0x2032083c5690211 0x17ac0f341098aaa 0x5362b08b6e8277 0x2520aec557161d)) (q (w 0xb3c11140958bc6 0x5561e2815482c7 0x9320b8c5550329 0x27403d4175839e) (w 0x2b140bd88d680f7 0x257c3288174813b 0x5560aa853a82eb 0x5ee2a88973025d))) (q (q (w 0x169c10381130c69 0x23e254808e8227 0x1ff4087817b10b1 0x12a4043808f004e) (w 0x9c573808c804f 0x4f40be40278952 0x236281879e810f 0x101a047c02d0825)) (q (w 0x15b443f858f0266 0x4f618c83a28267 0x202c41385531051 0x9dc2d485b2832b) (w 0x6c62c7860513ea 0x9c0008a710329 0x1544017888a8393 0x163c2f180270002)))))) (q (q (q (q (q (w 0x14a017c1c90a22 0x13ac2d3814f0aae 0x154446b85b309ba 0x6c4017414f8b1e) (w 0x9c0008551029e 0x13c2dc402f8392 0x20f42a9883e829f 0x9c0bd80008363)) (q (w 0x40c3dd417b805e 0x44c0a88505034a 0x42a8855310a6 0x44e532802f004e) (w 0x214408186e30f71 0x44e5388a650226 0x154c429810f0ff1 0x21420a8c0270002))) (q (q (w 0x5ec0a887f7021e 0x272089ca710226 0x11dc38b86551682 0x243c19488d7099a) (w 0x4ca04ec58f0bc6 0x12ec13e806f0242 0x13ac277809d016a 0x122c0bd88d709ba)) (q (w 0x2765388113005e 0x2543e985a7026d 0x2741e385b3054e 0x42a881130b1e) (w 0xbc0138017074a 0x1ee42a987ba802f 0x2560818a16804f 0xbc00b81110225)))) (q (q (q (w 0xb9c0ea877e802f 0xac241402f83a6 0x2362015c3eb136a 0x2762f28605106e) (w 0x44626e84eb1129 0x44e288855d12f1 0x1e5a090c04d0f15 0x762099c4e109e2)) (q (w 0x40c4d941518506 0xb9c1648a0882f7 0xd840e683528393 0x74c07781cc83a7) (w 0x43c08187a481df 0x8fc12083a283a7 0x31c100811c83ab 0xe5c5bc41e1866e))) (q (q (w 0x16ac1ca863483cf 0x6340e781e083d3 0x225c0778a3e83c3 0x7b6135812e81df) (w 0x44430286290c4a 0x7dc36741ef958a 0xbec41c41f38d52 0x1dbc3b1895f03e6)) (q (w 0x223c2ac889316be 0x5c01488911046 0x2bd442640298886 0x3bc00b84430052) (w 0xa60d680170886 0x42401d843f07ad 0x1b2c31e873f0dde 0x12402582e701f6))))) (q (q (q (q (w 0x6fc3ea81e1018e 0x5c22188710652 0x43c3f94049839e 0x110c00b84bb12ce) (w 0x3bc08187b481df 0x2ba077c443002e 0x256a057cac50222 0x2bc3da878d0092)) (q (w 0x1a040e78ac50222 0x2134014886103de 0x110c447882301de 0x266447d4029802e) (w 0x15843b685a30093 0x3bc42680291122 0x225a014c443002e 0x5c014867713aa))) (q (q (w 0x169c08840298886 0x237446b85690b66 0x5c01485150c1e 0x20c42640298886) (w 0x25cc221801701de 0x1dea014c0290ae6 0x20e0e78b870392 0x1e32025c04b0189)) (q (w 0x154c43240af887e 0x71440e40c590ce 0x106401f841081df 0x6b62518490807f) (w 0x6fe2d1830d0b71 0x12420e2c0110795 0x1da0e4c4670936 0x70c2f84077888a)))) (q (q (q (w 0x10c10941c3866e 0x28a20f7c5490a8e 0x14020fac0d11696 0x2c3444741fb89ba) (w 0x128c44641fd8aa6 0x7ec25781fb0052 0x6440c3878a8403 0x83e0218308840b)) (q (w 0x2c82109c04d0cf5 0x155c33d421b86c2 0x88e2518a528443 0x209445185591135) (w 0x228400b88948497 0x93e2e98490849b 0x9461e583cd0921 0x3c1e683130359))) (q (q (w 0x2ce2129c00b0022 0xd0c4a442558356 0x2b61a080ac84af 0x9862e585d712e9) (w 0xbf2132c31b06dd 0xa441d426785aa 0x6b646a81ac84df 0x1cd2138c4a70a0d)) (q (w 0x155c2f842758c72 0x1b140ba86ca84fb 0x6445dd4175858a 0x158c306814e8323) (w 0x8a20a7ca010b46 0x3ac24342298412 0x9fe0768b2c81d7 0x14345d88a830765))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c4af876f0dd6 0x7d61a181f4850f 0xa2e59483e116e1 0x2bda149c45f092d) (w 0x3aa14bc46b0bda 0x16fc00140eb87c6 0x6bc093400383ea 0xa6e2cc85ba8533)) (q (w 0xa8e2c8856b0b75 0xa9618983f70015 0x24a153c3e715dd 0xa3c0ec42918522) (w 0xab600480f48553 0x2c5a157c3ef0725 0x9ac15442c3894a 0xaa618c85bb0b72))) (q (q (w 0x1eac3c880b50425 0x6040dc81bb036a 0xe2c17e834e8427 0x99e13383b6858f) (w 0x210a165c4b91085 0x6fa165c2cb1226 0x42ab883f0aa2 0x84c59c42cd8596)) (q (w 0x20fc2ab82cd1076 0xb3441d8acf0596 0x7062c881c08427 0x1242148c4610521) (w 0x19459142cb91aa 0x128c09b850080cb 0x45a09bcac504de 0x34156426f89ca)))) (q (q (q (w 0xb3624d8500855b 0x9ba069c60501a5 0x127c017426f89b6 0xa1c063865512be) (w 0x1ed43ea876f0ec6 0x60419480a50be2 0x1404282862b094e 0x225444786810b2a)) (q (w 0x80446b81fd01a6 0x2b144bd8111051e 0xa4302888d147e 0x21c444986391132) (w 0x18bc306804e805f 0x97c0a8404f8b72 0x31c3eb41118632 0x2cba0fec83b0f6e))) (q (q (w 0x101410842018bd6 0xa1e23689928423 0x20ea16dc1870f89 0xb8641c88430002) (w 0xb8e44b80171145 0x103a12dc2d504b5 0x40432142e5818e 0x13943cb404b8096)) (q (w 0x96403b410189b6 0x9662f6892680ef 0x277a174c4e516d9 0x15a458a42eb8c16) (w 0xaa608882a885df 0x1d20f9c55503e5 0x251c04140758306 0x22d42a988ae8107))))) (q (q (q (q (w 0x1f0c066884485e3 0x4ae15b812a85eb 0x159a0e0c3dd0381 0x44007800b0796) (w 0xbee16281f485f3 0x53417c85911609 0xbe628880010aa2 0xbe4187c60b1401)) (q (w 0x20bc2ab88b485f3 0xc4e26f8a668623 0x207403d82fb1065 0x1ebc43380e70aae) (w 0x7640d187aa80f7 0x16ec2c385930006 0x155c3d480cb0576 0x5a418987bb0f46))) (q (q (w 0x18e403d40e78aa2 0xbe4000810301ce 0x89c00b80d48347 0x68e00b81a301ab) (w 0xe5c28284c902f9 0x5ec31c88470136 0x5f600b81a310b6 0x216c0be80e704f5)) (q (w 0xbe400b80010346 0x219c2ab881c81cf 0x5f431c831082fb 0x23ec2c985bb0566) (w 0x39c175860b0c66 0xbe40008551002e 0xf74058812e81cf 0x154402785a7019e)))) (q (q (q (w 0x22d42ab882f01ce 0x2c600b800105f2 0x5c05880d510b5 0x9ec08182388163) (w 0x81c5cd40d58576 0x81c081803282fb 0x42a882ef01ce 0x42a882ef02fa)) (q (w 0x354058403381ce 0x40c3d440338066 0x214a019c0331036 0xcc2ab87bb0206) (w 0x219a019c2f90002 0x154431c812f0256 0xcc05882f90002 0x974083805281ab))) (q (q (w 0x26642dd85a70566 0x155c2a8812f0b26 0x35401980e70257 0x4ac42340338002) (w 0x18e408a816900f6 0x2c407382f90002 0x18e4058407b8066 0x2c40b488668163)) (q (w 0xce17c803300f6 0x1ee0da812d0775 0xc41f823b1251 0x16a40e6807b0fb6) (w 0x43400b82f10b32 0x65415d85bb0b0e 0x1ee00085510066 0x1ec2ce826b03e1)))))) (q (q (q (q (q (w 0x16ec0b48027002e 0x40ca82bb0aa2 0x3fc3fb407b8066 0xbc400181b1003e) (w 0x161c0b48027002e 0xcc0ca82bb0b76 0x403d85530aa2 0x1f6409a8094803f)) (q (w 0x9c03d8553003e 0xcc000819502d2 0x7c31c80c4803f 0xcc00b800105e2) (w 0x22bc2ac882e803f 0x20742ac8864804f 0x9c31c8a61061a 0x25b4123407b8aa2))) (q (q (w 0x1ec0d085a3012b 0x6fc3d740b18aa2 0x5c05887c30c72 0x7c01980010aa2) (w 0x5c0a7807a8163 0x600f80330002 0x173435382810a91 0xce11f8a10803f)) (q (w 0x21b4430800110c5 0x3561a188da80f7 0x76206fc0df0909 0x2ce2ea82d50166) (w 0x2292043c19b010d 0x12cc25388990002 0x1044223858281cf 0x11a426d85f28257)))) (q (q (q (w 0x27ac00088be825b 0x3a406c8736826b 0x22e40b0853082fb 0x182c31941618576) (w 0x1fc01e80a2832b 0x157a051c0410572 0x9920cdc1351556 0xb4c3278259134e)) (q (w 0x39c09441a188d6 0x22fc55581a10156 0x2ae09a88990336 0x22fc05580e71709) (w 0x2abc45240ab8336 0x12bc05b80ce81cf 0x17a41f081c1025a 0x9c2a881351132))) (q (q (w 0x39c4178557116a 0x9c2ab88b50a22 0x136c4744027905e 0x2ac0f540b788d2) (w 0x120c45283e90532 0x139413082a70642 0x39e25985ed01da 0x1d044d380ab1439)) (q (w 0x3b424185ed0532 0x229447485d70966 0xa0c160419b8642 0x16e4292859c8343) (w 0x75424381a10b6e 0x169c281863511aa 0x17b407682f70966 0x59c05b80e7019e))))) (q (q (q (q (w 0x684061885a8343 0x49a0d0c0ed0bda 0x68e25980ed034a 0x1ffc25987130341) (w 0x46c24841a18346 0x22940dc8033063a 0xc945a389c50156 0x2ac4528a0508ce)) (q (w 0x33c0cd84e90342 0x3b425980b701ce 0x36409c40ab8bda 0x2292073c2cf01d2) (w 0x2ac44c8135176a 0x1cdc1ff89b68237 0x229407484ab01b2 0x46c0558899026a))) (q (q (w 0x4e62538b248237 0x2440be811f0089 0x1514149828f0eb2 0x173c2eb88d50c66) (w 0x6dc0d78493092e 0x4d4452811b0332 0x124c2e480ab1132 0x69409a88a5094e)) (q (w 0x6e405588990332 0x11342ce40458332 0x19c20c409184da 0x944bc40ab87ca) (w 0x2ca08dc5d316e2 0x29c442240b38b96 0x2aa41c888330c72 0x21120bec9eb1086)))) (q (q (q (w 0x210c31c8137826e 0x2cc181419b93d6 0x15444b8800712a6 0x20640d8819b1066) (w 0x210c0be883f0aae 0x15cc40c400793d6 0x20e422582130b76 0xadc2d3826f022e)) (q (w 0xbac1c8812f0c6a 0xb82059c19b1066 0x27ac059800716ba 0x210a003c0b316da) (w 0x85a03cc9eb00f2 0x8ac11980b3807a 0x45e159856b03be 0x9ba03cc079026d))) (q (q (w 0x4de16684670446 0x4dc41d8007068d 0x20f4157812a800f 0x4342b989710b3e) (w 0x20e4000883b0946 0x1e415d89eb1086 0x20fc2f8876312be 0x27ac42182ed029e)) (q (w 0x1e441c82131032 0x25c40d84137800e 0x53c03c82ed0aa2 0x2d720a7c9eb1086) (w 0x20ec40c814f026e 0x1c41c80010426 0x1e4f5884300f2 0x1eac03c83a5043d))))))) (q (q (q (q (q (q (w 0x79c4504007800e 0x161c0b8407989ca 0x4de46b88d91136 0x22820a7c4e70bb1) (w 0x137427585b30b4e 0x154c44d8b0d0b1e 0x11da0b8c6050aa2 0x12ec3db817d8192)) (q (w 0x133427787d70a0e 0x2414282814f111a 0x53e0b885f10eca 0x13ac0cdcac51141) (w 0x4442db41a189ba 0x22842d386350347 0x163c4fa84dd09d6 0x18aa0d2c605161a))) (q (q (w 0x228427585950346 0x1db418785a30262 0x1a098c14f113a 0x12cc3db414f81c2) (w 0x13a43eb80d50a0e 0x22842d3810c81ab 0x51a0d8c2bb0347 0x137c0d8414781a2)) (q (w 0x22340a387d709da 0x17c43b7865501aa 0x1c4278553058a 0x2f2c0bf818b113a) (w 0xb1c31a40d5914a 0x137c45085a703d2 0x3445dc418b89da 0x62e266818b0fae)))) (q (q (q (w 0x1edc0d8c0fd109d 0x18d425981c18722 0x22843fa85a70a0e 0x223427284db00f2) (w 0x141406a824b0316 0x229431c88631136 0x218c0a785ef0262 0x1e609888a50c72)) (q (w 0x3562d382df040d 0x16083800505dd 0x14143eb84cd02f9 0x7dc00288a10626) (w 0x1aa4482856901aa 0x9f42ab876f0eca 0x162b481bf113a 0xeec00182450fad))) (q (q (w 0x1c2dd81cd0b0e 0x5fc15d80cb12e2 0x162b48005104a 0x79c04389391141) (w 0x1abc1248642810f 0xdfc1c081050216 0x2b43eb80870fea 0x1b4432a8afb028e)) (q (w 0x21d444f827d0ede 0x21e0708007058a 0x21c056caa91139 0x7ba002c0050f6e) (w 0x21e2d185110ab6 0xe540438af31139 0xbdc10c800506e6 0x732002c0e1000e))))) (q (q (q (q (w 0x5844b78395022e 0x1617b8005104a 0x1600281b3109d 0x3f43eb83170fe9) (w 0x21e3db884f04ae 0xa5415f899f02b9 0x223425985068197 0x18e44318079000a)) (q (w 0x1a06ac131114a 0x21c1dd80e18476 0x1dbc35486550196 0x20940cb827d109e) (w 0x21e554889d0f6e 0xaec151812d1141 0x22342d485a7010e 0x1fd2002c635000a))) (q (q (w 0xe441cb80878362 0x1e406a87b7000a 0x4c4452863910c6 0x1edc0d58b02800b) (w 0x209203cc0050372 0x15840df40cb821a 0xe944ac81c081ab 0x45e00281ab0fea)) (q (w 0x72c14f80730d55 0x1ce39e858b1656 0x155c33d8a1903f9 0x4c63db8825009a) (w 0xaec0a081ed1525 0xe944ac81810262 0x140dd8799036a 0x45c0568079109e)))) (q (q (q (w 0x18ac088863280f3 0x229430284eb0b2a 0x2b603c88630c72 0x137431585b112f5) (w 0x2b451f819b0222 0x1e44318639114a 0x4460d088ee815b 0x45e26e84eb1141)) (q (w 0xd9c0a9815716f2 0xecc3b386e88263 0x5c40c081110652 0xdec0028a71113a) (w 0x18e445281310fea 0x68a088c07910c6 0x218c31c88a509ba 0x4320a0c0ad00f2))) (q (q (w 0x2b40a081930b52 0x218c31c88a503ae 0x1eda086c00700f2 0xa843cc81b701fa) (w 0x14088810d104a 0x229400381310fea 0x43603c88630c72 0xd9c086812f109d)) (q (w 0x218c31c88a5000e 0x45c069410d80f2 0x15cc5124111958a 0x5c40d281c30552) (w 0x18e44528a71113a 0x434068807910c6 0x165c31580a50fae 0x2b1408b812f147e)))))) (q (q (q (q (q (w 0x229408885e5111a 0x29603c88630c72 0x22740b887e51595 0x218c31c88a514e2) (w 0x44608682c500f2 0x6bc0cf8b030f6d 0x1600281110fae 0x22342f284e702dd)) (q (w 0x1814052884f000a 0x1e44318639114a 0x139c09b80ca814b 0x18444278005111a) (w 0x434052823f0b52 0x2294538889d015a 0x1603c88630c72 0x30a03cc28d0c69))) (q (q (w 0x4d444c40a58b92 0x5d454440ad914a 0x139448c40cb858a 0xc0a086c4bb01da) (w 0x1584511411184ce 0x2d740e484f6822f 0x4de02682e48263 0x10b421983f70261)) (q (w 0x50615b829a8263 0x2c63da80b10f6d 0x2b8a0abca19000d 0x43ea415d819a) (w 0x15a42dd41618fae 0x2284000889482df 0x5d61e5841082e3 0x1f0a0bec4a304a1)))) (q (q (q (w 0x14fc3da417f808a 0x64e4d784108317 0x13345f18a6308ed 0x3c00583cc832f) (w 0x141c0d784f68337 0x686219842d0a02 0x68e2e285cf090d 0x20920d2c4af0a0d)) (q (w 0x69441180011672 0x6cc07e881a8363 0xe9407781690f52 0x3be4f5882d0362) (w 0xffc380808f0a01 0x2b144b28052811f 0x20b431c882f03f6 0x3bc40e405393d6))) (q (q (w 0x14e251805301df 0x2092077c63901dd 0x3bc417802900a6 0x18c2029c9eb105a) (w 0x1a077c5a916ea 0x230c00340e581ca 0x6de1b280068363 0x1a0dfc1e3000d)) (q (w 0x230400341c183b6 0x3b607680068387 0x3d20e4c2f3000d 0x37400340f585b2) (w 0x36606c800681bb 0x1a074c0e9000d 0x179c00341cb8bc2 0x76e2f6800683af))))) (q (q (q (q (w 0x1a0efc5eb000d 0xb4400341e3859e 0x7960f2800683cf 0x1a0f4c8df000d) (w 0x28e400341eb8cae 0x7be11b800683db 0x1a0f8ca35000d 0x1d6400341fd93f2)) (q (w 0x87e13b80068427 0x1a111c6d9000d 0xb6412142278512 0x8ee5738006846f) (w 0x1a121c2dd000d 0x1d0400340f381e6 0x91e5ce8006848b 0x1a124c2d916e1))) (q (q (w 0xb6407b405f80be 0x92e54e800681ef 0x2d20b1c163000d 0xdc00340b585b2) (w 0x5600a8006806f 0x1a05fc0bf000d 0xd40034257856a 0x2e605c8006806b)) (q (w 0x1a09dc13b000d 0x74003425984fe 0x98614b8006803b 0x1a132c2d905e9) (w 0x80400340c38186 0x99e16c82ac8403 0x1a05bc0b7000d 0xb6408d4045808a)))) (q (q (q (w 0x39e07380068237 0x1a0bfc17f000d 0xb6414540a5814a 0x1e086800684db) (w 0x228a086c0051145 0x13240a2426f93d6 0x9ee2338b5684ef 0x154417880ab004d)) (q (w 0x41c07c800a804f 0x2ae25187b3004a 0x2942083c19f1271 0x1b444af82ff0b82) (w 0x23520cfc76f0ec6 0x125c24983ef0bee 0x26640a8427f8946 0x1834249840d0b72))) (q (q (w 0x54631a862f11aa 0x21aa00bc0170269 0x124a09ac4e509b6 0x7dc0cf4281814a) (w 0xdcc58e808a833f 0x22e3b1819f12be 0x2d720cfc4a3092d 0x24140cf83f7032e)) (q (w 0x9ec43085f10eca 0x1f820cbc7af0aae 0x5b44c3416182c2 0x16442b4852682db) (w 0x13a43bb419f87ba 0x19425a87848507 0x16c1e5406581b6 0x3ac2b484190822)))))))) (q (q (q (q (q (q (q (w 0x17a406d84b500ca 0x940e2406587c2 0x962888113029a 0x1c428380a10b71) (w 0x15a45c88065009e 0x4b4272802507c2 0x2ca2012c96907f2 0xf8403380230236)) (q (w 0x9ec2b483f9004a 0x9b402e83f88047 0x194011800904ce 0xac07a40238ad2) (w 0x120424185d308d6 0x1941f085e90046 0x17420c40238ad2 0x3c406f8249079a))) (q (q (w 0x15a41f085e90902 0x8e01184e90046 0x8c130856902e9 0x174c079402587c2) (w 0xfc012402b8276 0x15a4011802b07c2 0x960bd80868047 0xae23584690335)) (q (w 0x14aa011c4af0045 0xe201fc59303ca 0x25c0ae40398c0a 0x13e3b78655019a) (w 0xb2a032c0d10c7d 0x1da038c2a50b4e 0x2c12840778cc2 0x2b144b28011001e)))) (q (q (q (w 0x14f2043c4a303f6 0x86c0d4409795be 0x8e2050cac502ca 0x442740db8722) (w 0x8cc02940df909a 0x3c60dc814e81d7 0xc9a089c2bb00a5 0x1cf40b9411b83ce)) (q (w 0x16602c8052825b 0x56a09dc57100a5 0x7ca0a6c65302da 0x23340a6414f92be) (w 0x14a0a6c6c50d9a 0x25bc029415b845e 0x2abc1fe824e82bb 0xc2403c821482cb))) (q (q (w 0xe74576407983c6 0x272a03cc1e300f2 0x1fc3e081ed04ba 0x78c47d80db036e) (w 0x2de4040800e82db 0x1a9c0ec811b027e 0x10410681ef0146 0x1e40b68309007a)) (q (w 0x6740c087a303c6 0x1e940c48789030a 0x95c0d8404183e2 0x8a201bc7a3006e) (w 0xc0447d82b10382 0x10401b820900aa 0x1e940c281890f12 0x1f5a01bc1e303e2))))) (q (q (q (q (w 0x1063ea801913ee 0x1fcc00c89f70fe9 0x2e42a88041030a 0xac40e08233048a) (w 0x1a40c081e3047e 0x6601b81f10446 0x60407480630245 0x1dc40c487f08083)) (q (w 0x72c0ed816080ab 0x129c0d880c304ae 0x10402a80d9024e 0x7600e81f10302) (w 0x740c781850f15 0x6601b81f10032 0x1fd43f980010ff9 0x27b45d184b3097a))) (q (q (w 0x89c12582150086 0xdc0c0818503e2 0x12f40b0401d8032 0x48c07280ed1746) (w 0x85401e804313da 0x6400e82270496 0x1f1200cc181006e 0x640c6818703e2)) (q (w 0x3c04480a8803b 0x46403f84df09da 0x81403c81b111f6 0x640c081e3178a) (w 0x3743f84037803a 0x88c12b82090386 0xdc0d88901060a 0x640c381e3003a)))) (q (q (q (w 0x6340c287a48033 0x7416d87a2803b 0x1fcc259805e803b 0x1fc40c780010f16) (w 0x60401a87fd0fea 0x1b5c00e4035803a 0x27643f9401d8032 0x1ff456787f50002)) (q (w 0x6436b8543030e 0x36c55440378302 0x150c01b87c1033a 0x7600e814b0032) (w 0x137c0a4880f0181 0x2e405f80c3118a 0x89c0f8801501ca 0xd200ac2230482))) (q (q (w 0x76c2538161030a 0x29406181270176 0x282c0f8854305ee 0x6400e801503c6) (w 0x6143f840358302 0x4e07480d90026 0x4c01a830f0289 0x282c1118241002a)) (q (w 0x78c00c801d03e2 0x6343e040138302 0xc2c0ec40158fc2 0x7601487368033) (w 0x1ce439b83c912c5 0x15cc029401d803a 0x10dc0be824c806b 0x74218842f0e6e)))))) (q (q (q (q (q (w 0xde4e98016803b 0x23a01ec3950555 0xacc02940418946 0x1560ee80528087) (w 0x14a02fc1c100a5 0x158c02940698ad6 0x1fe15e805280f3 0x14a036c06d00a5)) (q (w 0x18c029406f80de 0x17602e805280c7 0x14a040c20300a5 0x19c02940898416) (w 0x23e104805280cf 0x14a051c22b00a5 0x8b402940a58462 0x2a610c821480a7))) (q (q (w 0x104205cc2190581 0x129c12840bf8946 0xf2c1e480be8183 0xd405f40c38ad2) (w 0x44205fc3c90796 0x128412840db8722 0x9d400e40dd8e72 0x259c08787f081cb)) (q (w 0x37425981b30eaa 0x78c12c40dd81ca 0x10c4060817081cb 0x30606e842f086e) (w 0x37606084bd110d 0x37406085f9110d 0x30606088870ade 0x221c2f8804f0f19)))) (q (q (q (w 0x742aa81cf13d6 0x1cba027c0c10ebe 0x2aba027c04f0186 0x2fc027875d079e) (w 0x13c13d8732809f 0x277c0818754809f 0xf240d380f50346 0x13c39c80c10ebe)) (q (w 0x18e42588886817f 0x12bc05f8735003a 0x13c0008738817f 0x221a027c0bf0e66) (w 0x13e02780bf93d6 0x1cd2061c13b0bf1 0x128c24940dd82ae 0x7431c80dc81eb))) (q (q (w 0x40c3aa80bf009e 0x3043af817d0e72 0x12642048492803b 0xd420b40c18a56) (w 0x2a418040dd80de 0x39458d82130066 0x76c07680f103c6 0xf742b484188067)) (q (w 0xc1412d80a481cb 0x2040ec40a5860e 0xa7447d82d5060e 0xb5c04780be8103) (w 0x56a05fc90111fe 0x23c02e80a5814a 0xb2459b815480bb 0x162c26786151286))))) (q (q (q (q (w 0x1cfc38a803b08ee 0x1b1436586cd12be 0x253417383d307aa 0x5c2868555039e) (w 0x2794077821e8077 0x3be0eb86050b2a 0x14a088cae304f9 0x11b4589405380aa)) (q (w 0x1dbc0a7876280ab 0x24ac455800e8233 0x5fa004c00d0012 0x22ec5af81190206) (w 0x46601182f0801b 0x1e0201ec2370079 0x257c3b786d103ee 0x1374129411b8ec6))) (q (q (w 0xbc448412389d6 0xa40438004805f 0x4ee0738280824f 0x1a42c980430b75) (w 0x19603287e280d3 0x35c42380fd0fd9 0x24aa09fc069025e 0x1d9406e85f1004e)) (q (w 0x34445a80650222 0x72013c0450fc6 0x13da022c6d30aca 0x24ac20c83df00aa) (w 0x128c01a80dd00de 0x9fa02ac1af0272 0x9c017406592be 0x4e40d784cd0c72)))) (q (q (q (w 0x49c59c8b5d0946 0xb9c03286c4804f 0x14340e7834301a2 0x51609c804510ca) (w 0x10607480410039 0x175c319813d0391 0x124c2d485cf0b92 0x5aa09ec4a302a2)) (q (w 0x6fc2d481c70032 0x235409e81050216 0x28ec24984970e6a 0x1aa439e807303a2) (w 0x211c13f874b0e8e 0x1e5443481150946 0x143437187ed1096 0x38c0a2804110ca))) (q (q (w 0xa0409c80451672 0x219c07181450082 0x9c062886110de 0x128c09c804500aa) (w 0x660938b5d1672 0x9e5ae84cd1771 0x216c020c0fd0ffd 0xbc2039c12f01ae)) (q (w 0x38e2ab807300d2 0x22d43e18265004e 0x1ca013c1270c72 0x1ce09387c300d2) (w 0x241404583ef0325 0xf9400e41058eca 0x4bc4888b25007e 0x15a4039810510b6))))))) (q (q (w 0x49c5ae84cd0946 0x143413f403f8be2 0xfc3b188af12be 0x9c07181270be2) (w 0x18e401788b50f86 0x312013c019024e 0x4fa017c557027e 0x27a01fc7af032e)) (q (w 0xf4404a847d0b3e 0x2c9400e80670832 0xfbc1ff87cf0192 0xd421a812b17c6) (w 0x49c5ae84cd0946 0x39c86510c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,563009332753899549),(2,14362288214),(3,117111746928692),(4,118211326083207),(5,119860593524869),(6,623959260964815704184081276969),(7,119860593524871),(8,119860593524883),(9,100609676443681),(10,9150287705672744706081),(11,8322211925),(12,8486470664387397099641),(13,1116976830026424440),(14,9798992004),(15,9261337509272361509036),(16,9150287705672744869909),(17,1876181),(18,117659959279641),(19,8486470664387396837441),(20,2072663),(21,117112150016204),(22,125359158239381),(23,69520318722558768198451225),(24,12953510045),(25,5111736737828145618171040608190505),(26,1908776),(27,1531271707766267929),(28,1139544860908839095),(29,17614360282429496646496306924706144276),(30,1135013220714774581),(31,69218936137663914818986048),(32,1134993975837909017),(33,11879686184),(34,125908511039634),(36,130857454526647),(37,8052809885368284702762095335383058),(39,80273342496821),(40,1116979577060253751),(41,70124191570776442023223336),(42,76170481064992696551284776),(44,84121834545192),(46,127555630850088),(47,95118829191208),(49,84121834528808),(50,1860104850584166498),(51,9195003944),(52,15369347112),(53,15975740591099454292000),(54,9731907624),(55,10268778536),(56,981903480452669644),(57,37887359122879497047822885462733029401),(58,386578382959305066761281567924922548912145),(59,1783485376896278532),(60,15638257704),(61,1117010369560707136),(63,11879456808),(64,12282331176),(65,8458022326779394266463513256206342),(66,1116976278525370423),(67,2072791),(68,127005875298344),(69,13909313462567795351593),(70,1117011465112322064),(71,100616522227752),(72,138554371768461),(74,1135037963552194757),(75,108206830817283553666850854),(76,6715299436706505596949),(77,869294794445873177),(78,139102986608813),(80,139104865493112),(81,1044931881714614312),(82,1044935730005082152),(84,1035923583015108649),(85,125908511473797),(86,138552828133500),(87,4464575992129835802660),(88,963886878691368984),(89,1035927981531652233),(90,702645110458195989),(91,120410818682932),(92,7084346957107567919145),(95,824246151842562088),(96,8707908163812969824420),(97,16711876648),(98,8486529200182671515712),(101,3800484172986658922516),(103,1135026966690889852),(105,16980541660),(106,1892545),(107,1409183),(108,84122639949876),(109,12953551031),(110,118760544608296),(111,963886880704634934),(112,106115557081140),(114,125908578574472),(115,896316941429547060),(116,84122639835188),(117,1044931881580167208),(118,117108257234996),(119,16980222004),(120,12953264180),(121,972894631594336308),(122,1761490),(123,954848892909838389),(124,14698610903),(128,1117014217918627960),(131,13758619805),(132,13134545706772720951337),(134,16644751446),(136,4464575987182570119188),(137,12953460776),(139,127008090284165),(140,9298194958170220077161),(141,113945317250806006073974825),(144,5829819668180561502217),(145,139103053734094),(146,15570698415),(147,2072697),(149,8560316192426804543686),(150,15385052988466639962148),(151,1499308),(152,138552895201436),(153,9335169515514951745656),(154,995412629463236672),(155,10330415394599534272529),(156,14429659283),(157,7969961823176100094004),(160,127557107720365),(161,8560325195776627441798),(163,11363757346091440709661),(166,51343297467445340944379911182812946452),(169,12819202207),(172,1116979577060253721),(174,106115624075304),(176,1117010369560412188),(177,1139516270854783028),(178,15503917271),(180,1581209),(183,15839568048),(191,138546787024920),(197,136903425425432),(200,10330469437794794242065),(202,1794238),(204,1310873),(207,134155788370125),(208,1135025867581939865),(209,1130522268021588116),(210,1745056),(214,15973671110),(217,1581239),(230,12953575596),(233,86871619854391),(234,864796144030818462),(235,16980549684),(236,12483674284),(237,16443416628),(239,16443547700),(240,30527775260712291088408584),(241,12282388532),(242,125905692565556),(244,134698496884788),(245,1098981675453677620),(250,562996686222671901),(252,108203325431501441642864647),(253,16980336856),(254,7969952822025031721012),(255,6715317487940734992405),(256,1044961022799355956),(259,15570952368),(263,896320791733747847),(264,8560329705974398378119),(270,1433759),(272,36573806257286895288614920),(282,1286297),(285,16980041780),(286,13892944031),(289,16979845172),(291,117108324327476),(293,12282282036),(298,14429986975),(311,14362280022),(312,14429716633),(313,10268868744),(315,995397782834741403),(316,11678351519),(317,1761493),(318,206716307038249),(321,9298154425769613828149),(323,9335151503865624060082),(328,131402243891334),(353,16711983319),(369,1139547059529613432),(372,1745101),(374,1581228),(382,12953534641),(391,1892571),(395,12953313437),(401,14496817297),(423,106114684666013),(433,127008022667411),(457,13208364209916567396422),(512,15503401095),(513,118761551298717),(515,1035945575865442438),(538,138554036224207),(545,2072789),(580,139102718173332),(586,118761685827731),(590,2040023),(596,2072825),(600,2040021),(603,100617260679327),(633,14429986969),(641,14496768145),(649,15436906723),(718,1135037413527748780),(750,2040037),(808,3481897),(809,3514653),(819,7969885260331690958997),(827,139104663568468),(829,4464580457792821952520),(830,3547417),(833,3547421),(868,160950945671151468505186172948),(881,1302681),(906,3514709),(926,3416421),(930,31133566412661804285370376),(950,16980435134),(966,544994935452770340),(1040,130857454837965),(1060,16980238526),(1061,14429659281),(1067,93091014645392451370721300),(1091,1116972980930379896),(1130,1949907),(1131,16980418780),(1138,14563606552),(1141,1116981226327506974),(1154,3416405),(1157,127008090284242),(1160,14497276039),(1173,118210855846020),(1199,3383655),(1200,118761685704870),(1202,16980312269),(1222,9224471039422762541239),(1223,89464348029142593159110694),(1228,15973810349),(1240,16980492478),(1241,819741999438938137),(1257,1531292598487195673),(1269,249),(1280,2048231),(1297,1044962121640239237),(1328,15571148976),(1346,10330559509787811454981),(1356,1892528),(1361,954848886466486293),(1364,1892542),(1370,108312969494662),(1378,2072783),(1400,14430126151),(1404,16712106200),(1406,16980287693),(1417,14430126233),(1419,16711983320),(1420,16711983257),(1421,7969817696441138839687),(1426,14497276051),(1433,12752183335),(1436,1761440),(1438,16778715295),(1453,1892563),(1454,1802455),(1462,1802453),(1468,1695934),(1480,8818588628805050089668),(1489,14430027929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1cc13e80650ec5 0x1ebc01f88650a1a 0x9c43387af005e 0x18e403d40198032) (w 0x49c2f78019015a 0x20a013c27b0033 0xa0c0e78109015e 0xbe39e8471024e)) (q (w 0x7e401780ff02fd 0x1d8c1cf895f0ffe 0x3413e885b0eca 0x46445a8027000a) (w 0x10d401a8b79115e 0x18e45b684db019e 0x49c00c802305d2 0x20c2c4878c801b))) (q (q (w 0x211a017c343039e 0x1b8c3f68033021e 0x10d401a84e9095e 0x1fb201fc023026a) (w 0x40c423839f01fe 0x7e4017803f0f5e 0x9f43b2876312be 0x21bc013800508e2)) (q (w 0x2de44338865018a 0x10d401a84e90f9e 0x8c0068b6d026a 0x2e2006c1270032) (w 0x7c3174019850a 0x9e2b08a991332 0x7a017c55b1041 0x7e2d18a611332)))) (q (q (q (w 0x3600685a3004d 0x442013caf10115 0xadc1a787cd09ae 0x26442982ed047e) (w 0x34093885b109a 0x51c1a787a2807f 0x49c3e187b505fa 0x173c0134065801a)) (q (w 0x6b2013c3730c66 0x22c08d83ef0b3e 0x3c005801c80e7 0x44c530400b8022) (w 0x6643da400f80f2 0x69459c80050002 0x1ee08180de8023 0x14008800d0366))) (q (q (w 0x28a008c1a51672 0x5041348009042e 0x81c2dd80d505da 0xd408985b90b52) (w 0x2401280b08013 0x440dc81ab0366 0x136c5b64009801a 0x16e45c883db0016)) (q (w 0x35401a8113040e 0x34004827b095e 0x440dc803e804b 0x340d980d5004a) (w 0x10602087c2807f 0x2d41a181f70299 0x1e943d187bb00ca 0x6e402081b50f6a))))) (q (q (q (q (w 0x440c0800d0356 0x3f40904041824e 0x13da032c5510cf6 0x2a8c032814101f2) (w 0x904266803f0082 0x60425182ed0a02 0xf406a81bb0356 0x3400881b5004a)) (q (w 0x1ec0584025824e 0x6cc012803d800a 0x9600680110372 0x6cc0e989b30f59) (w 0x6ac012827b000a 0x4600680110372 0x1e4c429804d0441 0x963d6884d03fe))) (q (q (w 0x155c13e802700e5 0x6ec01287bb004f 0x59459c8181036a 0x3c400481b30946) (w 0x1fe201fc00d0022 0x9412a802701fa 0x2ce40c081b50376 0x240d984a302ca)) (q (w 0xfc006801101e2 0x4407881b3007a 0x26c3d64009801a 0x9ec002801101e2) (w 0x74c004800d0366 0x9ec002801101e2 0x240d2800d0356 0x164031804e800b)))) (q (q (q (w 0x98c13480ea8013 0x2616b8008801b 0x2a008c08f0495 0x2b14091402592ca) (w 0x2a01ec0d3004f 0x1065bc803f832a 0x9c25180550a0d 0x4ec5d1402796ba)) (q (w 0x137c038800a809f 0x1565ae84a309da 0x2a202cc12501c1 0x83c31b8309051a) (w 0x19624984970b9e 0x92027c4a7009d 0x112012cac503f6 0x164c0b740458272))) (q (q (w 0xc3c017800a80e3 0x19c029402f8b46 0x3ac55a841880a7 0x1ce01a801d00ce) (w 0x1ff203dc3170fc1 0x35c42c808381fa 0x1a63e08069025e 0x1ce592804300e5)) (q (w 0x3f43fe821d04f2 0x140409583ff10b2 0x9ec01a84a300d2 0x1cc097408b8f82) (w 0x140409583ff0116 0x9ec251803500d2 0x2c94055801c80d3 0x21c09884a31222)))))) (q (q (q (q (q (w 0x21e15c80a680e7 0x244411f80a912c1 0x22cc0658859025e 0x128c0398165115a) (w 0x1f0413d8897019a 0x192034c05500d2 0x1b2458983730bae 0xa8406581cf10b2)) (q (w 0x21b445683390302 0x11445f8b390f3e 0x94425802709e6 0x34403484ab1166) (w 0x963f0827b112e 0xd8c2008117110d 0x9603484ab004a 0x1a401281af04e1))) (q (q (w 0x9e0368418804b 0x19605180b301d5 0x1f82012c49d0049 0x7d403d40318062) (w 0x22fc47581a5112e 0x228c42c82c50052 0x1a60b3886d004a 0x1ce15f81370f3d)) (q (w 0xec33e88ad02de 0xc1a187170b0e 0x22fc45b8885006e 0x9445180cd0142) (w 0xe3c0ae80310f82 0x16ea03dc1a5112e 0x1c5c2c3867d00e6 0x28445f80370006)))) (q (q (q (w 0xc43e080251146 0x225c03d88b30ac2 0xe3c475815d034a 0x564436816700d2) (w 0xe3e080251146 0x16ec06d826b05d9 0x102018c0350226 0xb8a020c39f020e)) (q (w 0x10d2034c0250886 0x22b408081e1006a 0xdc44b802316da 0x228c08e8679120a) (w 0x1f040638003004a 0x10c00685ba806f 0x562006c12f006a 0xec44b84af0646))) (q (q (w 0x2a6403888b3115a 0x34026879f0572 0x21640978037008e 0x228c45b88850206) (w 0x31c0018337004a 0x1f8400a80690f82 0x1040ac40038006 0x228c0818859002b)) (q (w 0xe01280030f82 0x292013c035004d 0x1e404483050012 0x144c4c681d88013) (w 0xac2d488d7013a 0x1db442489b10266 0x4ca015cafd0c0a 0x19dc0158039158a))))) (q (q (q (q (w 0x6bc201402b88e2 0x1443718002806f 0xe601288a310b2 0x20402e80430285) (w 0xd401c80250012 0x2600184bb01ba 0x140a015c02b05c5 0x43c42c40398966)) (q (w 0x101a01dc0251146 0x68407b8417005e 0xbe25d80230ad2 0xdcc3288b33131d) (w 0x106436486cb0aa2 0x22b401681cf10ae 0xcdc00480bd005e 0xac3f081b910da))) (q (q (w 0xc25d8501004a 0x18cc0358716805f 0x3441e884c708f6 0x39444b841909ee) (w 0x1f8419b80230ad2 0xc25d8501099a 0x1b9c1e8812c8083 0x15841d981a31166)) (q (w 0x10d41b9862f0aa2 0x14040808b790b4e 0x15541c94047915a 0x1d4459859f07e2) (w 0x257c3298aa90c6a 0x1b14366837306fa 0x225c06888570d92 0x10445681cf008e)))) (q (q (q (w 0x228c45b8885005e 0xec01583370306 0x240dc886d0542 0x943f086e30ffa) (w 0xc25d8501099a 0x2ec5ad80a8804b 0x6c08f82d7060a 0x90413b802500b6)) (q (w 0x12ec0978501047e 0x1b8c3fe80090076 0x23400181990006 0xc11a80030976) (w 0x2625c80c28007 0xa00dc4a91149 0x72001c00513d6 0x44c2dc40258422))) (q (q (w 0x7e00f8a008057 0x302017c0050f81 0x8f401f403b8ba6 0x77c0cf820102a6) (w 0x5c00d403f8006 0x15c030801c802f 0x8c58c87b48037 0x11e00288968083)) (q (w 0x362011c0230082 0xc07440418006 0x16e00181d680af 0x77a02ec00303b5) (w 0xc0f140618006 0x1ae00181e480d3 0x7aa039c00303d1 0xc0fe40758006))))))) (q (q (q (q (q (q (w 0x206001824280f7 0x91a044c00301e5 0xc125408b8006 0x2660018162811b) (w 0x39a04dc0030475 0xc003409d8006 0x27e00180b6800f 0x4a050c00301d9)) (q (w 0xc02f40138006 0x29600180ee80bf 0xca02cc00300b1 0xc00840338006) (w 0xe001804e8023 0x142027c2c3005d 0x12ec58b80518dc6 0x116022800504de))) (q (q (w 0x2c5c3e0404f809e 0x1edc00088e50002 0x60118045009e 0xfc03585930075) (w 0xb0c041856901ae 0x228a011c001000a 0x8c00289eb0206 0xa3405140018002)) (q (w 0x8e089802b00ca 0x400285dd10b1 0xae4af80968003 0x5e056801705c5) (w 0x1ac03a825f00e1 0x60008061025e 0x105a01dc0ff0219 0x4a402080571256)))) (q (q (q (w 0xfe255803500de 0x92022c3fb0039 0xff448584950ba6 0x9625185611446) (w 0x2940058099050d 0x144c1d2805b158a 0x445188bf0a66 0xa400288bf0102)) (q (w 0x228a014c005117e 0xfe00287c1007e 0x228a027c27b1145 0x29a02bc00500aa) (w 0x2542dd82910122 0x6f4036802700fe 0x14a013c001006a 0x8744958043042e))) (q (q (w 0xffc0138b2501ae 0xd4280812b1672 0x13c02b80010946 0xa43078533074a) (w 0x14451803f022a 0x1f0442c8051004f 0x1442c8103000a 0x11bc07a4027804e)) (q (w 0x9c0868011003a 0xa6033800c8023 0x9ca008c0270022 0x23c00e804100de) (w 0x18c006403f811a 0x9c00287c1007e 0x3405f8158801b 0xa40088027000a))))) (q (q (q (q (w 0x1e400f400d804e 0x24002800d1166 0xedc02f81cc801b 0x44c01a80590046) (w 0x34002886d001e 0x34002886d0062 0x62c02340098012 0x16dc00c8462801b)) (q (w 0x75403d859d0816 0x2de42d3843511aa 0x2c0b480390dc6 0x4004809f000e) (w 0xca007c0a10912 0x122421a800f0ac2 0x27c01b80070016 0x400480a10976))) (q (q (w 0x12bc57c802e800f 0x1e006805d000e 0x112005c27b0219 0x2354231808b0112) (w 0x2de42d3817902ee 0x12c42578b6d0202 0x2c0028159034a 0x11a003c0070962)) (q (w 0x11c4003c00713d6 0x1f400d80868017 0x2a425b81bd0126 0x4bc098823f1672) (w 0x1a404d802500aa 0x2444592801d0006 0x122001c0090946 0x3655485a30ac2)))) (q (q (q (w 0x1445f80730079 0x462cf802a801f 0xecc24986e511aa 0x1e7c3fe82a106f6) (w 0x2ce40c0884b0dc6 0x22cc0fb88ad0aaa 0x2400284a302ca 0x440d640198002)) (q (w 0x1d1411283ef0d46 0xc8c3cf804d0542 0x643e080fd0ffa 0xcf4459855503ee) (w 0xc007816510b2 0x1f8425188ad10da 0x4004800500aa 0x2164028810c8007))) (q (q (w 0x214086400f800a 0xc007800510b2 0x2740168666801f 0x2a404640018002) (w 0x140411f80011636 0x340348199025e 0x625d8009001e 0x3608680050029)) (q (w 0x6440af80770c41 0x1e0c2fd804b150a 0x2cf407d867d0d06 0x274c3fe87170e2a) (w 0x8401d833d09ae 0x43e0800d02c2 0xc0868017110a 0x14436800f0026)))))) (q (w 0x27ac00580070012 0x20a001c1690003 0x1401788a304aa 0x40c001800113d6) (w 0xe00189eb005e 0x400281b310b1 0x9eb0006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h36 h41 h44 h58 h59 h64 h81 h92 h100 h111 h112 h120 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R u100 Z1801 100),(R u57 Z3124 57)⟩,⟨⟨Z288,Z4092,Z288,Z288⟩,(R u85 Z1156 85),Z2164,Z3456⟩,⟨(R u11 Z521 11),(R (R Z1389 u92 92) u123 123),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3663⟩,⟨Z777,Z1570,(R u101 (R u85 Z2742 85) 101),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1011 u28 28),(R u37 Z1878 37),(R Z3183 u58 58)⟩,⟨⟨Z396,Z4128,Z396,Z396⟩,Z1199,Z2253,Z3506⟩,⟨Z604,(R u85 Z1488 85),(R Z2565 u58 58),Z3743⟩,⟨Z808,(R u127 Z1599 127),(R (R Z2830 u56 56) u63 63),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z3319⟩,⟨Z466,Z1229,(R u37 Z2284 37),Z3559⟩,⟨Z656,Z1518,Z2627,Z3782⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4068,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R u101 Z2000 101),Z3375⟩,⟨Z495,(R (R Z1310 u28 28) u58 58),Z2361,Z3609⟩,⟨Z718,Z1541,(R u120 (R u100 Z2679 100) 120),Z3854⟩,⟨Z924,(R u100 Z1752 100),(R u121 Z2976 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u100 Z1846 100),(R u121 Z3138 121)⟩,⟨⟨Z333,Z4099,Z333,Z333⟩,(R u85 Z1166 85),Z2169,Z3471⟩,⟨(R u11 Z528 11),(R (R Z1393 u75 75) u123 123),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3670⟩,⟨Z785,Z1582,Z2770,Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1036 u92 92),(R u37 Z1885 37),(R Z3207 u128 128)⟩,⟨⟨(R Z403 u104 104),Z4142,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1216,(R u100 Z2257 100),Z3515⟩,⟨(R (R Z615 u75 75) u92 92),Z1500,Z2589,Z3749⟩,⟨(R u112 Z812 112),(R u64 Z1615 64),(R u127 (R u120 Z2841 120) 127),Z3922⟩⟩,⟨⟨⟨Z149,Z4051,Z149,Z149⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z3325⟩,⟨Z472,(R u57 Z1245 57),(R u101 Z2311 101),Z3566⟩,⟨(R Z670 u69 69),Z1524,(R Z2642 u123 123),Z3789⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R u121 Z2933 121),Z3943⟩⟩,⟨⟨⟨Z184,Z4073,Z184,Z184⟩,(R u85 Z1109 85),(R u121 Z2096 121),Z3399⟩,⟨Z499,Z1331,(R u112 Z2368 112),Z3616⟩,⟨(R u11 Z731 11),Z1545,(R u120 (R u100 Z2685 100) 120),Z3861⟩,⟨(R Z930 u81 81),Z1756,(R u121 Z2980 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R (R u100 Z1865 100) u104 104),(R u64 Z3161 64)⟩,⟨⟨(R Z350 u69 69),Z4117,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1171 85),(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R u11 Z532 11),(R u21 Z1456 21),(R u121 Z2516 121),Z3710⟩,⟨Z794,(R u127 Z1586 127),(R u120 Z2791 120),Z3901⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R Z1040 u92 92),(R u101 Z1894 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4148,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1220,(R u112 Z2261 112),Z3524⟩,⟨Z621,Z1507,Z2593,Z3757⟩,⟨Z817,(R u64 Z1626 64),(R u120 Z2889 120),Z3926⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4057,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1082 21),(R u37 Z1959 37),Z3331⟩,⟨Z478,(R u121 Z1268 121),Z2336,Z3572⟩,⟨Z681,Z1530,Z2647,Z3817⟩,⟨Z899,Z1712,(R u121 Z2941 121),Z3947⟩⟩,⟨⟨⟨Z188,Z4081,Z188,Z188⟩,(R u21 Z1130 21),Z2117,Z3424⟩,⟨Z503,(R Z1338 u92 92),Z2372,Z3635⟩,⟨(R u11 Z742 11),Z1551,(R u120 Z2691 120),Z3865⟩,⟨Z941,Z1782,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4017,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,(R (R u100 Z1870 100) u104 104),(R u64 Z3172 64)⟩,⟨⟨Z375,Z4122,Z375,Z375⟩,Z1188,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3500⟩,⟨(R u11 Z567 11),(R u85 Z1475 85),Z2551,Z3716⟩,⟨(R Z803 u48 48),(R u127 Z1592 127),(R u120 Z2795 120),Z3908⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4039,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R u64 Z3277 64)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1224 120),(R u112 (R u100 Z2266 100) 112),Z3543⟩,⟨Z645,Z1513,(R Z2616 u59 59),Z3774⟩,⟨(R u112 Z822 112),(R (R Z1655 u92 92) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128),Z3932⟩⟩,⟨⟨⟨Z175,Z4062,Z175,Z175⟩,(R u21 Z1086 21),(R u37 Z1971 37),Z3351⟩,⟨Z488,Z1288,(R Z2353 u48 48),Z3603⟩,⟨Z692,Z1537,Z2662,Z3830⟩,⟨Z908,(R Z1735 u36 36),(R (R u121 Z2945 121) u123 123),Z3953⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4087,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3433⟩,⟨Z511,(R u11 Z1353 11),Z2395,Z3642⟩,⟨Z758,Z1558,(R u37 (R u21 Z2716 21) 37),Z3871⟩,⟨Z946,(R u100 Z1797 100),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,Z1809,(R Z3129 u63 63)⟩,⟨⟨Z308,Z4093,Z308,Z308⟩,(R u85 Z1157 85),Z2165,Z3458⟩,⟨(R u11 Z522 11),(R (R (R Z1390 u75 75) u92 92) u123 123),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3665⟩,⟨Z779,(R Z1575 u63 63),(R u101 (R u85 Z2745 85) 101),Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u37 Z1879 37),Z3203⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R Z1206 u56 56),(R u112 (R u100 Z2254 100) 112),Z3508⟩,⟨(R (R Z612 u75 75) u92 92),(R u85 Z1490 85),(R Z2567 u58 58),Z3745⟩,⟨Z809,Z1600,(R u127 (R u120 Z2837 120) 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z3321⟩,⟨Z469,Z1235,(R u37 Z2290 37),Z3560⟩,⟨(R Z666 u69 69),Z1519,Z2630,Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3938⟩⟩,⟨⟨⟨Z181,Z4069,Z181,Z181⟩,(R u85 Z1106 85),(R (R Z2009 u104 104) u111 111),Z3384⟩,⟨Z496,(R (R Z1311 u28 28) u58 58),Z2365,Z3613⟩,⟨Z720,Z1542,(R u120 Z2680 120),Z3858⟩,⟨Z926,(R u100 Z1753 100),(R u121 Z2977 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u100 Z1847 100),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R u85 Z1167 85),Z2170,Z3475⟩,⟨(R u11 Z529 11),Z1447,Z2488,Z3696⟩,⟨Z788,(R u127 Z1583 127),Z2771,Z3897⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R Z3208 u128 128)⟩,⟨⟨(R Z404 u104 104),Z4143,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u120 Z1217 120),(R u100 Z2258 100),Z3517⟩,⟨(R (R Z616 u75 75) u92 92),Z1501,Z2590,Z3752⟩,⟨(R u112 Z813 112),Z1620,(R u120 Z2842 120),Z3923⟩⟩,⟨⟨⟨Z155,Z4052,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z3326⟩,⟨Z474,(R u57 Z1248 57),(R u101 Z2320 101),Z3568⟩,⟨Z671,Z1525,(R Z2644 u123 123),Z3792⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),(R u121 Z2934 121),Z3944⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4074,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z3412⟩,⟨Z500,(R Z1335 u92 92),(R u112 Z2369 112),Z3619⟩,⟨(R u11 Z735 11),Z1546,(R u120 Z2686 120),Z3862⟩,⟨(R Z932 u81 81),Z1758,(R u121 Z2981 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4006,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z983 u81 81),(R (R u100 Z1866 100) u104 104),(R u64 Z3162 64)⟩,⟨⟨(R Z352 u69 69),Z4118,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3495⟩,⟨(R u11 Z533 11),(R u21 Z1458 21),(R Z2537 u81 81),Z3712⟩,⟨(R Z800 u48 48),Z1587,(R u120 Z2792 120),Z3902⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4035,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R Z1041 u92 92),(R u101 Z1895 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1221 120),(R u112 Z2262 112),Z3525⟩,⟨Z622,Z1510,Z2594,Z3763⟩,⟨(R u112 Z818 112),(R Z1627 u28 28),(R (R u120 (R Z2906 u104 104) 120) u128 128),Z3927⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4058,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z3337⟩,⟨Z479,(R u121 Z1271 121),Z2346,Z3579⟩,⟨Z684,Z1532,Z2649,Z3820⟩,⟨Z901,Z1729,(R u121 Z2942 121),Z3948⟩⟩,⟨⟨⟨Z261,Z4082,Z261,Z261⟩,(R u21 Z1131 21),Z2135,Z3425⟩,⟨Z505,Z1339,Z2374,Z3637⟩,⟨(R u11 Z743 11),Z1553,(R u120 (R u100 Z2692 100) 120),Z3866⟩,⟨Z943,Z1785,(R (R Z3099 u123 123) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u37 Z1873 37),(R u64 Z3173 64)⟩,⟨⟨Z376,Z4125,Z376,Z376⟩,Z1190,(R u112 Z2250 112),Z3501⟩,⟨Z576,(R u85 Z1481 85),Z2560,Z3733⟩,⟨Z804,(R u127 Z1595 127),Z2797,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨(R Z455 u75 75),Z4158,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u120 Z1226 120),(R u112 (R u100 Z2267 100) 112),Z3545⟩,⟨Z647,Z1514,(R Z2618 u59 59),Z3775⟩,⟨(R u112 Z823 112),(R Z1656 u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z3933⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4063,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1102,(R u37 Z1972 37),Z3352⟩,⟨Z489,Z1294,(R u112 Z2356 112),Z3604⟩,⟨Z694,Z1538,(R u120 Z2674 120),Z3833⟩,⟨Z920,(R u100 Z1749 100),(R u121 Z2973 121),Z3954⟩⟩,⟨⟨⟨Z284,Z4088,Z284,Z284⟩,(R u21 Z1142 21),(R (R Z2142 u41 41) u58 58),Z3437⟩,⟨(R u11 Z516 11),(R u11 Z1355 11),Z2400,Z3645⟩,⟨(R Z771 u75 75),Z1559,(R u37 (R u21 Z2719 21) 37),Z3872⟩,⟨Z954,(R u100 Z1798 100),Z3105,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1811,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),Z2166,Z3467⟩,⟨(R u11 Z524 11),(R (R (R Z1391 u75 75) u92 92) u123 123),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3666⟩,⟨Z780,(R Z1579 u63 63),(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u37 Z1880 37),(R Z3205 u128 128)⟩,⟨⟨(R Z401 u104 104),Z4131,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1213,(R u112 Z2255 112),Z3509⟩,⟨(R Z613 u75 75),(R u85 Z1493 85),Z2579,Z3746⟩,⟨(R u112 Z810 112),Z1606,(R u120 Z2839 120),Z3919⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4048,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1915 37),Z3322⟩,⟨Z470,(R u57 Z1239 57),(R Z2299 u41 41),Z3563⟩,⟨(R Z668 u69 69),Z1520,Z2639,Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R u121 Z2931 121),Z3940⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4071,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1107 85),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3385⟩,⟨Z497,(R (R Z1312 u28 28) u58 58),(R u112 Z2366 112),Z3614⟩,⟨Z723,Z1543,(R u100 Z2683 100),Z3859⟩,⟨Z927,(R u100 Z1754 100),(R u121 Z2978 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R u100 Z1852 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,(R u85 Z1168 85),(R u11 Z2188 11),Z3488⟩,⟨(R u11 Z530 11),(R u21 Z1449 21),(R u57 Z2490 57),Z3707⟩,⟨Z789,Z1584,(R Z2777 u56 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4031,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R u101 Z1889 101),(R Z3210 u128 128)⟩,⟨⟨(R Z405 u104 104),Z4145,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u120 Z1218 120),Z2259,Z3519⟩,⟨(R Z617 u92 92),Z1503,Z2591,Z3754⟩,⟨Z815,(R u64 Z1621 64),(R u127 Z2849 127),Z3924⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,(R u21 Z1080 21),(R u101 Z1941 101),Z3327⟩,⟨Z475,Z1256,Z2329,Z3569⟩,⟨Z677,Z1527,(R Z2645 u123 123),Z3810⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z3945⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4076,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z3415⟩,⟨Z501,(R Z1336 u92 92),(R u112 Z2370 112),Z3620⟩,⟨(R u11 Z736 11),Z1547,(R u100 Z2689 100),Z3863⟩,⟨(R Z934 u81 81),Z1763,(R u121 Z2982 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R (R u100 Z1867 100) u104 104),Z3166⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,Z1182,(R (R Z2220 u75 75) u123 123),Z3496⟩,⟨Z565,(R u21 Z1462 21),Z2541,Z3713⟩,⟨(R Z801 u48 48),(R u127 Z1588 127),(R u120 Z2793 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4152,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1222,(R u100 Z2264 100),Z3528⟩,⟨(R Z643 u5 5),Z1511,Z2610,Z3765⟩,⟨(R u112 Z819 112),(R Z1653 u92 92),(R (R u120 Z2907 120) u128 128),Z3929⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u21 Z1084 21),(R u37 Z1969 37),Z3339⟩,⟨Z480,(R u121 Z1274 121),Z2347,Z3598⟩,⟨Z689,Z1533,Z2651,Z3823⟩,⟨Z903,Z1732,(R u121 Z2943 121),Z3950⟩⟩,⟨⟨⟨Z262,Z4083,Z262,Z262⟩,(R u21 Z1133 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3427⟩,⟨Z506,(R Z1340 u92 92),Z2375,Z3639⟩,⟨Z748,Z1554,(R u100 Z2693 100),Z3868⟩,⟨Z944,(R Z1788 u36 36),(R (R (R Z3100 u92 92) u123 123) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1875 37),(R u64 Z3174 64)⟩,⟨⟨Z377,Z4126,Z377,Z377⟩,Z1193,(R u100 Z2251 100),Z3503⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1482 85),(R Z2562 u58 58),Z3735⟩,⟨Z806,(R u127 Z1597 127),Z2804,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3317⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u120 Z1227 120),(R u112 Z2268 112),Z3547⟩,⟨Z648,Z1516,(R Z2619 u59 59),Z3776⟩,⟨Z824,(R (R Z1657 u92 92) u128 128),(R u57 Z2923 57),Z3934⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4065,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1103 85),(R u37 Z1973 37),Z3359⟩,⟨Z491,Z1296,(R u112 Z2358 112),Z3606⟩,⟨Z695,Z1539,(R u100 Z2676 100),Z3835⟩,⟨Z921,(R u100 Z1750 100),(R u121 Z2974 121),Z3955⟩⟩,⟨⟨⟨Z285,Z4089,Z285,Z285⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3439⟩,⟨(R u11 Z518 11),(R u11 Z1358 11),(R (R Z2406 u48 48) u63 63),Z3651⟩,⟨(R (R Z773 u75 75) u111 111),Z1561,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z957,(R u100 Z1799 100),(R u57 Z3111 57),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,Z1817,(R u121 Z3137 121)⟩,⟨⟨(R Z326 u5 5),Z4098,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),Z2167,Z3469⟩,⟨(R u11 Z525 11),(R (R (R Z1392 u75 75) u92 92) u123 123),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3668⟩,⟨Z783,Z1580,Z2753,Z3892⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u37 Z1882 37),(R Z3206 u128 128)⟩,⟨⟨(R Z402 u104 104),Z4141,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u120 Z1215 120),(R u112 Z2256 112),Z3512⟩,⟨(R (R Z614 u75 75) u92 92),Z1496,Z2588,Z3747⟩,⟨Z811,Z1609,(R u127 (R u120 Z2840 120) 127),Z3920⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1076,(R u101 Z1936 101),Z3323⟩,⟨Z471,(R u57 Z1242 57),(R u101 Z2310 101),Z3564⟩,⟨(R Z669 u69 69),Z1521,(R Z2641 u123 123),Z3786⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R u121 Z2932 121),Z3941⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4072,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3390⟩,⟨Z498,(R (R Z1314 u28 28) u58 58),(R u112 Z2367 112),Z3615⟩,⟨Z724,Z1544,(R u120 Z2684 120),Z3860⟩,⟨Z929,Z1755,(R u121 Z2979 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u100 Z1853 100),Z3158⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3489⟩,⟨(R u11 Z531 11),(R u21 Z1452 21),Z2511,Z3708⟩,⟨Z791,Z1585,(R u120 Z2790 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,Z1219,(R u112 (R u100 Z2260 100) 112),Z3521⟩,⟨Z618,Z1506,Z2592,Z3756⟩,⟨(R u112 Z816 112),(R u64 Z1622 64),(R u127 Z2850 127),Z3925⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4055,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1081 21),Z1958,Z3328⟩,⟨Z477,(R u121 Z1265 121),Z2335,Z3570⟩,⟨Z678,Z1529,(R Z2646 u123 123),Z3816⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z3946⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4077,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1129,(R u121 Z2106 121),Z3417⟩,⟨Z502,(R Z1337 u92 92),(R u112 Z2371 112),Z3632⟩,⟨(R u11 Z741 11),Z1550,(R u120 (R u100 Z2690 100) 120),Z3864⟩,⟨Z936,Z1765,Z3052,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u81 81),(R (R u100 Z1869 100) u104 104),Z3168⟩,⟨⟨Z374,Z4121,Z374,Z374⟩,Z1187,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3498⟩,⟨(R u11 Z566 11),(R u21 Z1464 21),Z2547,Z3715⟩,⟨(R Z802 u48 48),(R u127 Z1589 127),(R u120 Z2794 120),Z3905⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4037,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1046 21),(R u101 Z1898 101),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),Z2265,Z3534⟩,⟨(R Z644 u5 5),Z1512,(R Z2615 u59 59),Z3773⟩,⟨(R u112 Z821 112),(R (R Z1654 u92 92) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128),Z3930⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4060,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u37 Z1970 37),Z3341⟩,⟨Z486,(R u121 Z1277 121),Z2348,Z3601⟩,⟨Z690,Z1536,Z2656,Z3825⟩,⟨Z906,(R Z1734 u36 36),(R u121 Z2944 121),Z3951⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4084,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3428⟩,⟨Z510,Z1341,Z2380,Z3641⟩,⟨Z753,Z1556,(R u37 (R u21 Z2710 21) 37),Z3869⟩,⟨Z945,(R u100 Z1796 100),(R (R (R Z3101 u92 92) u123 123) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u37 Z1876 37),Z3178⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,Z1194,Z2252,Z3505⟩,⟨Z602,(R u85 Z1487 85),(R Z2563 u58 58),Z3742⟩,⟨(R u112 Z807 112),(R u127 Z1598 127),Z2806,Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z3318⟩,⟨⟨Z463,Z4165,Z463,Z463⟩,(R u120 Z1228 120),(R u37 Z2278 37),Z3553⟩,⟨Z654,Z1517,(R Z2620 u59 59),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1658 u92 92) u128 128),(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨Z178,Z4066,Z178,Z178⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z3372⟩,⟨Z492,Z1305,(R u112 Z2359 112),Z3608⟩,⟨Z697,Z1540,(R u120 Z2678 120),Z3841⟩,⟨Z922,(R u100 Z1751 100),(R u121 Z2975 121),Z3956⟩⟩,⟨⟨⟨Z287,Z4090,Z287,Z287⟩,Z1154,Z2161,Z3445⟩,⟨(R u11 Z519 11),(R (R Z1363 u28 28) u59 59),(R u112 Z2474 112),Z3661⟩,⟨(R (R Z775 u75 75) u111 111),Z1565,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z960,(R u100 Z1800 100),(R u57 Z3112 57),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
