import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (lf 1925293) (lf 1794255) (lf 15906709713)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 14295916691) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 68725718491165) (lf 3522845)) (node (lf 864779649745649808) (lf 117111478853765) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 10000343173) (lf 9664225296) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 15906480325) (lf 2056437)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148056213) (lf 1761367) (lf 139104597409980)) (node (node (lf 846764701413228692) (lf 16913031292) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576148511) (lf 6510321697) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 98531217785703672605851654) (lf 16712016101) (lf 3473751))) (node (node (node (lf 13355786375) (lf 10469425180) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 1071971074416623758) (lf 16712114405)) (node (node (lf 117108525670533) (lf 126455917625396) (lf 117108525670533) (lf 117108525670533)) (lf 8254890043) (lf 136904298930391) (lf 3187075)) (node (node (lf 105014032031895) (lf 138552693194836) (lf 105014032031895) (lf 105014032031895)) (lf 4362575905) (lf 57731139018789) (lf 3522871)) (node (lf 56627600613383) (lf 44535120453701) (lf 1958123) (lf 3375461))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783057) (lf 123709085556881) (lf 25233924200)) (node (node (lf 1269787) (lf 16643981366) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 14698569883) (lf 3457297)) (node (node (lf 6509830173) (lf 15772450916) (lf 6509830173) (lf 6509830173)) (lf 1728707) (lf 56631493189671) (lf 3227973)) (node (lf 10920940892388331929636) (lf 128107668906121) (lf 9298226494919463764140) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1053962173398220994) (lf 130857723297968)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 1744981) (lf 8389615677)) (node (node (lf 51129505521691) (lf 15033172035) (lf 51129505521691) (lf 51129505521691)) (lf 139101174472861) (lf 53332690001999) (lf 3178789)) (node (lf 811043) (lf 125908377182341) (lf 66527500738633) (lf 3178833))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 1695823) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 15771959336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170427993702438) (lf 188022797295686) (lf 16779165886)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 12953575611) (lf 15101264080) (lf 3178801)) (node (lf 125906229469349) (lf 113812943986823) (lf 136904835899561) (lf 3178845))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 44535388905489) (lf 16980549845)) (node (node (lf 954862087049461892) (lf 138550545711156) (lf 954862087049461892) (lf 954862087049461892)) (lf 16845873339) (lf 136903762026697) (lf 3293443)) (node (node (lf 855771900802154638) (lf 14362173526) (lf 855771900802154638) (lf 855771900802154638)) (lf 12953575585) (lf 13134550210374361710628) (lf 3211583)) (node (lf 88859811084653856798556166) (lf 12101532530700077023300) (lf 68726792429645) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 116558836432926) (lf 110510650499205) (lf 110510650499205)) (lf 97318390276241) (lf 14027399313) (lf 16712016089)) (node (node (lf 10404369013426501148690) (lf 109964048269376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 68725987057755) (lf 3375385)) (node (node (lf 6509830161) (lf 15772467302) (lf 6509830161) (lf 6509830161)) (lf 55530505183301) (lf 13208337187768711561254) (lf 3227975)) (node (lf 97318121824421) (lf 8560262142083443769480) (lf 16040911055) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3211649) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 7315529805) (lf 1007715)) (node (node (lf 783713206245908614) (lf 98967321215016) (lf 783713206245908614) (lf 783713206245908614)) (lf 33538661834789) (lf 1531274456545771588) (lf 8389369917)) (node (node (lf 10478164998020239958028) (lf 15435874371) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 139100905906333) (lf 52232641437727) (lf 3309863)) (node (lf 29139809902597) (lf 1630279) (lf 15638257893) (lf 3375445))) (node (node (node (lf 1105927) (lf 9664552976) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 6375989319) (lf 2056419)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 16711688373) (lf 1108004270019068054) (lf 8389599297)) (node (node (lf 52231030431759) (lf 136352864600136) (lf 52231030431759) (lf 52231030431759)) (lf 12819325087) (lf 123709555343520) (lf 3424565)) (node (lf 125906229436549) (lf 127008023109831) (lf 15638012073) (lf 3318163))) (node (node (node (lf 4899020807) (lf 125354795368476) (lf 4899020807) (lf 4899020807)) (lf 35737416605737) (lf 12396644407632502259728) (lf 16443416757)) (node (node (lf 117658348609682) (lf 13422362678) (lf 117658348609682) (lf 117658348609682)) (lf 16845856923) (lf 1117012018962530504) (lf 3482023)) (node (node (lf 53328528793629) (lf 125359358771296) (lf 53328528793629) (lf 53328528793629)) (lf 869299194305052832) (lf 9003074085041039229092) (lf 3375425)) (node (lf 95668787273862) (lf 12101532530700077006856) (lf 16980484325) (lf 3424615))) (node (node (node (lf 900812293645844612) (lf 126454441230366) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879686289) (lf 5839167571) (lf 8389615675)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (lf 95509714830349899919622172) (lf 53332555767885) (lf 3490073)) (node (node (lf 123705863954589) (lf 16644923512) (lf 123705863954589) (lf 123705863954589)) (lf 55531042086981) (lf 9076870068535266394310) (lf 3408201)) (node (lf 97318121808009) (lf 745539) (lf 16040714415) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 7315628109) (lf 811059)) (node (node (lf 82209907356971112272592904) (lf 13087604776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 169328817643556) (lf 1098997070630109332) (lf 1139548161054703804)) (node (node (lf 103914654638229) (lf 1597547) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 53332690051105) (lf 3522857)) (node (lf 55528357404677) (lf 47833655336967) (lf 16712016103) (lf 3490133))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 16040730831) (lf 1859763)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 16644571316) (lf 123709622509781) (lf 211114554818624)) (node (node (lf 88521357615255) (lf 125358553464916) (lf 88521357615255) (lf 88521357615255)) (lf 35738356260897) (lf 15504023779) (lf 3359031)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 909419) (lf 3440993))) (node (node (node (lf 2751602697) (lf 10603487262) (lf 2751602697) (lf 2751602697)) (lf 11215908654132681342992) (lf 14027448465) (lf 2023655)) (node (node (lf 2293792) (lf 15301640246) (lf 2293792) (lf 2293792)) (lf 68723839311931) (lf 6241869851) (lf 3178761)) (node (node (lf 53328528793617) (lf 136354475212896) (lf 53328528793617) (lf 53328528793617)) (lf 680003) (lf 9003074085041038983332) (lf 3506497)) (node (lf 22542605918217) (lf 119310502125705) (lf 16980484269) (lf 3178861))) (node (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 12953460881) (lf 5839151123) (lf 16980599003)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 68725987057693) (lf 3293467)) (node (lf 106113677893777) (lf 97926681115943859833552900) (lf 9076870067985174806694) (lf 3162443)) (node (lf 876591) (lf 1679555) (lf 16040960209) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 1532079) (lf 1925327) (lf 15906709681)) (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (lf 3959873587) (lf 14698602707) (lf 2072701)) (node (node (lf 981886983818403986) (lf 14228676692) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3359007)) (node (lf 303139) (lf 125907571875973) (lf 66527500755017) (lf 3342667))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 13758931085) (lf 2007267)) (node (node (lf 7674638247921714299016) (lf 125355600674856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857884217955877012) (lf 1540282755446358086) (lf 16779231470)) (node (node (lf 846764701413228684) (lf 116561655005256) (lf 846764701413228684) (lf 846764701413228684)) (lf 34638307647519) (lf 6510223393) (lf 3309867)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 15638241481) (lf 3490135))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 1712209) (lf 16712114389)) (node (node (lf 117110136348821) (lf 12080472116) (lf 117110136348821) (lf 117110136348821)) (lf 4228341787) (lf 136903762043081) (lf 3195139)) (node (node (lf 105014031999119) (lf 123159664394326) (lf 105014031999119) (lf 105014031999119)) (lf 11806208975238779502624) (lf 59930162274341) (lf 3178813)) (node (lf 56628540203047) (lf 40136939708425) (lf 1925347) (lf 3391845))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 12953460911) (lf 14027432081) (lf 16712130777)) (node (node (lf 50029859676187) (lf 16912449590) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 16846119067) (lf 3358995)) (node (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (lf 1859779) (lf 13208364209916567371846) (lf 3293509)) (node (lf 10920940888539839889416) (lf 8560262142083443769540) (lf 1957999) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 1679437) (lf 130857723101360)) (node (node (lf 113809185431687) (lf 1925155) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 1531274456545771588) (lf 68727731888189)) (node (node (lf 51131384602653) (lf 15033983072) (lf 51131384602653) (lf 51131384602653)) (lf 103915996946589) (lf 53332690001951) (lf 3227941)) (node (lf 1351717) (lf 7822338331541218279556) (lf 66527500738601) (lf 3211601))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 5436465223) (lf 2023651)) (node (node (lf 1234031381231910931) (lf 136350717116456) (lf 1234031381231910931) (lf 1234031381231910931)) (lf 170428463505446) (lf 1540282755446358086) (lf 16510730430)) (node (node (lf 34636831121435) (lf 126457259802696) (lf 34636831121435) (lf 34636831121435)) (lf 106115691307167) (lf 123709555343520) (lf 3211569)) (node (lf 125905424130181) (lf 127008023060679) (lf 128108474212521) (lf 3277149))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 53331750363153) (lf 16980549813)) (node (node (lf 118208171532435) (lf 12885426230) (lf 118208171532435) (lf 118208171532435)) (lf 12819325107) (lf 136904298930377) (lf 3326211)) (node (node (lf 855771350710796430) (lf 15772336214) (lf 855771350710796430) (lf 855771350710796430)) (lf 12953559217) (lf 13134568226422339960868) (lf 3277119)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 68726792429613) (lf 3539301))) (node (node (node (lf 110512261111941) (lf 117658348077086) (lf 110512261111941) (lf 110512261111941)) (lf 11879686313) (lf 15101206673) (lf 1121531563521933528)) (node (node (lf 87421711769747) (lf 116561118134336) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 68725718605909) (lf 3408153)) (node (node (lf 6510092321) (lf 136354877866086) (lf 6510092321) (lf 6510092321)) (lf 55531042054213) (lf 131407277777095) (lf 3293511)) (node (lf 11342766245) (lf 8560262142083443753096) (lf 16040911023) (lf 3391859)))) (node (node (node (node (lf 106662426886276) (lf 3342721) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 6241755205) (lf 1007699)) (node (node (lf 927837191354310790) (lf 11274731560) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387141674136125476) (lf 186923151433796) (lf 68726792364093)) (node (node (lf 103914654638235) (lf 15436636262) (lf 103914654638235) (lf 103914654638235)) (lf 7084401006900703232156) (lf 12913153249393756454942) (lf 3375401)) (node (lf 55528894308389) (lf 47834058006599) (lf 136904835916005) (lf 3391829))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 7449731143) (lf 2056403)) (node (node (lf 12013756563) (lf 12080144436) (lf 12013756563) (lf 12013756563)) (lf 16711590057) (lf 9076770979996205891734) (lf 8389402689)) (node (node (lf 10551816850933027127310) (lf 138551887888456) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12819226783) (lf 123709555343520) (lf 3473717)) (node (lf 810742502202318980) (lf 127007486173319) (lf 136904835670185) (lf 3342687))) (node (node (node (lf 1140924421) (lf 126454307012636) (lf 1140924421) (lf 1140924421)) (lf 35737416605713) (lf 123709085573321) (lf 2040055)) (node (node (lf 117658348609670) (lf 14227767350) (lf 117658348609670) (lf 117658348609670)) (lf 9224227824150620029082) (lf 1117015867454554312) (lf 3514795)) (node (node (lf 2214846481) (lf 126458870415456) (lf 2214846481) (lf 2214846481)) (lf 1597507) (lf 8707908163813707907236) (lf 3408193)) (node (lf 126455112851590) (lf 114912455614661) (lf 15906676941) (lf 3457383))) (node (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751733905) (lf 6107603027) (lf 8255135803)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 68725987057749) (lf 3522841)) (node (node (lf 106113677910161) (lf 16912449643) (lf 106113677910161) (lf 106113677910161)) (lf 55531042021381) (lf 9076870068535266394278) (lf 3457353)) (node (lf 15637749925) (lf 876635) (lf 16040911055) (lf 3408249)))) (node (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (lf 12684992677) (lf 100344827939109294114897932) (lf 679987)) (node (node (lf 82209907429036952849072136) (lf 109962437656616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170917) (lf 9002984002601856041108) (lf 139105000128700)) (node (node (lf 103914654638221) (lf 16643981379) (lf 103914654638221) (lf 103914654638221)) (lf 35738356244535) (lf 6510338129) (lf 3162411)) (node (lf 55528894275589) (lf 56629748359175) (lf 15638257865) (lf 3539285))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 91277957943850287122137102) (lf 16040714439) (lf 1728691)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 16644473000) (lf 119311441764553) (lf 211114286383168)) (node (node (lf 88521357615247) (lf 126458065109076) (lf 88521357615247) (lf 88521357615247)) (lf 4362592317) (lf 1053968771944571074) (lf 3408183)) (node (lf 56628003282983) (lf 8486466154191170060422) (lf 876643) (lf 3490145))) (node (node (node (lf 4899086345) (lf 92369580261406) (lf 4899086345) (lf 4899086345)) (lf 106114751783081) (lf 123709085556937) (lf 2023639)) (node (node (lf 2293768) (lf 15435874358) (lf 2293768) (lf 2293768)) (lf 33539064504349) (lf 6376087635) (lf 3227913)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 811075) (lf 1892455) (lf 3522881)) (node (lf 26940786663433) (lf 119311039013061) (lf 15906480301) (lf 3195245))) (node (node (node (lf 95118293049477) (lf 442403) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 6107586579) (lf 16980598971)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 68725718556749) (lf 3326235)) (node (lf 123705863938193) (lf 117111747322053) (lf 1908841) (lf 3195211)) (node (lf 10994736881380318609442) (lf 1794253) (lf 16040960177) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 1794243) (lf 15906513073)) (node (node (lf 43432789811215) (lf 15033172003) (lf 43432789811215) (lf 43432789811215)) (lf 3691405331) (lf 14430134419) (lf 8389615725)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 53332690034775) (lf 3490079)) (node (lf 319523) (lf 125908377247941) (lf 66527500754985) (lf 3457357))) (node (node (node (lf 13221568645) (lf 109960827043856) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 15906480269) (lf 2007251)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036711974) (lf 188022797295698) (lf 137455464202430)) (node (node (lf 846763051944411276) (lf 117661166649416) (lf 846763051944411276) (lf 846763051944411276)) (lf 11732417495893935505438) (lf 12986944728738600452128) (lf 3326251)) (node (lf 95119098552453) (lf 118211393167559) (lf 15638241449) (lf 3539287))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 53331750412361) (lf 16712114357)) (node (node (lf 117110136283269) (lf 15772057652) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 123709622493385) (lf 3227907)) (node (node (lf 855771900802187414) (lf 125358687682646) (lf 855771900802187414) (lf 855771900802187414)) (lf 12953575613) (lf 13134568226422340206660) (lf 3277117)) (node (lf 56628540137479) (lf 44535120453641) (lf 2056427) (lf 3424613))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (lf 11879702673) (lf 15101206729) (lf 16712114409)) (node (node (lf 50031738740763) (lf 12885450816) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311917) (lf 137453652033690) (lf 3391763)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 13208364209916567371814) (lf 3342661)) (node (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 1648378493627121710) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5436448837) (lf 130857454665904)) (node (node (lf 96217938927759) (lf 16643981347) (lf 96217938927759) (lf 96217938927759)) (lf 102266662445202) (lf 186923151433810) (lf 8389501021)) (node (node (lf 10478164998020239958042) (lf 15301640259) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139100905971885) (lf 53332689936415) (lf 3309861)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 57731139051561) (lf 3260753))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 6376005711) (lf 2023635)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711974) (lf 1108004270019068102) (lf 137455464202430)) (node (node (lf 52231030448159) (lf 13422649416) (lf 52231030448159) (lf 52231030448159)) (lf 12953575599) (lf 15101264032) (lf 3375413)) (node (lf 125906229502117) (lf 118210990497927) (lf 16712016073) (lf 3211615))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 12396644407632502292552) (lf 16443547861)) (node (node (lf 118208171532423) (lf 548918) (lf 118208171532423) (lf 118208171532423)) (lf 12819325083) (lf 1008925627905638600) (lf 3350935)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 12953559201) (lf 130307497435301) (lf 3326271)) (node (lf 127004935774343) (lf 12101532526851584983048) (lf 13429720636300764741676) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 8265082710607389065360) (lf 2056315)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 51133398294557) (lf 3424537)) (node (node (lf 88521357631633) (lf 138553901154406) (lf 88521357631633) (lf 88521357631633)) (lf 46734143692805) (lf 128108608413863) (lf 3342663)) (node (lf 11879653543) (lf 630851) (lf 1958095) (lf 3539315)))) (node (node (node (node (lf 872488965) (lf 85771570872336) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 7315497029) (lf 1007667)) (node (node (lf 9346855575561) (lf 105564391079976) (lf 9346855575561) (lf 9346855575561)) (lf 169328817643570) (lf 1098997070630109380) (lf 14020088513050138345532)) (node (node (lf 103914386186389) (lf 876611) (lf 103914386186389) (lf 103914386186389)) (lf 9298023808194401697948) (lf 1843297) (lf 3408169)) (node (lf 55528088969221) (lf 56630151028807) (lf 128108608659657) (lf 3424597))) (node (node (node (lf 4764803079) (lf 136349106503696) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 7449862223) (lf 2056371)) (node (node (lf 14161240211) (lf 13087703092) (lf 14161240211) (lf 14161240211)) (lf 16711688361) (lf 1108004270018969750) (lf 8120967233)) (node (node (lf 10551960982613844549658) (lf 117661971955796) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 864796144299262110) (lf 1859683) (lf 3506485)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 9150634525732254580904) (lf 3375457))) (node (node (node (lf 2751537157) (lf 136349911810076) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 14027448521) (lf 16712130791)) (node (node (lf 18790744072) (lf 14362001462) (lf 18790744072) (lf 18790744072)) (lf 1548349) (lf 1794139) (lf 3547567)) (node (node (lf 4362346527) (lf 15033262176) (lf 4362346527) (lf 4362346527)) (lf 565315) (lf 9003056068993060733092) (lf 3440961)) (node (lf 126455515504774) (lf 119310502125765) (lf 15906676909) (lf 3506535))) (node (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 12953460905) (lf 5704933395) (lf 13946297033705294348346)) (node (node (lf 102815008776339) (lf 12885778496) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 53332555767837) (lf 3195163)) (node (node (lf 123705863954577) (lf 16913358972) (lf 123705863954577) (lf 123705863954577)) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3490121)) (node (lf 11879653513) (lf 12175328519692063703106) (lf 16040911023) (lf 3424633)))) (node (node (node (node (lf 4630814725) (lf 9664118800) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 14027432133) (lf 1666398938913718322)) (node (node (lf 82209907429036952849055752) (lf 116559507521576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685058213) (lf 1098995421161226388) (lf 139105000063164)) (node (node (lf 103914386137229) (lf 16644595832) (lf 103914386137229) (lf 103914386137229)) (lf 35738356211759) (lf 6510338081) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 15638257833) (lf 3359063))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 13893165199) (lf 9224480056518695862450)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 16644571304) (lf 136903762043093) (lf 1729450434685042752)) (node (node (lf 105014166282395) (lf 15772319828) (lf 105014166282395) (lf 105014166282395)) (lf 4362592305) (lf 1876069) (lf 3473719)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 1007723) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 98966650126366) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 14027432137) (lf 16577781975)) (node (node (lf 18790744072) (lf 876598) (lf 18790744072) (lf 18790744072)) (lf 68723570860085) (lf 6376087579) (lf 3326217)) (node (node (lf 2214830097) (lf 126459138850916) (lf 2214830097) (lf 2214830097)) (lf 1614019) (lf 57731273482311) (lf 3547567)) (node (lf 57727112241161) (lf 114912455598217) (lf 139104127590573) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 14430150867) (lf 2056411)) (node (node (lf 837756402579759250) (lf 13422362691) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 51132995575837) (lf 3391773)) (node (lf 123708011454621) (lf 125907840344261) (lf 66527500755045) (lf 3244363)) (node (lf 1433773) (lf 1925325) (lf 16040927441) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 1925339) (lf 130857723298000)) (node (node (lf 87420906365063) (lf 15301640227) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 14698569875) (lf 8389615709)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 53332690034719) (lf 3522847)) (node (lf 417827) (lf 125907840311429) (lf 57731273269289) (lf 3539277))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 1062963875027648652) (lf 2007219)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463505458) (lf 188022327492678) (lf 16779231422)) (node (node (lf 846764701413179532) (lf 123158724870216) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115691405471) (lf 123709622460577) (lf 3440943)) (node (lf 125905692598437) (lf 127007486189767) (lf 136904835899593) (lf 3391835))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 53331750395977) (lf 16980549861)) (node (node (lf 810733704834072708) (lf 136351522422836) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685107355) (lf 136904298930389) (lf 3252619)) (node (node (lf 855771900802187406) (lf 126458199326806) (lf 855771900802187406) (lf 855771900802187406)) (lf 12953575601) (lf 13134568226422340206628) (lf 3162431)) (node (lf 88858040197222780681601030) (lf 57729259970569) (lf 1941613) (lf 3457381))) (node (node (node (lf 110512261111943) (lf 109961766567966) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 123709085524113) (lf 16712114393)) (node (node (lf 10404369013426501156891) (lf 13087801408) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311901) (lf 53332555817045) (lf 3490067)) (node (node (lf 4362346513) (lf 15435915366) (lf 4362346513) (lf 4362346513)) (lf 46734412161093) (lf 108202919607636519910162470) (lf 3211591)) (node (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 1958119) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3178881) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 6241787981) (lf 129757943038128)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 186922681647172) (lf 8389500989)) (node (node (lf 10478164998020038606860) (lf 15302418532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905971869) (lf 52232909938719) (lf 3211559)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 66527500509225) (lf 3293521))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 7449747535) (lf 2023603)) (node (node (lf 10403094675) (lf 12080037940) (lf 10403094675) (lf 10403094675)) (lf 12953493673) (lf 972895731106496662) (lf 8389599329)) (node (node (lf 52231030431771) (lf 15772221512) (lf 52231030431771) (lf 52231030431771)) (lf 12953575583) (lf 15101198496) (lf 3391797)) (node (lf 125905692565637) (lf 127007083520135) (lf 16712016041) (lf 3277151))) (node (node (node (lf 2751537159) (lf 123155772080156) (lf 2751537159) (lf 2751537159)) (lf 35737416622121) (lf 12396644407632502292496) (lf 16443547829)) (node (node (lf 86871553228934) (lf 1597494) (lf 86871553228934) (lf 86871553228934)) (lf 12550824091) (lf 1117015867454570708) (lf 3416479)) (node (node (lf 2214846493) (lf 138552827412566) (lf 2214846493) (lf 2214846493)) (lf 12953460897) (lf 9003074085041039229124) (lf 3350935)) (node (lf 127005338427527) (lf 12101532530700077023240) (lf 13429788191944845393964) (lf 3408231))) (node (node (node (lf 756683911430455428) (lf 125354929586206) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953460909) (lf 1728595) (lf 8389615707)) (node (node (lf 120407194837147) (lf 123158187999296) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 68725718605853) (lf 3473689)) (node (node (lf 106113677910173) (lf 16643981419) (lf 106113677910173) (lf 106113677910173)) (lf 55530236715013) (lf 131407143297191) (lf 3375433)) (node (lf 11879653541) (lf 647235) (lf 1958063) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 5167947789) (lf 811091)) (node (node (lf 26939175837705) (lf 11274838056) (lf 26939175837705) (lf 26939175837705)) (lf 169328347856932) (lf 972894631594852500) (lf 139105000128748)) (node (node (lf 103914386186381) (lf 1925187) (lf 103914386186381) (lf 103914386186381)) (lf 9298023808193998979228) (lf 6510338141) (lf 3457321)) (node (lf 55528894341157) (lf 56630687899719) (lf 128108608659625) (lf 3473749))) (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (lf 4228243471) (lf 14027448519) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12886376616) (lf 1108003719927611542) (lf 211114555015232)) (node (node (lf 10551960982613844549646) (lf 123159530176596) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1581121) (lf 6913040483) (lf 3522869)) (node (lf 1368103) (lf 7896134315035445444742) (lf 893035) (lf 3408225))) (node (node (node (lf 4899020805) (lf 138548935098396) (lf 4899020805) (lf 4899020805)) (lf 11215908654132681343016) (lf 15101206735) (lf 16712130775)) (node (node (lf 18790744072) (lf 15033172022) (lf 18790744072) (lf 18790744072)) (lf 35738222026805) (lf 6376104027) (lf 3383707)) (node (node (lf 6509830175) (lf 15772418144) (lf 6509830175) (lf 6509830175)) (lf 581699) (lf 9003074083391570215076) (lf 3473729)) (node (lf 1384489) (lf 119311039013063) (lf 16980484301) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 11879653521) (lf 6107619411) (lf 2072827)) (node (node (lf 120407194820755) (lf 15772155968) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 68725987057741) (lf 3277083)) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3539273)) (node (lf 8560081976655523119240) (lf 1695949) (lf 16040960233) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 15906513101) (lf 2023669)) (node (node (lf 97317584773257) (lf 117659019165736) (lf 97317584773257) (lf 97317584773257)) (lf 12685058197) (lf 1098997070629994644) (lf 1139548161054703804)) (node (node (lf 6936696433977169445004) (lf 16912449603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356211743) (lf 6510321745) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 136904835915977) (lf 3408215))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 16040714383) (lf 16980582645)) (node (node (lf 99516339626117) (lf 125356405981236) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 123709622509769) (lf 3162371)) (node (node (lf 105014166282391) (lf 136353669906516) (lf 105014166282391) (lf 105014166282391)) (lf 4362592289) (lf 55531981545509) (lf 3506487)) (node (lf 56628540153895) (lf 1646665) (lf 1941739) (lf 3539297))) (node (node (node (lf 4899282953) (lf 10603642910) (lf 4899282953) (lf 4899282953)) (lf 11879702697) (lf 15101206733) (lf 2039929)) (node (node (lf 18790744072) (lf 1925174) (lf 18790744072) (lf 18790744072)) (lf 35738221977645) (lf 104576584825608357357961242) (lf 3178765)) (node (node (lf 4362346525) (lf 15301697636) (lf 4362346525) (lf 4362346525)) (lf 1630403) (lf 57731273252903) (lf 3178821)) (node (lf 26940786647049) (lf 119311039013001) (lf 130307497500845) (lf 3162479))) (node (node (node (lf 918828891648401540) (lf 13422362659) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 14698586323) (lf 2056379)) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 68725718556701) (lf 3440925)) (node (lf 123708011454609) (lf 125908377215173) (lf 57731273498697) (lf 3260747)) (node (lf 1532077) (lf 1695939) (lf 16040730801) (lf 3162491))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129233ac5bd0ce9 0xcb4103497988e2 0x201c3e143298652 0x1b5c3ce84a892f7) (w 0x25fe06e897d8dd2 0x188434e49818a16 0x142c254469d8d42 0x260e13e82948d43)) (q (w 0x1e724c2c65b0959 0x26263b78987901a 0x262e2b486190551 0x1b4436987d30e7e) (w 0x6fc25487a10f46 0x1ce2369c3970b0e 0x263e374898d901a 0x9f406c8991854e))) (q (q (w 0x265640388049327 0x154e2a986230ab1 0x1024040808b0145 0x18b431986a28117) (w 0x1744016838c8147 0x19e434b84950932 0x1ba22acc47f0c92 0x26662528997930e)) (q (w 0x125a4cdc61b0949 0x126224bc49f0c4a 0x127e32486970c66 0x1a5a4cec27d054d) (w 0x2686324899f8cee 0x12c24d1c4710919 0x18b425a49a58cb6 0x57c06a44af895e)))) (q (q (q (w 0x3141c0849a934f 0x26ae17082949353 0x18fc4cf49ad8c36 0x23242e888be935f) (w 0x25042e889389363 0x191432589769367 0x26de3148696936b 0xc9e193832b040d)) (q (w 0x22e2195c5370ac5 0x26e646388b70992 0x23e447484c911d5 0x1bf640386fc9377) (w 0x1e424dec6770d35 0x23e24dfc79d101a 0x27064ac887302ee 0x1bfe39887f70dfd))) (q (q (w 0x92a4e1c8070ea5 0x17444d049c58bde 0x271e44e88ad1146 0x14a24e4c8030ef5) (w 0xc0c4de49cb88ca 0x273e32589bc939b 0x26fc24749d18606 0x1b5c3f4861c93a7)) (q (w 0x275631f866a8fd3 0x1a6a4ebc6430cd5 0x81a4ecc677061a 0x1fdc39849db8666) (w 0x277619786a68e63 0x277e3e987e70f41 0x1a924f0c98d0e59 0x201c3c949e38bce))))) (q (q (q (q (w 0x279e2e8854e93cb 0x1eea4f4c3ab0ae9 0x1cbc14b47bb8f7a 0x1fdc3ca49eb8d9e) (w 0x27b633b86988f2b 0x12d632d83ad0969 0x1bd24f7c57d12a1 0x99c10346f59006)) (q (w 0x27ce2eb89a093e3 0x8ce11b82330549 0xa9211bc37b092d 0x1194299437b8e72) (w 0x27de13e829693eb 0x27e6322863f1191 0x24fa4fdc5d10d39 0x22e24fec63f0c92))) (q (q (w 0x1e024ffc64b0c92 0x7ec1fa87230f62 0x17042f782069403 0x1a6430482f7060e) (w 0x28161d680129407 0x1a6a503c5ef0c11 0xc0c34d4a098c92 0xb5434d4a0b8c96)) (q (w 0x7ec3668724941b 0x1cbc40387f28e4b 0x284623e8498941f 0x1a6a0a4c32f0291) (w 0x1262509c30f0c96 0x10741f44a158c92 0x201c3974a1787ce 0x247648e80129433)))) (q (q (q (w 0x1cd250dc5d70d39 0x287e3cc8a1d8f7a 0x9f4510c48f052e 0x1f1c3f387969447) (w 0x289e2a4848f144b 0x2752514c6771425 0x1ef43cc49d58ca6 0x28161af8a048f33)) (q (w 0x1fd2515c5c70d39 0x27943f947f58fee 0x1f32517c48f145b 0x19e42724a31901a) (w 0x28d630d848e9467 0x26f2391c72303f5 0x3c42724a378c92 0x1f342b14487890e))) (q (q (w 0x9ac3074a398dae 0x52251ec5d91477 0x18a434d414982ee 0x290631086a6947f) (w 0x1cbc15386cf0e75 0x29164fb827d1487 0x2022432c8650025 0x1fdc40447318e62)) (q (w 0x20164e18804948f 0x270e39788070e29 0x18f2524c37f0aa9 0x186c14a46818d02) (w 0x2936264866a9497 0x27261fa89c90fc1 0x1a8a527c6550cd5 0x1fbc3624a518cee)))))) (q (q (q (q (q (w 0x2956002871f14a7 0xc3617d830d040d 0xfd40028a530ef9 0x295e3f7877c94a7) (w 0x29663c988070ee1 0xa9252dc0ef09c9 0xc441034a5d84fa 0x64c2a4431185fa)) (q (w 0x1b2e36686ca94bf 0x1f0c24586170a89 0x81a366c6cf0f26 0x1ef43d147c38436) (w 0x18f2531c73f14c3 0x110c3064a658cf2 0x23c41b588e894cf 0x29ae35988ca94d3))) (q (q (w 0xd42536c5d30a9d 0x176c2044a6f85aa 0xd7c3068609086e 0x74410381ed14e3) (w 0x171433e867f0482 0x12c32a86a30d56 0x181a2b6c56f0ada 0x19aa10cc60d0432)) (q (w 0x17822b7c643097a 0x23aa539c6070432 0x19fc1034a758d66 0x29e653182a894ef) (w 0x183253dc4370c19 0x1ef43ba4a7d849a 0x1bce36a86f28eeb 0xdac2454a7f81be)))) (q (q (q (w 0x1e563ca88089503 0x1b1636386c50009 0x153a1bdc6d706f5 0x186c24646c78c82) (w 0x110c3034809852e 0x2a1652c83cc9507 0x1824306841f0bc1 0x2a262c683cc950f)) (q (w 0x3720a2c0ed0289 0x120c3404a8b80b2 0x2a2602f8a888d03 0x2a3645b836b117d) (w 0x2a3e46c836b11a1 0x1d0238cc6d50e31 0x72c10347418daa 0x2a4e07681229523))) (q (q (w 0x27dc36ac6d50e6d 0x7ea54ac79b0e6f 0xa2c31e4a5594aa 0x1c7c0fd428b8cfe) (w 0x2a5e30c82a48e3f 0xf3254cc3190d59 0x1df41fa4a9b80be 0xbce17982068efb)) (q (w 0xbe618582f9040d 0x183411e81ed03a1 0x1b4437780de953b 0x19f452d46d18ee6) (w 0x1b3c3c98492953f 0x2a8e17089829543 0x1542552c67d0d45 0x201c3754aa78ba2))))) (q (q (q (q (w 0x25ec3b8472f8e5e 0x2aae51a82969553 0x1dca556c97b0e29 0x2abe37787738fce) (w 0x892059c0b30519 0x1d40934ab180ee 0x17c02d88189567 0x2ade2ee8550956b)) (q (w 0x2ae60b581611085 0x1baa55dc98f01b9 0x2afe2478abd93ca 0x1afe36086bf0009) (w 0x19044fc819312c9 0x1b3c3c9848c8d83 0x1e4e0b580d88d9f 0x1c5a560c9870e59))) (q (q (w 0x2b0e37787178fce 0x364562c997094d 0x129a564c471158f 0x1b5414b4a7994f2) (w 0x29de2e28a769597 0x1234566cabd01b1 0x2b4655e848c959f 0x1bb24c0c1571301)) (q (w 0xc7c15546ed8fee 0x2b562388ace95a7 0xa5a56bc6770d49 0x2b6e06f8ad98e5e) (w 0xaa256ec27d0551 0x2b862538adf8c36 0x372571c3890aa9 0x16340f14ae580be)))) (q (q (q (w 0x1ce41544ae78326 0x1dc05246d78dae 0x1bc450e82948e73 0x2ba61c48496943b) (w 0x2bae433805f10b5 0x1ab2576c05f15cd 0x20343b74aef8662 0x2bce406871295e3)) (q (w 0x18f257ac47d0961 0x2bba57bc2d1059e 0xbb44214aef8cfe 0x298e53184a695f3) (w 0xbfc17942ad855a 0xc540ff831685e7 0xc5e4f08294862b 0x2b224f0c98f01b1))) (q (q (w 0x1c640f04afb82be 0x2bfe23e849a95fb 0xa5c580c6190a8d 0x183420f86089607) (w 0x2aee55d82aa960b 0x158a583c05f03c9 0x2c2e2538b098c2e 0x29a586c4ff1345)) (q (w 0x13fc2464b0f811a 0x164c29c85749623 0x17d41034b138caa 0x296652c83d0962b) (w 0x12b23e2ca470f89 0x26fc2464a478906 0x1644124b1792f2 0x25d41794b1980be))))))) (q (q (q (q (q (q (w 0x1e442464b1b8606 0x25e43ce84ff101a 0x20fc32188b908e2 0xbd418282068f3b) (w 0x35e56880d685eb 0xf32568ca69091d 0x185c2b44b1d9552 0x2c864c483cc963f)) (q (w 0x2c8e4d189bf094d 0x15a2592c471072e 0x1e8c30c87bd0faa 0x14ca156c4a7055a) (w 0x1e5434a47a388b6 0x1a543e285468f2b 0x1f223e2c5cb031e 0x28942a24b278f7a))) (q (q (w 0x2ca62d088d8944b 0x1f123e9c7e70fa5 0x2bcc3e642ef85de 0x2bce2d689228f8b) (w 0x1242595c3910af1 0x1f9c3e34491943e 0x6dc1c885748f8f 0x2c7e58f84a6965b)) (q (w 0xb4a597c3910ad1 0x12e457a42d381da 0x163c2c2892a9663 0x2cd602381d09667) (w 0x174434c4b378482 0x24ec23889469673 0x2cf602085749677 0x15e459fc6310d49)))) (q (q (q (w 0x179c3514b418cb2 0x168c232860c9687 0x1b2e3658004968b 0xf425a3c1bf12d5) (w 0x21c0534b4980ba 0x2d362f186a49697 0x1d6a5a7c5370ac9 0x11ac054475b8eba)) (q (w 0x2d4e013812696a3 0xe5c5aac5370ad1 0x2d6653b86a496af 0x342593cb270de1) (w 0xf32068c0d3001a 0x1f42069c7cd15e2 0xbdc10347cd8fee 0x14e42b847d1860e))) (q (q (w 0x2bc62388b168fef 0x29da383c75d0e0d 0x2c5e35586a70bde 0x2d6e4b682e710a5) (w 0x2d7649982e71091 0xddc1fa8a570ec1 0x276e4ed8b1694af 0x2d7e32c85e715de)) (q (w 0x1a5c5b0c6310aad 0x81c19886a696c7 0x18a43554b6594ee 0xdac4b246a98d52) (w 0xd7c1de46ab9266 0xee61af83b8877b 0xeda29dc3630a75 0xd741c743b786be))))) (q (q (q (q (w 0xe2e1ae838a871f 0xeea1c6c35d0719 0x16fc2f043bb86be 0x15be32b856e8bc3) (w 0x2ca360c63f0d81 0x16dc2e740b3859e 0x17362db85cc859f 0x7220e3c185038d)) (q (w 0xd541bc41c9830a 0xdde1aa837686f3 0xe821d1c3570745 0x60c0ce43a186ae) (w 0x173e2dc85e4833b 0x67a1bac35506e9 0x60c0d0419f8306 0x179632589d88343))) (q (q (w 0x292225ac0cd0969 0x191c55b49d98c9a 0x2ade3268ae29493 0x2d8a571c57f16ad) (w 0x8045384b578c8e 0x156620285588403 0x22a3cec6450f39 0x1b24002408b801e)) (q (w 0x1636180048d93 0x2aa361c6e30155 0x1b9c05546e38dca 0x1b9638d81fa8157) (w 0x7ea373c71d03f5 0x1c9c11d41fb8e42 0x1c6e3bc83f48477 0xfd238ec77b07e9)))) (q (q (q (w 0x1e041fa47218efe 0xfd63c183f48e4f 0x106a3bcc7850835 0x1e9c26f441b8f0e) (w 0x1dee3f5861c89bf 0x19d230ec7ed0c39 0x203438146758ffe 0x1b0e40686c28e07)) (q (w 0x137a371c8070dc5 0x201c3bd44df900e 0x1b863f386e08ef7 0x1bc23bcc7e70ef1) (w 0x1ef438246f18f7a 0x2ae3de80aa8e0b 0x1d1a380c75d0e01 0x20043ef47479002))) (q (q (w 0x1b9640086e48ebb 0x19d238dc8010e35 0x200c3ed46759002 0x1640180048eff) (w 0x1c72373c8030dcd 0x1fbc36d471d9006 0x1c2e3f7870a8db7 0x1da23b0c7ef0ec1)) (q (w 0x1f8c3c647698fde 0x7ee3f181fa8f03 0x1be2390c7e30e41 0x1ec43b146f98f62) (w 0x1dae3d8876a8ec7 0x1b223c1c7b10f1d 0x1ec439346c98f62 0x1d363a7874c8e4f)))))) (q (q (q (q (q (w 0x1b7237dc74f0df5 0xffc00946dd8e9e 0xd861b0801287ff 0x4a1aec35d0025) (w 0xd4c009474f9232 0xd7e1af801286a7 0x4a1b1c3630025 0x101400943f987f2)) (q (w 0x1e1644c8012880b 0x4a3c3c90f0025 0x240c009478d91fe 0x1e9e47380128f1f) (w 0x4a3d8c9210025 0x233c00947bd920e 0x1f7e48980128fb7 0x4a3f1c90b0025))) (q (q (w 0x208c00947e7916a 0x4e42380128fd7 0x1022008c0110811 0x3c204400b8016) (w 0x10261fd8558801f 0x22a2acc79d13f1 0x64c581408b800e 0x152e0c9854a8f3b)) (q (w 0x125c240838106c1 0x215a3f6c6490932 0x24a23f7c2e105c6 0xfaa3ffc58f0b16) (w 0x200623285a306fe 0x2c00780111239 0xc7c153480392e2 0x20363a082a6900f)))) (q (q (q (w 0x208e2e9845f0c0d 0xa52423c2210d35 0x28bc3304899941e 0x11942d883e8916b) (w 0x83c20a8a00919f 0x239e2a385490b6e 0x23fe45b83971181 0x240e2ce85e70c11)) (q (w 0x294435382470669 0xe6436249078cee 0x242e25284a908f2 0x243e288850f0e4d) (w 0x244e46c858911a1 0x246649c85891245 0x2342490c4570a51 0x22fa517c867063e))) (q (q (w 0x24ca538c8b70b12 0x2672581c9650b12 0xc7c18bc27d062e 0x17540e58a7696c7) (w 0x179c48186a50ae6 0x2d9e2d285390cb2 0x294a5b4c75f06e9 0xf425b5c47508e6)) (q (w 0x2af42494b6d8da2 0x13d45b8c0df16df 0x279451a829496e7 0x70452a4b759432) (w 0x19dc3534b778376 0x9b4130820696f3 0x2dee0df8b4e84db 0x1a8a5bec28705a5))))) (q (q (q (q (w 0x120c52d4b7f8bc6 0x2da5c0c67914b7 0x3ac14484850196 0x9b441a40b78172) (w 0xa141534b8392e2 0x2e1e273848a970b 0x27b25c4c65b16f1 0xd6c48685450b8e)) (q (w 0xcbc42f4b8b86aa 0x2e3e30d82a6971b 0x1ba44f2898d091a 0x1a6a5c8c0d90dd6) (w 0x21c1ae4b938cf6 0x2e5e1978b88972b 0x2e6640f816d1085 0x1084151802f0719))) (q (q (w 0x126424e86350976 0x192c061869b0d3a 0x6fc2b44b9b88fa 0x2f40628352973b) (w 0xe961d28984973f 0x1e9a5d0c0c50931 0x2e8e005800f0022 0x2e960c281870551)) (q (w 0x2e9e02f836b07a1 0x2a25d4c1bd0551 0x2d2a03ac07500d2 0xcbc1a84b4b80ca) (w 0x2eb603b80a09757 0x3725d7c1611081 0x151c4434bb1809e 0x1c1e38381349767)))) (q (q (q (w 0xafc19281fb0e95 0x2ed618c83508e97 0x127421180290719 0x2ede32880c3024e) (w 0x30c5dcc4bb0931 0x194442188e91777 0x2d2c48e4bbd88fa 0x19444d44bbf80ea)) (q (w 0x32c066891c9353 0xd641aa848a9783 0x1d45a587b09787 0x21d441b80b708d2) (w 0x17644f64bc590ae 0x17641948b88978f 0x17641944bc993da 0x55c0b48bc49797))) (q (q (w 0x2eaa5e2c14d02c2 0x1dfc3954bcd82de 0x83c2088259059e 0x1c6c3ec82ce979f) (w 0x2e6c4344bd18b6e 0xc9c1a84bd38606 0x1b943944bd58bb2 0x1c6c3c44bd784b2)) (q (w 0x19741d584ac97b3 0x2f7610782ce97b7 0x236c32e85e714a1 0x3740ed82a897bf) (w 0x37a5f0c6f30e82 0xd545444be380aa 0x16ec2a34be586ae 0x2fa630c856897cf)))))))) (q (q (q (q (q (q (q (w 0xc045f5cbab10bd 0x8ac11482aa97db 0x6140c181e297df 0x2fce0b98baa97e3) (w 0x37a5efcbdf11c5 0x3625fac54703be 0x2fe63fd8bf78de2 0x8a45a74bfb8cc2)) (q (w 0x1f1c3fc4229845e 0x14dc3308547169f 0x124c1b88b6a97fb 0x2f225ffcbc3091a) (w 0x158a5e4c64b0606 0xc0442b4435886a 0x14745fd4c018606 0x301653f87fc9807))) (q (q (w 0x302602c8c078cc2 0x1982605c7f30cc1 0x2eba606c6f10ff6 0x2fd25d7c14d17da) (w 0x1eec1148525179e 0x1fec379897b1462 0x19843fe87f30fe2 0x232c5d78bdf0a6e)) (q (w 0x232c5d78c09049a 0x2f4c41c4baf849a 0x30041a8832f10ea 0x12340ed8ade97a7) (w 0x28a455c41db81b6 0x5840a68bd311f6 0x1bcc3a0824d03b6 0x18645e7854683b7)))) (q (q (q (w 0x3745f08bef03be 0x27940ed86f30e82 0x19843fe87f312f6 0x2f2a0efc6b50d5e) (w 0x179c3064adf8b7e 0x2f4e29b8544979f 0x76c2928a8b03bd 0x1fec37989e50f76)) (q (w 0x2ebc33087fd0fe6 0x78a0edc6af0d6a 0x8b409b41df80be 0x1bcc06c41378456) (w 0x2ebe0ab8bfa845b 0x19825e5cbcb15ad 0x1fe433047f58fea 0x2f860f18bdf8e2e))) (q (q (w 0x76e6018baf03b5 0x1a725dcc47d1771 0x18d434d4bd597aa 0xa0c1544bed8546) (w 0x14840ed4bf597ae 0x2ef65de88ea83b7 0x2fb220cc4190a89 0x179c3544bed8c96)) (q (w 0x303e32889409807 0x2fea5dcc6511771 0xeac2b841db83b6 0xf3a608c5e70b36) (w 0x16dc5f34c1380be 0x194423e8bba97cf 0x3056017835c9777 0x219c4348bbb1071))))) (q (q (q (q (w 0x234c5dc88d09777 0x305e22583d09773 0x2c008800f0f0d 0x17641948b789833) (w 0x1abc5e489649837 0x1ad44788bc992c2 0x1540f341db83b6 0x30c5dc4c1d832a)) (q (w 0x303a5dcc84111a6 0x3143d84c0f8c96 0x210c1878b9a983f 0x79a5cdc8fb11d6) (w 0x1fea610c0df1586 0x5e45db4c238eea 0x11f424c84bb104a 0x179c2bb4c258602))) (q (q (w 0x21c3c74c278cb6 0x30c6124c29816e 0x30ae5ef81e6984b 0x29a616c263040d) (w 0x11a413c80751852 0x30944138c299246 0x29c05e8b94985f 0x11f44d48499092a)) (q (w 0x212c25d846904f2 0x2e566178849102a 0x19444138c291095 0x17c5dd8b95972a) (w 0x1a43c74c29809a 0x2dc413892300ca 0x2f40094c25984a 0x1a4032847d0932)))) (q (q (q (w 0x212440a884b0976 0x166c4f44c25984a 0x188c32889231276 0x2ee40df8c250c3e) (w 0x27a60db8bbb172a 0x2e5623e80c30939 0x2094433827917a9 0x2f125dcc933125e)) (q (w 0x2eee0b4883704f2 0x2e6a290c52117f5 0x23dc5d14b9b8d5e 0x2f162f78a509747) (w 0x1b325eac05f180d 0xc32208c40d0822 0x1abc47d4c25978a 0x277443a4c2f8d6a))) (q (q (w 0x30ce1b58b709863 0x30a44f48bdf03c9 0x5ac5cd49e9977a 0x9e440e4b9b82c2) (w 0x2f7e23e8bb6977b 0x30044de894110ae 0xefc5cd86af181e 0x5840a681db13d2)) (q (w 0x2fec0b4815702d6 0x2e6e0eb82bc93d3 0x1044222803914a5 0x2e9c1e6847308ea) (w 0x27943ba81e50916 0x1ff43f987fb0e32 0x2eea208c36b00be 0x1abc6008bb9139e)))))) (q (q (q (q (q (w 0x5a40ab8161029a 0x16dc2084a539736 0x1fcc4f286cd1786 0x60c0ca866106d6) (w 0x27a4529805f1856 0x76e29081db17f6 0x10462db85bb0a89 0x1fe22dbc5ed14a1)) (q (w 0x116405246cd8fa6 0xec422047f9811e 0x27a604784590bd2 0x76c529c6b511e1) (w 0x2c5c13783509773 0x8925ddc32f02de 0x1df2614c0770bb2 0x2ee21d1c3a30ed2))) (q (q (w 0xfa20edc1db1792 0x162c5294bb98886 0x76c2c58bc903b6 0x294e61289ce83b7) (w 0x2f2612782510e45 0x30960ed86b511d9 0x44005800f0f79 0x27444a74c2b9296)) (q (w 0x76e0ed8c250d5e 0x15c2612c16d177d 0xeac2f384b70c6e 0x2cdc59f4c358b36) (w 0x179c6138c350ae2 0x261259fc3ab0cba 0x12da61ac3ad08fa 0x2a142454c3788fa)))) (q (q (q (w 0x12c4257846f0722 0x24c449f84d306d6 0x30e6239848a950b 0x2cdc1558579168d) (w 0x1a8c35486310632 0x2dec4b54b3783ae 0x1f842e78b370bce 0xda41c8871d096e)) (q (w 0x1dcc5f783d1079e 0x1ba4377898d1462 0x25bc283850d01ba 0x196c02f858d1236) (w 0x2d1e53f87d6966f 0x179c4b58bef96f6 0x21cc19786a90bc6 0x163423e851b166e))) (q (q (w 0x2384498805f12c6 0x3745578ba6966f 0x163459b893f0a36 0x2abe498805f12c6) (w 0xe8a59bc329162d 0xf3c0df81bd06d2 0x1c5c3b981e507a2 0x141c28680dd0dde)) (q (w 0x7921d1c05f0b1a 0x6fc5bd85078f8a 0x14362f185e712d6 0xcbc439851b0745) (w 0x25bc557850d0d52 0x17c4b1858d1236 0x2e6c4a688e11262 0x1dcc1e843a383b6))))) (q (q (q (q (w 0x146e06e844b0dde 0x2edc1b28179106a 0x194423e8301172a 0x13cc27c893f10aa) (w 0x184434a4aaf9262 0x83c105820d0a8e 0x1c72308c99512f6 0xc84395813501ca)) (q (w 0x111c3088bd704b2 0x4dc292844b088a 0x1ba437687030f72 0x1492072c0dd0dd6) (w 0x2dec22587d50f76 0xd444b58173106a 0x1aa417f85e30bce 0x394439832f166e))) (q (q (w 0x25bc446824d155e 0x163419b891b12e2 0x196c498805f12c6 0xca45ac40e591c2) (w 0x15e209bc26f04c6 0x18c433e88030762 0x25c459b86a30bb6 0x110c4b5860b0cb6)) (q (w 0x79429281b7037e 0x1bbc37687170f72 0x196c2c6850d026e 0xcbc354425992e2) (w 0x2abc12c80dc8a1b 0x17c4b1858d01ca 0x2732072c8e11262 0xe8c0728977136a)))) (q (q (q (w 0x3965cd81db129a 0x11f4180816f176d 0x13cc27c893f10aa 0xe8e1b783cc84b3) (w 0x6fc2a48aad03c5 0x2b9449846118a6e 0x1cae2ec869c8ddb 0x2cfa3dcc1bf03c5)) (q (w 0xd2405447bb8b36 0x178c354860b0446 0x265639e87d316f6 0x273613c817306a1) (w 0x16045bd84330ad1 0x2952219c1bf0a6e 0xaac14182850646 0x11a44ca8a558552))) (q (q (w 0x1540278059106a 0x246c4b7888d009a 0x6fc2c0826f0412 0x2aea4cac971166e) (w 0x178c3548aad8632 0x265453f87d716f6 0x25ac0df85810cb6 0x2fba4cac1d70f76)) (q (w 0x1aa441a85e300b2 0x2654439832f17e6 0x25ac17f826f0b02 0x25c40eb87bb166e) (w 0x179c58247bb8cb6 0x83c2a349958b36 0x25ec52a818f03c2 0x1f5c3e787410e32))))))) (q (q (q (q (q (q (w 0x179c09b899494ab 0x258c3dd88e0932b 0x3945cd81db129a 0x12ec23e8bda81cb) (w 0x15c412182068f77 0x1764318867b0aea 0x149253fc69d0d36 0xeac1f44aaf8886)) (q (w 0x11744014b3f8b36 0xc045ef4b5988aa 0x2f0405f8ab2972b 0x258c28a8259150a) (w 0x286c4014a858602 0x27a454289771702 0x27a65ca83010cba 0x1e442578a31165d))) (q (q (w 0xa8c05f84931782 0x964542861f0c5e 0xdac28a84d30602 0x258c29b8931127e) (w 0xd44614832684b3 0x18440c5825912ee 0x25c44f4896b037e 0xdac2c682790602)) (q (w 0x258c4988b95127e 0x2efa12cc93100be 0x2dc13c825908d2 0x23e443988e1106a) (w 0x5ac0ab816910aa 0x2534072814d02c2 0x2f424c40b783b6 0x76e33d869881cb)))) (q (q (q (w 0x14dc0df8a5516f5 0x178c2f3892b0b02 0x23f4496887f14a2 0x75c57586b31266) (w 0x17c468804f00aa 0x29441238b6484b3 0x24cc4f4c5e51712 0x2dc32b82590d66)) (q (w 0x23a402f892f1252 0x1acc499425980be 0x2a16359894094ab 0x15da559cb2701bd) (w 0xcf40f24aeb8bd6 0x1a6219ec6ef0e2e 0x2cbe103830d0bb2 0x2e562568049019d))) (q (q (w 0x12f40728bbf8962 0x2f6e32b864508fa 0x237c3598a5311c5 0xf325efc0b70cae) (w 0x3143b9849b06ca 0xe4406e835f0dde 0x39425884ad019a 0x195c322847d097a)) (q (w 0x2f7e5ef88ca97df 0xe3260ac00f1829 0x2fbc4954c298016 0x1aa418c82ab037e) (w 0x15ec2cc83b90bda 0x2f6c06684ad0ade 0x12c406e86e9131a 0x30ee23e8657097a))))) (q (q (q (q (w 0x179c35186310ae5 0x6fc49d8c3d8b32 0x1ba44c682ab036e 0x15c261fc31f01ba) (w 0x179c2b686a30c62 0x1f5a61ec599187a 0xccc58b4c418e82 0x311618582f91887)) (q (w 0x21a449e89e91509 0x2dc61d8657187e 0x16345f78bda9877 0x30ec47888e911d6) (w 0x2f6e5ef8259016e 0x2aec18c8b8914a9 0x195c61e892b037e 0x30ee4f2848e97df))) (q (q (w 0x111c3938473170d 0x7945d38bc9088a 0x1bbc4f287170ee6 0x37c1b5858d0dd6) (w 0x2acc20844478636 0x184461e8888970f 0x178c2b34c3f8306 0x30f43548a311222)) (q (w 0xd5c1ad8be50ede 0xc645c38c3f088e 0x111e1b5858d0cae 0x2aea1bdc37b0e25) (w 0x25a45294447888e 0x1acc32b8c3d12da 0x111e5f78447037e 0x1acc4b28aad1711)))) (q (q (q (w 0x6fc61e895c8acf 0x2dc32b84470ace 0x23ec2798b70888f 0x23ca2b3caad1712) (w 0x29a42b381bf187a 0x2dc32b8bdb088e 0x126212ccbdf04b2 0x2aea223c47d097a)) (q (w 0x1c5c0f14567863e 0x2f6e1878a1a970f 0x14dc0df85070ad1 0x2b0c06e45078b02) (w 0x9bc6164ac383ca 0x17042e286a297bf 0x30b636b86e897df 0x96261fc5e50651))) (q (q (w 0x1aa212cc0b70562 0x13cc4714c478bea 0x191406184469893 0x2fd2625c2b11572) (w 0x28c40f28b7b045e 0x1ddc3b787410e32 0x6fc0c78523174e 0x16340b4816b0c22)) (q (w 0x23cc465805f06d6 0x23d443e8657187a 0x25ec2a2452382d6 0x23a429188ea97eb) (w 0xac4625816b11e2 0xd7a12cc0b704b2 0xe3c1f34523817a 0x90c0e84a17942e)))))) (q (q (q (q (q (w 0x14ea625c5750ae2 0x941f14c4d8b86 0xe3c1f143e987d2 0x314605e849a989f) (w 0x195c32285ad0cd5 0x2dc12c8c538986 0x3156242836084b3 0x1a9262bc5ed14e5)) (q (w 0x1acc4a74c598bde 0x23b44a58a5304b2 0x294e12c80b70ca6 0x29262dc7010219) (w 0x1a9262ec265011a 0x28262fc5ef0666 0x194c3354c61810e 0x1a6c14f849898c7))) (q (q (w 0x19ac314862d18cb 0x31a632284c918cf 0x2de05b82b114a5 0x10d2529c05b182d) (w 0x17242a24435872a 0x10841c6436986d2 0x31ae0ea81f6982f 0x1b24636c1c50551)) (q (w 0x10ac2b14c6f8e46 0x1f842e7442f885e 0xd541e488fc98e3 0x84c0ce4c7386ae) (w 0x304632d8c1098eb 0x159263bc3730925 0x15b42b94c798bc6 0x31ee329856d8ae2)))) (q (q (q (w 0x15ac63ec43b0771 0x31fe05881048ad7 0x294053801f0101 0x2062e88696803f) (w 0x180434b4c818c8e 0x321630986949907 0x321e32c85e7026d 0x32261cb836b0799)) (q (w 0x183a01fc03f1679 0x105c0884b3d8ba6 0x322e2e889ec882f 0x323644d85831149) (w 0x323e1cb8b7f0ac5 0xdde35f875f06ed 0x12723afc0770151 0x6b42a84c9188fe))) (q (q (w 0x14e42a84c938baa 0x325e1b58492992b 0x15b264cc3091379 0x15b632a85930a72) (w 0x15a264dc21317a1 0x11f424a4c9d93be 0x32863298b78993f 0x328e262837f0929)) (q (w 0x2c2a508c4b91421 0x183a585c9871462 0x28942474ca588ca 0x329e2298528944b) (w 0x1232654c4bf13e9 0x2082655c4d709b6 0x11ac1e58cad80b6 0x32be1aa83570886))))) (q (q (q (q (w 0x5340bd8cad01b9 0x32c64c687f0995b 0x1904659c5390c79 0x32de3218498996b) (w 0xa5465ccbf70e69 0xb8465ec15f1977 0x33c0778845197f 0x138425888cd04fa)) (q (w 0x14b44844cc18cae 0xb8c34d891e9987 0x1e6c36a898305aa 0x12f43338901091e) (w 0x3302662c35506b2 0x233466284b10162 0x330632b84e109c6 0x2424480805f16e5))) (q (q (w 0x130c26084bd11fa 0x211443184b1029e 0xd5424380f70162 0x3de32b84e109c6) (w 0x161c48685391221 0x1e5c3b983cd17ca 0x240431e805f091e 0x130c25e866711fa)) (q (w 0x195c1aa835906ae 0x3640b08cc2998b 0xd64247879b0de6 0xb424c4cc786aa) (w 0x332e3218cc9892a 0x3bc4228cc71202 0x331425880cf0272 0xad444b80f706a6)))) (q (q (q (w 0xa3c0598cc111ca 0x2ce32b84e109c6 0x14ec660c5a70cd5 0x14ee32286570756) (w 0x2434377877317c9 0xee402f8cb5134e 0x245c31e853b11fa 0x239432286570802)) (q (w 0x211415988970562 0x16042aa890c8a77 0x1cf43e985690af6 0xd6c1ab81bf0552) (w 0x17c5b98cc2934f 0x14ac4844cb586aa 0x269c1c183d3016e 0x32d447e83ab1222))) (q (q (w 0x14ec13d86390536 0x21140af8ba11202 0x12b4067813901de 0x138427188cd0962) (w 0x239432286570942 0x225c07b83530562 0x3de05988b30566 0x13cc06e8abd1785)) (q (w 0x2dcc4228a13123e 0x2424480805f02d6 0x130c26084bd11fa 0xacc472889701ee) (w 0xd5405988b30562 0x5845b940b389c6 0xa6e5b780d881ef 0x247a295c16109ea))))))))) (q (q (q (q (q (q (q (q (w 0x30f41dc453b8d66 0x2dce2798bc2934f 0x2e8616a89831165 0x32d642280ef10c5) (w 0x129c3d286f30f25 0xa9c18c86a69987 0x1e943a084e304fa 0x33161ab8359094e)) (q (w 0x32d60ab81611969 0xacc06e805f112d 0x129c3d286f3198f 0x32d447e835706b2) (w 0x32d64828cc51166 0x17c29784430795 0xacc6638897029a 0x14ba662c35506ae))) (q (q (w 0x123c4804cc78886 0x3640a6852d098e 0x1bcc4f28cb51212 0xd5c25387a50f3e) (w 0x32d6482835506b2 0x332a666c4cb1395 0x13d42494ccf8992 0x1264057835299a3)) (q (w 0x138432184c9199e 0x1a6c5098ba0999f 0x334448f88450c7e 0x2794667890116e6) (w 0x129c3d2879f0daa 0xd5c65a8ccd1212 0x2414271835506b2 0x24445ce88969743)))) (q (q (q (w 0xd5c2bd85990b5e 0x2dca65ac7d306b6 0x333e65a89010f2e 0x2e82669c6b311c9) (w 0x129a059c8cd0166 0x22ca5d0c35906ae 0xd642474cd58562 0x1e7c4f28cd786aa)) (q (w 0x2f0a66dcba119b3 0x336c4804bc389fe 0x2ce32980b299b7 0x1aa266eca1f0529) (w 0x33861968cdf8bde 0xd541ac8791091d 0x1ec32d8b3699c7 0x5f41a980bf024e))) (q (q (w 0x1ee48b80f10602 0xcbc431814f1721 0x13fc32d86a70632 0x3c4505891e81e3) (w 0x2414271807b108a 0x1ee67189871742 0x163c505c2af112d 0x129c4c387f10cc2)) (q (w 0x131425c88fd120a 0x24045cf86510932 0x13841ac835700f6 0x338e344829480f7) (w 0x1e943cf86d50ef6 0xd6c1ac8357094e 0x2c40674ce584fa 0x14b44d2817719cf))))) (q (q (q (q (w 0x1982674c4e10972 0x33b64c38ceb8fe2 0x22cc6748ce51209 0x2cc48d88cd00f6) (w 0x1fa4344898299cb 0x123c3cd87910daa 0xd541ac8ce51202 0x1ec459827d06b6)) (q (w 0x3396059891b119a 0x33a623284bf0a51 0x191c486858911fa 0x198416a89050d36) (w 0x261c3f989831742 0x1e6c3c889e50daa 0x33be1aa8359091e 0x1254057802d018d))) (q (q (w 0x2412678c4e10932 0x33c425c8cf3894e 0xc2414a872d130e 0x2404324869b05aa) (w 0xd5c672891f19de 0x22cc13e84e306b2 0x2cc48d88cd00f6 0x3041c0849680f7)) (q (w 0x33c616a829499cb 0x1a6c34e861f1835 0x1abc670891f0fa2 0x138c48b807b1212) (w 0x211203dc0b31236 0x30413e829505c2 0x2bc5cf83531166 0x24342c485449837)))) (q (q (q (w 0xd6c1aa85c70ba2 0x19845a7854499eb 0x1a8c32c89110afa 0x24341ad83550bde) (w 0x8842e385d1040e 0x245c34d8697058e 0x33e648f8cf789c6 0x33ba67dc46b0a5d)) (q (w 0x23f267ec8cd09c6 0x33f44594cff88ca 0x33e4324864b1202 0x246c48f86b51212) (w 0x1ac403d88e50166 0x2cc48d807b11ca 0x2ce32c89e280f7 0x19dc48b8cdf165d))) (q (q (w 0x17cc1d3857093c7 0x152267ec65919f3 0x19645a14d018b16 0x340e35a88e49687) (w 0x142c383c7070f49 0x1ad44844d059742 0x3426358891e9a0f 0xd641ab87070955)) (q (w 0x117c22b800a8957 0x15ca383c9170a5e 0x179c481855103d2 0x244432385390cb2) (w 0x163c2c1890d112e 0x33d4330857b0b12 0x1aa2685c7c70fe6 0x2c1a94d0d8bda)))))) (q (q (q (q (q (w 0x344622b8d0f8022 0x2ce2248c4910529 0x344e4868b398c8e 0x345616383010205) (w 0x162c3308b4f0a91 0x1abc48f4d17912e 0x346e61186609a33 0xd541ab858f0799)) (q (w 0xd540c98d009a3b 0x14e46254d0186b6 0x2444486865d0756 0x163c2c2858b11fa) (w 0x302a68fc8970af6 0x87c0d94d2192f6 0x349630f869a9a47 0x2e72693c0eb1089))) (q (q (w 0x3442694c35b06ae 0x153424e4d1188be 0x34b667684a69a57 0xa1c1448a130205) (w 0x192c03d82a30c6a 0xabc68b4d2f8606 0x345e1ad8355121a 0xdfc24d4d318316)) (q (w 0x34bc4fd8d309a67 0xca46234d2f8606 0x14e432e8af7040e 0x1fc45188d291222) (w 0x233448b8d1f0cc2 0x321c5e74af7912e 0x23f44888c4788ca 0x19842bd858f0b0a)))) (q (q (q (w 0x241425389870fe2 0x2d4357890915ee 0x6b40d48353112e 0x245c1ab864f0362) (w 0x345c697891f06b2 0x34a45054af78316 0x15f433087f11462 0x2f945054d17921a)) (q (w 0x162433087fb0eea 0x166c6234a0b921a 0x345c48886af1212 0x247c48b8a0b11fa) (w 0xd1466f82f29417 0x2f32623c9170546 0x40c0828bdf1a2a 0x193c62382870512))) (q (q (w 0x245c6978af71416 0x347a505c8cd00f6 0x129c3308905055e 0x1e444f289870fe6) (w 0x282c5cf8901091e 0x282e1aa835906ae 0xaea57bc2cd0d4d 0x24240bb8bab04ea)) (q (w 0x24425cfc65f0d5e 0x16242be88fd0f76 0x34564c384a6988f 0x23f448285891a59) (w 0x14b468bc4c50972 0xd5c357890902fa 0x33d447e4d1f86b2 0x34be3248c9899eb))))) (q (q (q (q (w 0x347e4868d1f123e 0x345e1ac83571a2d 0x25ec14a82d51715 0x19843fe87f30daa) (w 0x240c2f38bca9717 0x244444b8c870cb2 0x245c5c5857d0b16 0x2e2e324890d04fa)) (q (w 0x1a142a28c4719e5 0x1ccc4c387e90f8e 0x247c17682950e5a 0xd5c68f88451716) (w 0x9f41ad835506b2 0x243450588b3119a 0x175c1f48c4e8d0b 0x2e2e6528465097e))) (q (q (w 0x19d43a1852b05e1 0xeac5c589090ceb 0x247c47e891104ea 0x225c2bd85890afa) (w 0x65c1608689120a 0x260c5d08d010cc2 0x1fa43e387f313ee 0x1e5c4f286d5130e)) (q (w 0x2404247879b0f22 0xd541ac890d0d0a 0x9f419b83f106b6 0x1a1650588b3119a) (w 0xc243e88c5f0201 0x19dc32d8c8b058e 0x245c357891f0c8e 0x19dc18386988e87)))) (q (q (q (w 0x32a41dc4b8b8c8e 0x31fc0be80b5096e 0x17b42f38101020a 0x196c35386a3065e) (w 0x311e18c82a69797 0x322e0be8c4f86a2 0x9f46458b9f0201 0x1cb467888cd1166)) (q (w 0x19b43bd87e90e76 0x17545c5891f1796 0x196c59b81ff04de 0x9f41ad8359122e) (w 0x242450588b3119a 0x1d0e03d86850e86 0x260a5c5c5dd1715 0x338c48f8647141a))) (q (q (w 0x1e7c36a877b0cda 0x1d0c48284a70f4a 0x9f41ad835906ae 0x1a1450588b3119a) (w 0x1d0e163869a8d0b 0x282e05780c106a5 0x23925cfccaf19fd 0x26f25e5c6851a12)) (q (w 0x4060808c8b858e 0x3d4597833313c5 0x192c48b86770202 0x40640687a481eb) (w 0x3d2406c5831221 0x3d65e5807b1452 0x264a4f1cd2710c5 0x218c657c31f02aa))))))) (q (q (q (q (q (q (w 0x12e450a4ce381d6 0x123c4828901142b 0x1cd44c38799094e 0x211417082950e5a) (w 0xd541ac835719c6 0x242413e80b5015e 0x233407a88b30d6a 0x3d65e5868511ca)) (q (w 0x12741c48d171219 0x129c3d286d51836 0xd5c66484b9120a 0x2044864ce386b2) (w 0x127a67fc6491a2e 0x306c67f87ed19ea 0x1e943cf86d512f6 0x18cc23e8905094e))) (q (q (w 0xd641ab864919c6 0x175c34b47ed86a6 0x40c0b887069837 0x1c1e5c482cd020a) (w 0x2414671c9d3094d 0xd541ac83570e0e 0x233403d87ed1202 0xd4c5e5868511ca)) (q (w 0x1a144728d0701ea 0x18fc3a1810281eb 0x32d43cb46858cee 0xd6c1aa8a5e8e0f) (w 0x1fb657e87ca8e87 0xd6c1ac866d0fd1 0x260c16a869b15fb 0x123c3cd87910daa)))) (q (q (q (w 0x9f431f835506b2 0x32d631f89bc9797 0x317a67ac0f51236 0x345e3298d018cee) (w 0x33d41638311020a 0x3d448d89170d0a 0x274c5d0468580f6 0x1f2a68fc90519eb)) (q (w 0x34c614b8d278daa 0x34d632b84bd0961 0x278a69bc5ad18c5 0x4320adc15b02ca) (w 0x24020b2c2950dfe 0x1bfe1ab84c715f6 0x278e3f4872d0529 0x1cea69cc4c10961))) (q (q (w 0x1d044ce4d3b8ef6 0xd541ac84909a7b 0x34fe31f84468923 0x195c05880b50961) (w 0x350e5e588b29a83 0x316c3cd4d45861e 0x35144228cd109ea 0x12f4484890102b6)) (q (w 0x3841aa8d410982 0x2bec422415b85aa 0x1b544c188b3061e 0xb541ab8ba10f4a) (w 0x18fc37f849895f7 0x1bfc66189088dff 0x24041ac8357108a 0x341448446ff95f6))))) (q (q (q (q (w 0x126418f8155098e 0x240437f80eb10c6 0x3840ad890515f6 0x56e05a80af0c7e) (w 0xd641ab8161158d 0x18fc26384988dff 0x2e845ba879e95f7 0x1bfc4848afb1202)) (q (w 0x13d42484c5b86aa 0x124469f89008923 0x241432b8d391212 0x2114459827d18b6) (w 0x56c47283090606 0x2d40588cb505aa 0x246c4668685015e 0xbb40b240af81ea))) (q (q (w 0xac4472415b84fa 0x5840ad88b30d66 0x247c422890909f2 0x34a444b415b81c2) (w 0x2424057853a82cb 0x2f9415a88968923 0xd5c25387a10ee6 0x25ec3a1453b86b2)) (q (w 0x163454488b30ee2 0x14ec15a8897016e 0x23f4486835506ae 0x239424b83890702) (w 0x56c1a98a0b0922 0x233407a891b015e 0x194c35343819212 0x1dec18c866d0923)))) (q (q (q (w 0x1e7c1ad827d054e 0xd6425387a50e82 0x14ee66a890506ae 0x247c1c084bd19a6) (w 0x3d448d80af1212 0x14ec4724381919a 0x142c0ab84ab063e 0x126448484bd120a)) (q (w 0xe0405a80eb10c6 0x2334321815b1416 0x2bc07a891b01c2 0xe062c38d2882b7) (w 0x22cc336827d0fd1 0xe0444b82b30d46 0x23f448887911462 0x130c21d83b116e6))) (q (q (w 0xd6c1ac89a5096e 0x50468644ab8cae 0x246c25580b1019e 0x247c48488cd01ea) (w 0x12ae0ad8901015e 0x241425585ed0145 0x12dc26189a68957 0x195c05ac0b5134a)) (q (w 0x7fc1018b648a77 0x81a342c9170206 0x154c31881af18be 0xe1c2e985a10d8e) (w 0x245c4ed49a7922e 0x225c22e8a3a93b7 0x282e2bf858111fa 0x225c2f1826b1609)))))) (q (q (q (q (q (w 0xd6c1ab8d290ac6 0x592505c5db1416 0x276c505857b0b5e 0x30f448889a7121a) (w 0x28c432b868501da 0x247c4848b730f22 0x14ec1a9800b1202 0x15ec2b14165922e)) (q (w 0x244448685e31416 0xd5c61e89a70d52 0x195c4ed865706b6 0x14ec07686848a77) (w 0x2c40a083530016 0x241432b891702ca 0x24245b987911462 0x2bda0b2c901123e))) (q (q (w 0x14ee32b82d185a2 0x14ec0828c7f0169 0x12ac482865702ca 0x3d448d807b119a) (w 0x244203dc0af02b6 0x261c5d040b5987a 0x24240b2cb730f22 0x56c48080af123e)) (q (w 0x245c688407b80f6 0x19542cc866a815f 0x12ae2c98a4e82b7 0xd641ab84c119e5) (w 0x1a160be852e8a77 0x269e2658cc511f9 0x2c43538141019d 0x190c4808d1f134a)))) (q (q (q (w 0xd6433586210c4a 0x3d448d865306aa 0x241467a89008283 0xd541ac84c1098e) (w 0x111e321844693b7 0x1d0c505c1931a61 0x293e2d788969477 0x15ec2d0890d1476)) (q (w 0x22cc13e89db0282 0x3d448d807b119a 0x16b454488fc8283 0x244469487d50eea) (w 0xd5c15988970b32 0x129a57bc57b06aa 0x2f9262dc7d514c2 0x241447e84a71312))) (q (q (w 0xacc26084cb112e 0xd641ab8af70cd6 0x269a4c4c6450ca6 0x1e943d086f30ee6) (w 0x1914329866b0a76 0x244462d8d288a77 0x15ec2d48593112e 0x14ee1ac83570a76)) (q (w 0x13042d4c5a10cd5 0x2624486853b120a 0x1ec32981410c8a 0x1ee46680f51236) (w 0x218c07ac1750a61 0x1d044108ad308d6 0x6fc28387d704aa 0x24342bd83571a52))))) (q (q (q (q (w 0x141e2cc89108283 0x130402f85a10282 0x12b424181048283 0x14ee00683ad096a) (w 0x120c353832f0209 0x2efa4c4c2d10c66 0x23944c489a5019a 0xb4429d88fd0282)) (q (w 0x195c03d800d119a 0x12425841418982 0x1c1c5b94049895a 0x1c1e25e8cce8a77) (w 0x141a4d3c6570091 0xf343b78a311a52 0x240423e89a68a0f 0x50448487070a76))) (q (q (w 0x293c48f807b119a 0x130412c89088283 0x9f451d42598942 0x96648682591166) (w 0x14ee31f82c70d31 0x14ec081830f0d3d 0x22cc2e386330906 0x9643a185450092)) (q (w 0x341ad8355121a 0x225c31f857b0cae 0x34a43e7897b0b42 0x24442d7857b112e) (w 0x1ec46681410b32 0x14ee1598d428283 0x195c23e84bd0091 0x161c06983808d3f)))) (q (q (q (w 0x19ac26188fd00be 0xd5c31f853b112e 0x1a7c480865706aa 0x14ee171898281a7) (w 0xacc15a88b311ca 0xe0444b879b0daa 0x23f45b987911462 0x1c1e26084c31212)) (q (w 0x1243a1c6250cd5 0x34c48f87070cae 0x28ea069c69f1202 0x1c1e320890d0b02) (w 0x18fc4d3c6570cd5 0x1ec06988cc9477 0x286c1c540d38282 0x225c0e68c26949f))) (q (q (w 0x11c26184ae95ef 0x316e2f38570977f 0x23f42c6890d0a72 0x195c0e68897177e) (w 0x13043354c7f876a 0x31fc6134cb58cae 0x188c4d34c27876a 0x269c12c8af6934f)) (q (w 0x32d24d3c539076a 0x11c26084b30c4a 0x2bde32b83b50aea 0x1d0e32b87430965) (w 0x2dcc0c58aa7123d 0x1dc438c89e503c6 0x17c32083cd0eee 0x1d0c25e890104b2)))))))) (q (q (q (q (q (q (q (w 0x15d40db835506ae 0xe2c2aa42598cae 0x2bdc12c89088e87 0x7345df889711fa) (w 0x309c4d38575008e 0x5040698911076a 0x34e32b807b119a 0x14b20a0c0470965)) (q (w 0x195461e425982e2 0x190401f8a16934f 0xebc33586230c86 0xfe32a80070b3e) (w 0x26f257bccdb1209 0x179c63d4b73861e 0x15b62f3856c984f 0x31fe352863118f5))) (q (q (w 0x330e48484c719b5 0x1542633c63f18cd 0x175c1c64cc5853a 0x16c06e4ccf8ba2) (w 0x1dcc5cf852899a7 0xd5c25387a119ab 0x2414661890906b2 0x336e4e589089987)) (q (w 0x330a679ca611741 0x5944804cc381a6 0x33d6631864302cb 0x2752682c91f0b5a) (w 0x24146828d118b5a 0x129a682ccc301a6 0x3414264890119b2 0x34c482835906ae)))) (q (q (q (w 0xe0467987d499b3 0xad43c988e499e7 0x34165d087a50de6 0x336447e8cf3112e) (w 0x244446680d3120a 0x34ca069ccc3134e 0x138c0814cc38c9a 0xbb414a4cd98cf6)) (q (w 0x347e22a83ea99e7 0x1982694c5fb06a1 0x322c07e4d318b1e 0x1abc48f86491932) (w 0x2e2437f89049917 0x247c1978c99108a 0x1bfe00686af1916 0x1bfe37f86491a31))) (q (q (w 0xd542958c991089 0x247a645c6af123e 0x43264cc6af1932 0x13d43cd8701141a) (w 0x211466c8cd102c2 0x3407083551932 0x43648086af123e 0x15f447e8c111221)) (q (w 0x2e8433089050b12 0x1e444f289870fe6 0x188c323890d19ae 0x2404357891f021a) (w 0x246c03d8d030dfe 0x33fc294410d81a6 0x19dc5cf8cd71202 0x1e843b9879f13ca))))) (q (q (q (q (w 0x246c1ab8359094e 0x1bfe086890901a6 0x2e2264cccef1165 0x340818d03859a) (w 0x12430f8cf69a33 0x27a2270cd1909c2 0x33bc45989e98cb6 0x3f427084b91202)) (q (w 0x3448b8cd91a06 0x19dc5098c9889c3 0x241427084b91202 0x1ec069891b0dfe) (w 0x32660868909119a 0x336631486330091 0x1a6c67786491201 0x14b450981131166))) (q (q (w 0x24142708c9919b2 0x246c08689090dfe 0x1386466807b01a6 0x1bfe069891b1a12) (w 0x163c3308c231a39 0x326613e8cf29847 0x336a677c1770a59 0x5f42964cdb821a)) (q (w 0x17fe2ff835099ef 0x16c06e8cd50ddd 0x53c296817f1042 0x208643188fd108a) (w 0x2082431c65b05a1 0x239466d8cef19ee 0x208608689090dfe 0x24443b785831471)))) (q (q (q (w 0x14bc2f185e7173e 0x196c08284e30d46 0x23f41ad835710c6 0x14bc3b98b9e90c7) (w 0x218c48284a70f42 0x5f448d835906ae 0x28e6232852e90c7 0x2bda431c17d10c6)) (q (w 0x134257bc4bf098a 0x3c657b890101e2 0x1964406c80d0cc1 0x129c4c38b370fe2) (w 0x23f407884b9120a 0x3f427181ff15ee 0xd5c431884501fe 0x246c48f8359122e))) (q (q (w 0x1fc42f3880c81e3 0x129c4c3832f0d52 0xd641ab84b9120a 0x262402284b681ff) (w 0x1344066865b0292 0x246c07888fd01fe 0x3c40bb8a39001a 0x138437f88e51042)) (q (w 0x34069810d1212 0x33fa03dc8cd00f6 0x34e358891f0cee 0x1e5c4f28d0b123d) (w 0x34c480848f0d62 0x2bdc47e835506b2 0x3c666b890081a7 0x2f3a07fc2750c1d)))))) (q (q (q (q (q (w 0x160c44b891104ea 0x2e7c330857b0b1e 0x261c3b987f1021b 0x12e448284a70f42) (w 0x52647e835906ae 0x27943b987f30219 0x23f40a480f10f2e 0x34e06988e515ee)) (q (w 0xd82086c05f1845 0x8c1f184810082 0x20041bf8ca313b2 0x8e08688fd08ca) (w 0xd64086cabf01b1 0x19dc040414986aa 0x8c0a489008103 0xabc4724023829a))) (q (q (w 0x15442e8891f0d62 0x34c01188970352 0x3c05740238c9e 0x34c011852c815f) (w 0xd642c188b48047 0x272c47e414986aa 0x8c29c89110292 0x160c5fd414981a6)) (q (w 0x5244808ca311fa 0x14e4488852d029a 0x193c06980230c6e 0x23f402f8d1c8047) (w 0xe043ea87750293 0x169448888fd112e 0x233401185910b46 0x13862c586608047)))) (q (q (q (w 0x272a271c4810931 0x16c22746ff81a6 0xfb41f7870d0f06 0x5240ce43ed8a2a) (w 0x31cc1e6821307da 0x25ec3ba85490a8a 0x162433087f30ff6 0x8c48686ff11fa)) (q (w 0xd6c1aa800106ae 0x3c6874001851e 0x5262e881da8047 0x2be22b8917015d) (w 0x182a011c9170045 0x120466141db847e 0xfb651686608427 0x1e8a1f7c5891a25))) (q (q (w 0xf8c06f838f029a 0x2cfc1d5804d00d6 0x1e6c37984a7120a 0xd541ac8357091e) (w 0x15f4488857b1202 0x2ce4486858b112e 0x2bf41f788fd08ca 0x27944c387f30cc2)) (q (w 0xd541ac848f0f22 0x448088b304fa 0x123a1f7c8cd01a6 0xd541ac86ff99ba) (w 0x9f41f782d50f07 0x240400088b3119a 0x1e4434487e887df 0xfbc48f848f0f06))))) (q (q (q (q (w 0x9f41ad835506b2 0x240400088b3119a 0xfbe33e84e48003 0x403d868988fe) (w 0x1e8e22f85288003 0x34c00089210046 0x8e21c86a88003 0x362069c3a707c5)) (q (w 0x32b4296480d829a 0x1ddc3798bc3108a 0x110c1e5877113ca 0x17c1ab83550a52) (w 0xf2c34489008797 0x120c02443cb80f6 0x11941e588fc8d13 0xf2e29480af0a52))) (q (q (w 0x18843bbc62509c9 0x2bc33c8c829043 0x247c31f85290cd6 0xf2e000891b0796) (w 0x211603d84e5015d 0x14a41e586290c5a 0x16bc410866a8797 0x225c000891b00f6)) (q (w 0x1ee29480af0796 0x18b431488450a51 0x276c294845f00f6 0x15d2000c0011236) (w 0xeac32b8c4b177e 0x1acc484407b8b3e 0x19ac31f891f0002 0x2be26185ad0cae)))) (q (q (q (w 0x225c03d87071221 0x188c05788e5056a 0x130c32b85ad0cd6 0x233462988b304fa) (w 0x24242648164815f 0x59605789050002 0x279468884c901e1 0x2bc4828ba10f3e)) (q (w 0x247c0b28cf481e3 0x16b4000890901e2 0x2a2057c0af120a 0x59623180f180f2) (w 0xf2e0008d051211 0x2f94488856d1219 0x1f4c1e588970702 0x23345d087a10ee6))) (q (q (w 0x36a1e5c0af11fa 0xe0405a4707957a 0x240466b87911462 0xf2c48286570ade) (w 0x2d646680af11fa 0x17c05a857b0a0d 0x23f4466835506ae 0x15bc48240af815e)) (q (w 0x2bc44b85af0796 0xb8c5e5891e816b 0x22cc4c182b511ca 0x335c3cd86d50566) (w 0x2bc44b80b51202 0x84433a40af919a 0x1b543f489f70582 0x1e6c3c887830d6a))))))) (q (q (q (q (q (q (w 0xd541ac827d19ae 0x233435783f106b6 0x2bc48d80011212 0x22cc3258c8a816b) (w 0x2424357891f016a 0x2d6057891b0002 0x2bc48d80011a0d 0xb0405a88e48583)) (q (w 0xb0622a860c816b 0x2d605a8a371201 0xd6e30784390c11 0x247c05a8ce10fa1) (w 0x242435788e5122e 0x2d6057891b0002 0x2d21c0c65b1a01 0x246c00089090d6a))) (q (q (w 0x17c43044001815e 0x2d60eb85b4815f 0x12b21e5c5ed0c19 0xdfc64f43f18772) (w 0x16d624184b08a0f 0x18dc2aa8d230a9d 0xd5c69646758c4a 0x17542a9478386b2)) (q (w 0x211632389e69043 0x173a040c6470101 0x192424a4863846a 0x17541358ca4916b) (w 0x244610e81b2919b 0xe3a48bc5d50aa1 0xfa61f183e90842 0x26261fb845718ad)))) (q (q (q (w 0x1e3a4edc99b0551 0x24f4007800b0022 0x2bde1988b7c945b 0x9941038a7705f2) (w 0xed462a4afd84e2 0x2cfe32e84af0962 0x18224f8c25b13e1 0x1a7418885eb04be)) (q (w 0x10ec02083bc96fb 0x15c25cfc3e307d6 0x7641e64bbf8cb2 0x15da1e6cae3072e) (w 0x2f0e2f385778cb2 0x1f0a4ebc4c713ad 0x90c34b89fb0cf6 0x2c4c2e885710aa2))) (q (q (w 0x166432a863f0a72 0x1f0e01781b28487 0x18c42a886c70436 0x86e2e889fb0d2e) (w 0x158c2b48235038d 0x2f2e0bb8baa838f 0xa9a519c4831465 0x261c4c68be59336)) (q (w 0x88416282069847 0x362629c69b0d2e 0x19342834c55829e 0x315e32d8a468a0f) (w 0x67a639c5df0aad 0x1c7c364870b1752 0x191469b470b8e46 0x322e4f082a89907))))) (q (q (q (q (w 0x320c265888502d6 0x614158887d10f6 0x179c4444c83830e 0x32b63598884993f) (w 0x335602f83971301 0x77a66dc5ad10fd 0x15220efc183030a 0x1ac44464cf586d6)) (q (w 0x340e23483ea99ff 0x221464385e71689 0x341e29c8c109a0b 0x32521f6c3ed0919) (w 0x22240d48d098ba2 0x192c2c48583110e 0xc645c44d0b8af6 0x33ae4c68cea9a1f))) (q (q (w 0x344e39e87d30ac9 0x1984658ccb10551 0x34760c381851a33 0x362699c46b0a65) (w 0x284c41d8d3f82be 0x2e9439f86f10cee 0x163c43b483b90f6 0x347443d4ba59a16)) (q (w 0x347615788769a17 0x19843fe871903be 0x35062c58d1c83bf 0x6b410382631949) (w 0x1a64318867b0aa2 0xc0c325888b0ba2 0x21fc2bd883b10fa 0x221a131cd0b174a)))) (q (q (q (w 0x21f468582631a82 0x27ec44342639076 0xacc43b887f0b1a 0x22346418263111a) (w 0x320c446483b84c6 0x34244434ba584c6 0x21fc2c3858d1112 0x21dc41d829d174a)) (q (w 0x2234325857b0566 0x17745d9483b84c6 0xc345b289ed0b8e 0x2b4c42c8d170ca6) (w 0x223432581891116 0x263438a897b04c6 0x21fc02f81e30e26 0x60c0c2883b174a))) (q (q (w 0xac443e483b90f6 0x98c446883b10b3 0x20ec15988769077 0x322a131c263111a) (w 0x21f40b58187030a 0x21ec13188850562 0x2e9602f8cda9077 0x13844434bb383c6)) (q (w 0xc0c1578b3910ee 0x221433b86b510fa 0xaa44c687f104c6 0x61443d883b111a) (w 0x196456b4263830e 0x1b5a641c5e71077 0x2eca36bc187030a 0x19ac2bd86d70e26)))))) (q (q (q (q (q (w 0x21ec0c181850982 0xacc43b86570c8a 0x2ece2f186a88daf 0xac443e86d71959) (w 0xe2a36bc263111e 0x11c43bd4c8b8842 0x1a8a0c4c189030e 0x129c3368397193e)) (q (w 0x220443f84710312 0x194c33589d70996 0x1cfc530873b0c8a 0x21ec36b88830552) (w 0x2fc20c4c187030a 0x1c5c0c4857b174a 0xacc43b82a90e7a 0x62643d8187030a))) (q (q (w 0x221413186b3111d 0x268a0c4c8590312 0x31e435446d789e6 0x223c0c48cfe90b3) (w 0x163c68e488184c6 0x220443e8189111a 0x2204157887c9107 0x21f444181de910b)) (q (w 0x77e0c4888d1102 0x2232441c1cb15d5 0x32c2575c1891a16 0x2e9643d8187030a) (w 0x13843578d05110d 0x223c0c4888d1116 0x21fc440887d04c6 0x2e94442887703be)))) (q (q (q (w 0x98e2f38a8683bf 0x198243ec15d01bd 0x1614575487f8b0a 0x77c444888510ee) (w 0x173a0c4c189111a 0xdfc24e41df9392 0xa5c43c48778c9a 0x28640c181870312)) (q (w 0x6260be85328307 0xb0243cc465098a 0x132463142c18bda 0x132469b48818c86) (w 0x614154887a910b 0x60e0c1873b030e 0x28aa0c2c4cb0cd5 0x27ac38a418785aa))) (q (q (w 0x221e50c8c0a90f7 0x14ca444c5ef0fa1 0x2236232888b898a 0x223e3118665184d) (w 0x15ba4e4c599184d 0xbc1c54aeb8b5e 0x175c22f860e974b 0x285623e8a1497e3)) (q (w 0x34d24f6c63f13d9 0x12ec2834c2788fa 0x200626288008a0f 0x2fca5aac57d16a9) (w 0x19346514bf384f2 0x526323814898f3 0x2ff2441c59d1105 0x19440724bfd8afa))))) (q (q (q (w 0x2626201898881cb 0x26525d3c58d174d 0x12ec61a49958cb2 0x86e320821a986b) (w 0x1842597c64b165d 0x16745be46118b02 0x2dee2c08b7a96fb 0x319a072c48101c9)) (q (w 0xff44ca4c67898e 0x86e2d0821a932b 0x327e2c2858b12b9 0x328e455806d1069) (w 0x32b645580671239 0x32c627384f107e9 0x34aa52fc53714bd 0x1a6c34e8bed0c66))) (q (q (w 0x305266dc0c3061e 0x18342f88c158022 0xe340f981ef07b6 0x81c0178421036a) (w 0x19e410f8499093a 0x1a742e286330cf6 0x30c1878a1317da 0x2ccc64641ef8c92)) (q (w 0x15f46908a5e83e7 0x188430f8c8e97db 0x2dd43f94c8d8f9e 0x22643304c8f8cc2) (w 0x8e41bd81e09133 0x2dec0df85810452 0x64c13e887a86f7 0x10f7)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(2,14499438098204019703812),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,515044718053547161499015979150),(17,14027448510),(31,1121523315305422983),(36,1108004270019068039),(58,62871559003799854209179781),(61,9187519004480523280552),(64,2072805),(69,38884340957047103400135936313234882695),(81,1949907),(85,1932089323474337811),(87,1062977069301235887),(89,16779108542),(90,9150634525732254580777),(91,1026920227353051177),(104,14362591383),(105,70126220906302428560302276),(107,414377900465455112),(114,118761551470739),(120,62871706577752443885592712),(122,1013428677374107793),(123,436895897662758920),(127,1062977069368484009),(128,188570405363762),(134,46734747664416),(155,1108016365921902769),(160,74356907868128918665224327),(162,7010605009111549714582),(164,139103590383803),(173,136905574113496),(178,7563957791726800871560),(193,35),(194,9187586568371679535305),(195,16979435581),(196,1013428677374386333),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(227,7261830578286269596025549368918022),(228,10847144907794660253702),(237,1071986467646464175),(239,33551602609416438540681262),(247,1139536064345972893),(249,1035937876733272169),(253,14794766160564486242338),(256,8781695134059420057773),(265,8449581680389965119635),(268,130857454665901),(269,1139547610291798184),(276,13208337187768912715823),(278,3547168),(281,1396146124410445839),(283,972894631259349140),(285,126941269622481847775969294),(289,9335174026262612844742),(300,123709554942109),(305,76170960756910256521871532),(310,1053948428160475281),(325,9076897086833086128275),(333,50583239688224),(342,257522661221316976362241056806),(352,127557242003632),(359,1639378441399271468),(360,16510312603),(361,75564874335441879278280861),(375,2535603289261842429467073706270749),(377,1053948428361834670),(378,1053948428361777309),(380,1053946228801650845),(390,1139539361270243502),(392,1139539361270186141),(394,1135012671898681500),(395,34088887443509),(403,1053948428495978655),(404,128655814025388),(405,13208364209916567396422),(414,84930876043463644256976904),(425,80273342496835),(429,129757943029936),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(436,107599010100150317097787465),(442,11953868503918762827780),(443,2028429149014349121198275170451460),(444,11953940565911115702276),(445,886396201694677381888801579044),(448,139102650753183),(453,954875284611965060),(454,1026932878649892996),(455,1026937276964839556),(464,12027736546106405347334),(465,99135754586070623149162501),(466,972895731106570441),(475,963883583378350214),(476,1035941177416278150),(477,1035945575462789254),(478,1035945575865442438),(485,127557309161648),(486,59489605699247644798192750719882567717),(500,586853704731496090487578239174),(502,544992735691186258),(503,14698561690),(504,609136020532996765652872659078),(506,15053020595190753755202),(508,112709740839044),(511,113809252466820),(514,120406322233476),(516,1139531116745236680),(520,1603340298196131908),(523,85837127740363342447116317),(524,107598235323386772811522116),(525,130567973429475023482552332),(535,13208337187768711651407),(537,13208332683068297371689),(538,108202698242201286787850313),(547,136903627808916),(579,137453651599507),(584,16779255998),(587,118761551593620),(591,1139540462594072724),(597,1121530463137865944),(599,118761685827734),(602,972895730502197383),(623,126035018123768025208995866),(624,206716307021865),(625,1098997070629601427),(643,125908511531209),(646,15973490847),(653,31435650307130816536387592),(656,66527433597021),(657,7859209291241918349444),(661,53332018757661),(669,1387177409069375541),(677,107598382910851808959569961),(681,1062977070777794724),(684,9187582016384278388788),(691,2398324448454615752712),(693,1076488417469587590),(694,16711999717),(695,136904768676053),(699,1071984270166769830),(724,1121531563521908952),(730,1108005919353659542),(731,16980558031),(742,1639370194458083372),(743,201218077605934),(752,1135037413527748780),(754,16980025517),(767,8818485025670910410912),(776,31133566403654604560826376),(782,1945622115810689074),(826,70126147096801536703266948),(832,74357940935341591244529842),(834,123709018349725),(836,1108005919353659527),(846,16980476092),(847,136903627808903),(848,1540284404713701407),(852,1949886),(853,9298185943824139460677),(863,14351864145614343290884),(864,1121531005711491109),(865,1860031729436409875),(866,14647012050793696116740),(867,9187541525778134745284),(868,14942159955973048942596),(869,15089733908562725355524),(870,3088743),(871,229254349103186),(872,22079078408),(873,3800452665382795665449),(874,3547445),(875,1531292599292977237),(877,3252489),(878,3350793),(880,3481873),(881,1878046127945891859),(882,14352044302795457003554),(883,14499618255385133416482),(886,10331293683944152965152),(888,3514649),(889,3547417),(890,3219739),(892,3318043),(893,3350811),(894,3416349),(895,3136315825087490465842),(896,3547421),(897,3383583),(898,3514655),(899,2793480),(901,28317776298905680239079451497636053485500399501316),(907,3481897),(908,3547433),(909,14352044320389790793794),(910,14499618272979467206722),(911,14610298719827390726178),(912,14794766178158820032578),(913,14905446625006743552034),(914,15089914065743839068194),(915,14942340130748496445506),(917,16980082861),(919,2531609),(920,3121461),(923,238047958835236),(924,62870636653085369849487502),(928,3547447),(929,4949482416688578056024804088381572),(931,3187007),(933,262462633466178950501803245598),(934,3350847),(935,80273342496875),(941,3547457),(942,3187055),(943,62870636653085369849487496),(944,3252549),(945,3318085),(948,3252551),(949,3318087),(953,3481929),(954,3514697),(955,137455396937882),(956,128452353245149422426816524),(957,1878068121400131634),(958,14610298737421724516418),(959,3219821),(960,3285329),(961,66527433515075),(962,756685010740740136),(963,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(969,18791276609),(970,12581242475300793319484),(972,3514709),(974,107605761626497342771732521),(977,15101264077),(979,864771401797632064),(984,1134987379439861884),(988,89464348038150891455676424),(989,127008023158985),(990,963850593599782998),(993,887308094182588581),(994,2941225),(995,3481957),(998,3449191),(1000,1139539361538744494),(1001,3481959),(1005,80273342496822),(1007,1035908187637710950),(1009,1008886589873487968),(1011,810728206269186100),(1012,1860053722890649650),(1013,657604719426961424),(1014,13171443669380897226788),(1015,1134992872366907445),(1018,28253823080),(1019,9076870068535266418886),(1020,7637744768021773295756),(1023,1026930674324283433),(1024,1031448024021803144),(1025,1117012568181407864),(1026,3121473),(1027,1396151622304153631),(1028,12545173129390964776996),(1030,2293921),(1040,1044961020786090148),(1041,1071984270032773325),(1053,139104194715838),(1058,1139538264443338948),(1059,1139548161054711981),(1068,13208724497886757011494),(1073,201218077605927),(1074,711649014467035166),(1083,1031441426750709908),(1084,1013427027637182621),(1085,1337624618357661737),(1086,153933574184968),(1087,206716307038249),(1088,136904768659657),(1089,1108012515215138985),(1090,136905573966025),(1091,20737630312),(1092,1139542113069310141),(1093,1013427028107010208),(1094,123709353959584),(1095,16712114407),(1100,544992733543440434),(1114,1139529467276443844),(1126,8560320698224448217257),(1127,8302007721203017785480),(1139,3969674219586581375372662935562599130225475618),(1151,8486403092793753395252),(1153,129757875667113),(1155,1139545958541377694),(1157,983027757818548728225922826244),(1159,122407650373614628820762655),(1160,810740302977540228),(1161,1026930674324283446),(1163,9003056068993060544676),(1164,8412670170691841892436),(1166,1116972980930379896),(1168,15101264079),(1212,188022797295701),(1213,3416421),(1214,154487692648518),(1215,423386198426517512),(1216,436896997308620808),(1217,169328817659957),(1218,118761685926086),(1219,3383639),(1220,1135034664748851407),(1221,108210298305266001851637798),(1222,3383607),(1223,2547993),(1224,154485544902706),(1225,34088551882784),(1226,127007351972033),(1227,2810137),(1228,154487692648530),(1229,188022797295667),(1230,170428463505461),(1231,16980541676),(1232,16980476117),(1233,186923151450197),(1234,118761685926038),(1235,2040039),(1236,7969952822025367494789),(1237,1387144422915194909),(1238,1387154319325175837),(1239,16980582636),(1240,1067452076055625780),(1241,1067469668241670228),(1242,134702322122872),(1243,139104798802156),(1244,8006697641899207491636),(1245,8006751685094735937600),(1246,16980541628),(1247,2810197),(1248,9150310206077084893214),(1249,2531625),(1250,855780697969049742),(1251,756672913830740008),(1252,16711999714),(1253,15101264073),(1254,869299194304913553),(1255,16980082869),(1256,16980123829),(1257,188571949088836),(1258,139104932921560),(1259,1121531562716569813),(1260,8560320698775009566884),(1261,12618969113984703586342),(1262,137455463833759),(1263,2941271),(1264,2547744),(1265,4501446951832616607794),(1266,3416405),(1267,9335151507164830122180),(1268,1139539363015073951),(1269,229251731570724),(1270,139104932954300),(1271,8412724170455587283040),(1272,1053948428160475305),(1273,16980287693),(1274,123709555286176),(1275,169328482099236),(1276,136905640345652),(1277,16980418748),(1278,139104663568468),(1279,139104663273524),(1280,2150158270771006118241827568320546),(1281,76473782561670217097289904),(1282,968384434159108228),(1283,129757942775983),(1284,139104999874748),(1285,1607840595865649193),(1286,139105000128573),(1287,3088693),(1288,1099002018566676628),(1289,139104999612573),(1290,1139534415213011092),(1291,574473094970082794893887996036),(1292,3416373),(1293,16980222140),(1294,154485410668594),(1295,2793781),(1296,3136315825087020679204),(1297,3136315825087154921508),(1298,32644834507279763442909252),(1299,31435797993682746101760036),(1300,16980025501),(1301,16980082797),(1302,981901280825409620),(1303,900806791725064255),(1304,3383655),(1305,139102919516314),(1306,186922681532467),(1307,16980287676),(1308,15101141152),(1309,1139547610493419735),(1310,1139538263033618601),(1311,139104798802108),(1312,16510787774),(1313,169878707691570),(1314,34088551882788),(1315,1108005919353659590),(1316,9335097462319832473764),(1317,169330361204789),(1318,9187586568371679437001),(1319,9335007374382420426884),(1320,16980558062),(1321,12101532540045925842961),(1322,1135017063770292289),(1323,2150183033198643116711202311913476),(1324,12581147876616525348872),(1325,1126020317795573917),(1326,1396149973036736550),(1327,107598235332395619655786537),(1328,3514711),(1329,170979897262150),(1330,76473634987712128990462130),(1331,130857454403665),(1332,8412616123095850721344),(1333,105561505669174),(1334,9003056068993060806852),(1335,869299193499615293),(1336,8412616116501197168692),(1337,76171108339870595209101516),(1338,954868682508214356),(1339,16845750444),(1340,3210102802481504731174),(1341,1071984268556165296),(1342,130857454665777),(1343,626472017819373796635119763644),(1344,12544240884268099321929),(1345,130857723297873),(1346,1135023660840157249),(1347,76171108339870595208839340),(1348,12101519016052702871593),(1349,153934379614225),(1350,8412616116498780954676),(1351,1026930671908069430),(1352,8634116660276118233255),(1353,6936818032816711508108),(1354,187470423957540),(1355,1396170314471628838),(1356,137455464202303),(1357,12101532526851584983081),(1358,1071984268623011974),(1359,120410617405597),(1360,229254349103172),(1361,1387144423049437213),(1362,16510730459),(1363,9335151507164830122148),(1364,2924873),(1365,12545173125541533229092),(1366,860217767947927560),(1367,12987449133546267705376),(1368,71333560125763489279221905),(1369,23958126600),(1370,92368641007625),(1371,8560320698775009263749),(1372,105563586043937),(1373,279253416017133576),(1374,2793753),(1375,154487088627780),(1376,2810165),(1377,3837138962656239288328),(1378,154487222845510),(1379,47834259308576),(1380,47834460635168),(1381,238047824592932),(1382,2793504),(1383,50583239802912),(1384,102767107283366575700852800),(1385,1396151622304055327),(1386,50583374045216),(1387,139104731644094),(1388,154484940881956),(1389,238718270457511944),(1390,170427993727014),(1391,139104127295679),(1392,12618969110135272038438),(1393,13208332683068834390054),(1394,153936527171616),(1395,89464237222577360865640456),(1396,1031443076219043973),(1397,136903627808937),(1398,10920927395334150496294),(1399,135255903658143),(1400,51683221233749),(1401,1121524414547656776),(1402,1108004270019092630),(1403,9224218816401206665373),(1404,7084252354570109820981),(1405,9335174021313602404500),(1406,8633891475346074869905),(1407,9002984003701568995476),(1408,13134568226422339821604),(1409,9298185943824139755625),(1410,130857454641328),(1411,10920940906132697063462),(1412,13208364209916567248966),(1413,15237506058024617959494),(1414,1531292598621872157),(1415,62870636662092569238446216),(1416,1531292598487629853),(1417,1121523316177813670),(1418,1076488969305669804),(1419,16510337196),(1420,109960826789897),(1421,869298644079460476),(1422,13171443683126738976776),(1423,108211478896886720403914790),(1424,12654934849062871531528),(1425,414379000178819142),(1426,463921344993206345),(1427,2924825),(1428,136904834842678),(1429,9076870067985174544455),(1430,9076843046387409543207),(1431,9335178529859219923118),(1432,1108009217821417622),(1433,1035937873579024425),(1434,95668787273879),(1435,135255635271852),(1436,139105000005820),(1437,1035945576267300947),(1438,1044961021591658672),(1439,1040450275608019076),(1440,1071983718196297894),(1441,2048231),(1442,1071982620496699568),(1443,24092344328),(1444,99135754491495030840434705),(1445,62871559003799854343397511),(1446,137455463809135),(1447,3088741),(1448,8301827554674377588872),(1449,6936718953624775065733),(1450,13208413748962578186278),(1451,1139540463466348708),(1452,1117012568382709880),(1453,9298194926832661831741),(1454,9298059818841827450941),(1455,128658364006559),(1456,9261364533069014925476),(1457,292766964819337247),(1458,1108014162871943327),(1459,1040457420756091049),(1460,14315051745353585434628),(1461,2150145892881844370974053398265860),(1462,3837283095438514454536),(1463,154487558414404),(1464,414377899525931016),(1465,139104596959389),(1466,1878047778421571637),(1467,17614360195764927671581866039235985412),(1468,16980558014),(1469,13208364209366676987945),(1470,9335115479467456536733),(1471,16779231343),(1472,1139531116677685405),(1473,9150454357554480742416),(1474,170428463505427),(1475,15680200859556904206344),(1476,16980304062),(1477,139103590424749),(1478,106115690315806),(1479,170429872848951),(1480,414377899123466272),(1481,139104597016763),(1482,74356907868128915980738706),(1483,139102650900639),(1484,7084274891259944075280),(1485,16644571177),(1486,108202698242201285109932073),(1487,591805464962424588981524570308),(1488,22951944259),(1489,981897982156210240),(1490,954875284611965093),(1491,12101519022650443767849),(1492,1396146124410396679),(1493,869298093987987615),(1494,53199119357155448965939336),(1495,66527433596959),(1496,153934379614215),(1497,1556591),(1498,869298093987987519),(1499,564565040962561218607280554141),(1500,8560262138234951237713),(1501,1107991623822991517),(1502,106114750791696),(1503,1071984270166999238),(1504,9150553421901131186296),(1505,127558852591782),(1506,16980557999),(1507,139104597016749),(1508,122105418783587037975224354),(1509,1013416031648350367),(1510,869298093987979421),(1511,127558852673712),(1512,37480722203628425615786028),(1513,13134568226422474448964),(1514,544992734415757344),(1515,262462633281657466569179283472),(1516,12433582936723997425730),(1517,139101979713693),(1518,1639378441399271473),(1519,128655813984433),(1520,4464580462741496823816),(1521,153934379614213),(1522,12618969113984703643703),(1523,1603340298196131876),(1524,13208337187766832357414),(1525,7121289985949593681950),(1526,4464575992129231691817),(1527,2015467),(1528,1139538264174731440),(1529,106115489849489),(1530,15385071003414905503812),(1531,3514400),(1532,3088416),(1533,8121024544),(1534,544994935452770340),(1535,6896281739058667973788144832135172),(1536,869298644079050780),(1537,1892542),(1538,25300303880),(1539,66527433064456),(1540,544992732268199953),(1541,27918278760),(1542,18858582120),(1543,134702322122836),(1544,127008761372873),(1545,12101532530700077023273),(1546,8634058124478226407589),(1547,1067478469435760772),(1548,8634103167071704154212),(1549,139105000128717),(1550,10920940921525859852293),(1551,76170185763930494244798588),(1552,3837138962656105070600),(1553,1860038328989499447),(1554,5030552625516973389041000359534712),(1555,136903627808918),(1556,70730573144651400432124101),(1557,981902380337037398),(1558,154485075099686),(1559,138551350992993),(1560,9298285048309339881502),(1561,3726656680789190901768),(1562,118211795820679),(1563,1108003720128938134),(1564,1531274456948449348),(1565,229253879316548),(1566,16712122599),(1567,1139539361538760885),(1568,2941239),(1569,135251675676831),(1570,9076852030493900923037),(1571,170437120548914),(1572,1134960438653132854),(1573,74357498236005667501834374),(1574,15436906723),(1575,93698872310119710633418802),(1576,73752444949314404689027219),(1577,9335178535359999369390),(1578,18790735901),(1579,120411020517574),(1580,137455463809199),(1581,1108013067185963206),(1582,7674633752569565028492),(1583,137455463686303),(1584,53198639737299335484866695),(1585,136905574121688),(1586,76473782561659220706082997),(1587,9335174025162698432693),(1588,9335174025161893028021),(1589,574473697957081921931403395206),(1590,1396172513025081351),(1591,3456759802610970293228846808983953707645419524),(1592,215511728767022),(1593,73752924623204367514050724),(1594,10773389459995748507652),(1595,1531279404817883141),(1596,1031448024021876937),(1597,1121527164670107874),(1598,1076486768202145926),(1599,9187586565073144701118),(1600,16980590821),(1601,16980435134),(1602,14020088505352483135548),(1603,128658364178609),(1604,812120101643003631273360564232),(1605,1067469673342738564),(1606,125737324612948544522477641),(1607,4464580486932766097461),(1608,1098998719897436308),(1609,9003056068993060610221),(1610,9003074085041173471396),(1611,1531279404817883209),(1612,1387177408398270493),(1613,37480722203628425615786021),(1614,12654934865557425012774),(1615,1035953266741813289),(1616,16980582590),(1617,9150490359409638965264),(1618,1062977070509400240),(1619,123709555335369),(1620,123709488177312),(1621,186923352809557),(1622,74960817064825511073480744),(1623,35737819324447),(1624,123314344747336099095494722),(1625,75566940623003906559590578),(1626,1121530463204942039),(1627,1121515068766961812),(1628,2531360),(1629,32988906012704),(1630,292766964685094941),(1631,35737685082141),(1632,9187586568371478134985),(1633,8449581680390569533588),(1634,73753182904656193364926645),(1635,15100805201),(1636,1098997070630109317),(1637,1121515068766961797),(1638,16711950537),(1639,1139541011276013700),(1640,1531277205324726301),(1641,153936527097873),(1642,3800466176181677662239),(1643,22817710147),(1644,138003206561927),(1645,9335151505514488570013),(1646,187470759501874),(1647,1556655),(1648,1581231),(1649,391859902328913988),(1650,972894630990553221),(1651,86871821705350),(1652,15101255881),(1653,20871848040),(1654,23019331688),(1655,123709555220639),(1656,169337474687026),(1657,1387177408264028189),(1658,107598235323386772274618404),(1659,123709555220637),(1660,9076843046387410657481),(1661,15100805265),(1662,1044962122311262409),(1664,139104731127967),(1665,8560262138234817093768),(1667,127008962699465),(1670,1695934),(1671,16980303935),(1672,139104932790473),(1673,11474370266987869519910),(1674,227054990278726),(1676,544992733207871526),(1677,22079807592),(1679,8560262141533687939208),(1681,1067452079008948356),(1682,139105000153276),(1683,2924853),(1684,8818611126460476784800),(1686,544992735355617350),(1687,139102516682909),(1688,206716306792489),(1689,123709554950289),(1691,136905573990601),(1692,9187586557925178097814),(1693,1400686560898859058),(1694,238048428613685),(1695,18791014429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd433784750c39 0xf0c20a8bdd0d92 0x15242a388e70032 0x78401a87370f96) (w 0x1d8c3ec887b03c6 0x10cc00087230dca 0x14dc0df85810ad2 0x16e40c9827d06f6)) (q (w 0x18721bdc18316f6 0x187223dc67308f6 0x1d84338837516d6 0x60c20a877d17a2) (w 0x1afc2398b688ec7 0x1d8c339847b0c3a 0xf0c20a820f06f6 0x1cdc3e585490a8e))) (q (q (w 0x2dec2dc84330002 0x15a40f1803503c2 0x60c29b81bf0b02 0xdee0cd829683c3) (w 0x78a23dca590915 0xdda0e0c1c1009e 0x9c430743778306 0x17946808b648c3b)) (q (w 0x23dc28588610ca6 0x1834132881e8ce7 0x81c06c85f102d2 0x1a745d185d908aa) (w 0x2f6c18786790cf6 0x2bc427a88431426 0x25e43d286f311ee 0x16b426588ef0ce6)))) (q (q (q (w 0xefc4dd84c311da 0x19e450947638cbe 0xe6c2078b6a90f7 0x15a45d38ad10926) (w 0x1f2451887750f32 0x18442a281950f82 0x239447a8537037e 0x1634534869d0b8e)) (q (w 0x60c474805f11e2 0x10dc1d98a9c881f 0x103c4798a7f0ae6 0x18fc47b866b0ec6) (w 0x22542f889fb0852 0x23ca1d9c8cb0566 0xecc2cc85ad081e 0x10a415988951196))) (q (q (w 0x176410388eb13f6 0x18a4318867b03de 0x23dc50989fb0d3a 0x313431e43b3861e) (w 0x21ec1d98ba2881f 0xf342a443b397b6 0x1e5c51887730f8e 0x14dc2388a810f22)) (q (w 0x15142e3899e879b 0x36a3e0c5370f8e 0x1f0437788e780be 0x15ec31f88eb14d2) (w 0x166447985af112a 0x16b447485a111e2 0x267e210869c8f83 0x22d4062829f071a))))) (q (q (q (q (w 0x12f405b88ef15f6 0xf3a54ec8ed08fa 0x1dd42948afb8886 0xe5c0df8ae30faa) (w 0x1f5626388cb00be 0x23bc55c867312fd 0x23c42bd83b30faa 0x16843e08a9d072e)) (q (w 0x23a402f859911e6 0x1f062d788950b5a 0x15dc2f5830d14fd 0x26344c389db036e) (w 0x23cc1c886e90caa 0x17c369897f01ba 0xecc55c863f11ee 0x23b463388ef0ce6))) (q (q (w 0x1b4e3e088cb0ade 0x1f564c6898713b5 0x22543698c6911d1 0x36a369c2b30f82) (w 0x17c4edc397158a 0x2a76233853294ff 0x57455c881f11de 0x1e9437980d9029a)) (q (w 0x272c4774ac59086 0x1d8c56289790ce6 0x22541d98a7f11d2 0x1b4c47584710566) (w 0x129c1c882428ce7 0x1ba44f2898715a2 0x23a402f80db0dd6 0x23cc32a866b0ec6)))) (q (q (q (w 0x18fc47b84710ce6 0xacc44a86d311d6 0xa7459c42438f82 0xd9436385530c62) (w 0x23a42e8805f01ee 0x19ac4778763016e 0x90c4768657196a 0x1b4c47582b3112a)) (q (w 0x1f041d988430c7e 0xece23c84a68487 0x349c2a44673872e 0x119426846d3852e) (w 0x25e23b1c52d0a5e 0x15923e0c0d9132e 0x8ae117822b152e 0x14dc117c3970ac5))) (q (q (w 0x265e4b08c188ac7 0x2a5e23284c50a51 0x1c74562c7ad0a25 0x2da61cb84a695a3) (w 0x1262291c0c50a45 0xf56291849d07aa 0x2f4632d8483096d 0x6825edc2850551)) (q (w 0x33b44bc41a18416 0x319e1c6849c9833 0x58e40b81631071 0x58c0a881591029) (w 0x15e42e08b1482c7 0x196c25b4b158cb2 0x33b622f852e98d3 0x129267fc4b91169)))))) (q (q (q (q (q (w 0x1db41d04d058a1e 0x342613f82948edb 0x342e31186370939 0x2dda68bc15501b9) (w 0x60c35f4b778306 0x160c180048d7f 0x1b2a5b5c18316d5 0x60c36246cb8306)) (q (w 0x1b260c186c88d8b 0x1c92391c1830e45 0x60c38f47258306 0x1b960c186e48e3f) (w 0x7ea373c1830dcd 0x60c48541fb8306 0x2ffe0c18bfe9217 0x2f22500c1831401))) (q (q (w 0x60c5eb4bc98306 0x1d2e0c1874a97af 0x1c2a637c18318dd 0x1c440e441838306) (w 0x15f446d470b8d92 0x64c44f4d1d91b2 0x1afc36c4d21928a 0x1b2438646d980c2)) (q (w 0x294269ac19f1a57 0x3c3f14d418ca6 0x350e4ab80110016 0xd426a2c6cb07e9) (w 0x18642b24d4782f2 0x1fc43a08a310552 0x1b345bd4d498ffa 0x35362e8860e9a97)))) (q (q (q (w 0x2b5a6a7c193052d 0x2a442bb48899112 0x2c7658e85449aa3 0x2cfe59f83b9095d) (w 0xc4a6a9c1550f81 0x15d26aac1fd0406 0x15d632e81cd076a 0x2caa6abc3671a89)) (q (w 0x11c41f64b2b836e 0x1b544f2880887db 0x181a404c7fd0fe6 0x35662df85c108ca) (w 0xff42a78ba50aa1 0x15e22e1c5c30b7e 0x1abc6a14d5b836e 0x101c20183fd1abb))) (q (q (w 0x16442b943fd92e2 0x101e0c981e68807 0x357e2b9804b0ae1 0x35863be87690741) (w 0x16fc2e2864b0d31 0x358e0df8a5c8d33 0x1a726b2c15301bd 0x6fc1554d678b7e)) (q (w 0x35ae37980da9ad3 0x195c34f847d07e1 0x35be2e086a89adb 0x1a92117c619045d) (w 0xd1c3544d718ca6 0x7926bac5c11ae7 0x1fb42a34d77837e 0x25d458d86988fdb))))) (q (q (q (q (w 0x135c5004205840a 0x2c6e0bf85328d33 0x1db26bcc6590d49 0xb41c5476d8d96) (w 0x35f635a89569af7 0x11c46bfc36b091d 0x360e35889749b03 0x17042e286590d45)) (q (w 0x171432486969b0b 0x2e3c2534d878b7e 0x261c3fe8741171f 0x11f467f4d898fe2) (w 0x192423e8cc899ff 0x84410a85469b17 0x171432d86a2842b 0x187c2e14d8d8b82))) (q (q (w 0xf241b58a5112c2 0x24bc2e087fb0eea 0x110c6c38661127a 0x35642e085bf0c0e) (w 0x160c6c6894b072e 0x25d44ab8d59125e 0x35d447b86b10d6a 0x2fba2e1cd8512d2)) (q (w 0x170c4b88bef8ca6 0x9fc1408b768b87 0xfc602483f09ab3 0x1a8a58fc39f163d) (w 0x16942e14d878ca6 0x170418c86a89b1f 0x28c45f482a49b23 0x19843fe87f10e82)))) (q (q (q (w 0x36144b488df037e 0x36344a583971b22 0x168c4978d8512d2 0x170c2bd8d8f1152) (w 0x16fc4d08d82854b 0x35a25f4cd7511ee 0x237c6bac7fd0e82 0x19846c88d8512d2)) (q (w 0x24ba6c1c57b1152 0x2fa449e85b11b02 0x360c33087f313ca 0x36344a585c30af6) (w 0x25c2152c2a512c2 0x17042e282a51b0e 0x170e02f81e6854b 0x1f920a0c04b0281))) (q (q (w 0x12c1dc45c58e4a 0x360e0c5829297d3 0x2dea1e6c5870799 0x261c5b44d879462) (w 0x71c36487109b1f 0x364e0c58298838f 0x2aa62a28aa90791 0xee26cac1930525)) (q (w 0x35ac3fe4d97808a 0x22626b5c05f09c2 0x2fbc4b88d9985aa 0x231446f827d0d3a) (w 0x8162df8975040a 0xf3a1fecbef07f9 0x20cc1cb805b1a36 0xff46c6846b1296))))))) (q (q (q (q (q (q (w 0x16c4102892f0886 0x2fbc4b88d8512d2 0x170430586090af6 0x35a2102c2a50b7e) (w 0x1d046b783fd8632 0x18242bd86610ffa 0x25c42df85c1054a 0x237c10288a917de)) (q (w 0x2672102cd8512d2 0x81447b48c58632 0x152463a8544840b 0x9fe13f829291bf) (w 0x30e247bc36b16e9 0x79a61cc36b09d6 0x113a0f3c18f04a2 0xdcc2a4444f97b2))) (q (q (w 0x11ac4194bd9832a 0x255e0b5816712ae 0x2fbc4b886b10409 0xb543ad834298eb) (w 0x36443308d670ffa 0x25c4235883304aa 0x22a463a897517de 0x8144ab86090af6)) (q (w 0xa942df85c10c16 0x2fbc4b882051afa 0x24f467f894a9153 0xf3c1b2836b072e) (w 0x11ac419805b07a2 0x1fec3ba8d7d0886 0x24bc4b489610cc2 0x15ec2d8859d0b4a)))) (q (q (q (w 0x25d445486090c16 0x16fc2e0820518ea 0x8165f78971054a 0x1b12152c05f07a1) (w 0x28022dfc71f037a 0xcc57045c189e2 0x119c2684833806a 0x1b2a454c52f0a5a)) (q (w 0xb0c073492f8072 0x724373870e8587 0x24f60608ae88e1f 0x252e285899b100d) (w 0x15924abc1c5163d 0x1cda4b0c2310472 0x13c06d47378326 0x25a60aa8bfa809f))) (q (q (w 0x25c6365839f094d 0x25b24bac30f0d35 0x1d8a514c8531452 0x5d467d4ae182e2) (w 0x2c7e0b3806095d3 0x1c8639087ab0a05 0x29c21e80870779 0x34543f8408787ca)) (q (w 0x119426743bd88e2 0x29423d5c3e707ca 0x36a5f7c5e70cb2 0x17c6444c75809a) (w 0x2f6c2dc8d449913 0x1c7268dc1bf16f6 0x2f6c3b381d917ce 0x20cc68d876d0742))))) (q (q (q (q (w 0x32ac209836b06e6 0x1d04246848f01b6 0x25ec4f287fd0de6 0x10c45d08a310fe6) (w 0x261c4bc8471094e 0x14ba3b6c6610fe2 0x234440e88d708ce 0x2fec02c8519029a)) (q (w 0x1ff4379848d01b6 0x1fec3ba8c891832 0x11c433087f313ca 0x1ea4218871a9743) (w 0x104c6558503077a 0x2794238848d091e 0x14645fd43bd8fe6 0x1fcc4f28471091a))) (q (q (w 0x13c36545038cc2 0x129c00183a08f53 0xfd438e87a90ece 0x261c21884a68007) (w 0xc3b3c4710fe2 0x104c1b5837311ba 0x11c4246848f1956 0x1fcc4f287fd0de6)) (q (w 0x2e8433087f1130e 0x1d2419240039832 0x43b680028e93 0x2aa3b6c8930007) (w 0xa140ae81530586 0x1b743658061170a 0xdcc41983f50df6 0x36c655841306d6)))) (q (q (q (w 0x10c4246848f01b2 0x2ae4bc8471094e 0x1bcc4f289870eda 0x1fcc3f887fb0e82) (w 0x225c45386610ffa 0x168c6a640038006 0x119c2d183e48587 0x257c49689551062)) (q (w 0x15402c851914ae 0xe44218804d00be 0x104c25380db17f6 0x123c655836506aa) (w 0x1bcc0018471091a 0x261c3f989e50ffa 0x146660c86610fe2 0x6860f181a103c9))) (q (q (w 0x10c400c83c314ad 0x78e65584a701b6 0x229c44b80031832 0x1fc44c387fd0de6) (w 0x11c4246848f0826 0x146433087f313ca 0x104c0f189788007 0x78e238848d091e)) (q (w 0xf0e21880051589 0x22b228cc27906a1 0x1a4c14c46fb8d5e 0xbc40fd87448edb) (w 0x2eec1828b1685e3 0x1ea635788c88e8b 0x20c616f81970531 0xf8a562c035163d)))))) (q (q (q (q (q (w 0x13442964b1f88ca 0x232404088be9743 0xdb41c98d449777 0x322635a88b097cf) (w 0x1fa268dc17b19f5 0x2f0a6a6c5bd0b76 0xb7c14c4d678b36 0x14e45df4d6f831a)) (q (w 0x36162c88d7d8bce 0x363642083091195 0x364627d84eb0ef9 0x366e2e885a30aa5) (w 0x23c213fc2dd04fd 0x2d5a6cec8fb0102 0x17444fd82d51b26 0xd9c1cc8be69b27))) (q (q (w 0x2446013891097cf 0x1a9a148c2910fd1 0x10542e64d259a4a 0x14e42f384028b9b) (w 0x18c42a744038cb2 0x3686315854e9b3f 0x368e32c85f514a1 0x25b26d2c5910a9d)) (q (w 0x369e0db81bf0806 0xca26d2c5391b49 0x8141034329840a 0x22e102808a840f) (w 0x2a1a193c205064d 0x8141884a87840a 0xbe610282f88623 0xbd2179c20505e5)))) (q (q (q (w 0x81453942f5840a 0x2d7e1028b5e94e7 0xc323e8c2050fa1 0x8145b2430d840a) (w 0x2e102800a96cb 0x3a136c20504d9 0x814008400f840a 0x27a610289e88023)) (q (w 0x2cba09bc205026d 0x81459b4b2f840a 0x31161028c44966f 0x2f7a614c2051851) (w 0x81461f4bdf840a 0x321e1028c86987f 0x27c2629c20518a5 0x8145be49f1840a))) (q (q (w 0x2bf61028afc96fb 0x98a60ac2051829 0x8146a84263840a 0x2a461028a909aa3) (w 0x1fa2102c2051111 0xcbc60148898506 0x222633888889b53 0x2b426d5c00b0fcd)) (q (w 0x1f6a6d6ca010642 0x20726d7c00b0022 0x443d84db199f6 0x19642f98a509b67) (w 0x4400787de9b6b 0x75c0014db78016 0x36ee31886a29b73 0x2e640b9816f1029))))) (q (q (q (q (w 0x26fe4df8b689733 0x1aa45e685ef05e9 0xca26dec32f04ea 0x3c6d54dbf8baa) (w 0x69c48b4dab8022 0x16940d38820922f 0x2c00887849b83 0x370e62f8b648f0b)) (q (w 0xc346e2c33319bd 0x372629b85469b8f 0x372e3178287120d 0x1a7430f85f914a1) (w 0x373629786770d36 0x2b4c5c2892f094d 0x24be56883f5063e 0x36ce005800f1b65))) (q (q (w 0x373e1998331040d 0x218e195886316a9 0x16945aac5d10aa5 0x374e29b85489ba3) (w 0x32926eac3110d39 0xc446e64dd78b62 0x37666e389ce9b9b 0x34b26edc2af1195)) (q (w 0x10c46964ddd88e2 0x426b847115a2 0x377e1f684fb1a5b 0xe00189691bb5) (w 0x261c055c0ab03c5 0x1fec3a086f313ca 0x19843fe87f30fe2 0x377c00080031b72)))) (q (q (q (w 0x1fcc2098c3a8007 0x377421886610e42 0x135c23880031877 0x2b42001c00107da) (w 0x37745fd8431029e 0xfb426b800309fa 0x11c461d40038002 0xa61dc3ed09ae)) (q (w 0x1ac446540038a06 0x377e67d88249bb7 0x19843fe86f31019 0x22f46f1c7631bc3) (w 0x197c25084890a06 0x1ac445840038006 0x379e04680a09bcb 0x1826f4c9e51919))) (q (q (w 0x54c1b58373006a 0x3640f184a701b6 0x135c6c88ad10db6 0x11c424784fb09e6) (w 0x37ae1758dac80c3 0x37b612f826b040d 0x27944c380ab11ad 0x1fc43fd87410de6)) (q (w 0x242433087fd0fe6 0x2182281cdb90a06 0x2b426f7c17102fa 0xfb426b84fb0ece) (w 0x135e33085030a2a 0x135c1aa8691191d 0x30ea001c00307da 0x279466b85030a2a)))))))) (q (q (q (q (q (q (q (w 0xe00186610fe6 0x27944c380610779 0x1fcc3f887830de6 0xfb46dc86610ffa) (w 0xc28885030a2a 0x140c28a8d2c8007 0xef61f6800309fa 0xef41f6c14f17f5)) (q (w 0x5a440f40038006 0xe0018c18877b 0x1a8a1f3c5b107cd 0x17bc6ea44d78876) (w 0x17bc30645038bf2 0x1e0e33b8c1a8ecf 0x2b5a60dc079071d 0x1a6a61dc6590bea))) (q (q (w 0x137a66bc64b061a 0x16c430644df8cde 0x368c6e6466f88ca 0x179c13586089a5b) (w 0x3c3c24dd58b3a 0x36be0078dae8f0b 0x355a0e4c2310391 0xdac0f14d5786da)) (q (w 0x115c2974df1891e 0xe5c59084a29be7 0x17443238d9e9beb 0x67a6cfcc810b4a) (w 0x23740014df78422 0x20cc00c83c29bf3 0x1ad424780db12d2 0x27943bd8987050a)))) (q (q (q (w 0x1fc46ee87410de6 0x198447a87fd0fe6 0xfcc2de8471055e 0x36e445389150b76) (w 0x30646fc80031186 0x19846a687f08787 0xbb43ca43f384fa 0x23722ddcb1109fe)) (q (w 0x11c400183c307e6 0xcac4ef8b688007 0xcae1df88c111fe 0x2a021e1c36507c9) (w 0x104c39043f39bd2 0x1dee0d38a488b7b 0x123a3cac5eb0ae5 0x29dc57b48338e0e))) (q (q (w 0x2afc68b4915840e 0x277e1b5847100b6 0x43255fc17b1a65 0x86453b410d88e2) (w 0x9ce139883495ef 0x2c4260ccc9d094d 0x32760af8acd959a 0x377642a8db988e2)) (q (w 0x37a642a815f159d 0x37e627a8a1310a9 0x26fe23889bf1501 0x27943788a6103c5) (w 0x1542540c73b0e7e 0x81a6fdc5d10b4a 0x363c3b745dd8bba 0x1dbe23883970792))))) (q (q (q (q (w 0x158c1e485e31505 0x2b142534a83872e 0x1bc453080d901b6 0x37f60af810c958b) (w 0x15542a8802d1915 0xe7c0e282ac805b 0x2b1439f8b84855b 0x13cc5674c8b8d96)) (q (w 0x23fc5908b689bff 0x1242590c8b71182 0x380642e8491865e 0x289c24780170e0d) (w 0xfd436d8c8b06e6 0xab429b84fb1b22 0x17c4337401788e2 0x175c6f682071006))) (q (q (w 0x1a6c34e867b0cf2 0x1c1e2d88465147a 0x322c01c873f0555 0x1b740af8ac9158a) (w 0xdc41b983f50e42 0x96443946dd88e2 0x134455f883513be 0x256425084891262)) (q (w 0x2d0a4efc0031bba 0x19bc10c825f14ee 0x2b162d884650bce 0x11c400b839d19c5) (w 0xe745644ce389d6 0x55418f80171c07 0x2b144b58ae110e6 0x377427589df077e)))) (q (q (q (w 0x23e40eb84a10912 0xacc4ac8963055e 0xdac4984e058006 0x37b42f78dfd0cde) (w 0x25d417d830d10aa 0x26d44bb8677137a 0x258c15788f91c0a 0x25d600182b312b2)) (q (w 0xaac5c280330db1 0x1ba40b3874101b6 0x25e461187c10f4a 0x1b662d981848067) (w 0x2d92702c24718a5 0x17644f64c439886 0x14dc23883f29c0f 0x382600188e087e7))) (q (q (w 0x363c3744e0b8566 0x2fd63468bf49c1b 0xdac29b83f3191a 0xdcc288803287e7) (w 0x42758ce3002e 0xc3c3834017863e 0x24ba019c977136a 0x37f427684fd06e6)) (q (w 0x10c400084711bd2 0x261c4c687c11592 0x21540af80d90dd2 0x14e42cb802c861f) (w 0x13b6498839712d6 0x6dc1c88bc312d5 0x261c55d84a716d2 0x37443986e9063e)))))) (q (q (q (q (q (w 0x14b40b3805b02e2 0x258c55f85a5106a 0x122449889df09a2 0x37744ac84710942) (w 0x55456747078006 0x21ca4efc471125f 0x12244ba8ae1125e 0x377400084710942)) (q (w 0xc4ac82af11f2 0x2741298722925f 0x6c0e182830dc2 0x2b4c40386ef0032) (w 0x43454080d91916 0xfd436d878b089a 0x14444878d910e3a 0xc7c0aa800108e2))) (q (q (w 0x6e6a984eb09f6 0x2762f7825f1689 0x5ec41a801b159d 0x11c425084890ec6) (w 0x3774439815512b2 0xdf42a9401b91f2 0xab400d43f58ba6 0x14f45708873063e)) (q (w 0xefc562896b125e 0x12842448ddd0e0e 0x23e44ac81d708e2 0x81a00dc003055e) (w 0xc3452482a3050e 0x13b46d185390b2e 0x258c1cb81a912d6 0x2154187815f1592)))) (q (q (q (w 0x122449886771426 0x37f2156c977136a 0x258c0d48dd106ca 0x25640198855061e) (w 0x2ce2019c2ad12ee 0xab633b809d061a 0xabc47c801b0065 0x23e200dc0031c16)) (q (w 0xc3598033855e 0x13b61988dec861f 0x19dc6fc816b159d 0x6c187897708e2) (w 0x6e00180330006 0x1e7a019c68d0a89 0xacc00d430f97ea 0x165e0ae8ace8037))) (q (q (w 0x2a1a36dc2b51161 0xbd4182878b8bde 0x25d62858e00925f 0x5c442e801713bd) (w 0x327441f40178a66 0x22dc2328016936b 0x199c4e488c107e6 0x1acc45e88c70c46)) (q (w 0x5e2388003136a 0x14dc4df830f16d1 0x30f4460430f88e2 0x22dc546830f07e7) (w 0x22fc00b8c630996 0x22f400188c70ca6 0xf3a00bc8c90d66 0x33ec221881b00b6))))) (q (q (q (q (w 0x1e843b9830f8a5e 0x206a333c47116d2 0x5ec06e89bf80b6 0x1bcc33389df829a) (w 0x230447f8b690f4a 0x132c45b8471136a 0x22bc00b864118c6 0x1acc45e85af03ae)) (q (w 0x231c46482b51162 0x5c2b6801b0006 0xad445788b10b5e 0xc00d88c703ae) (w 0x183413b881a802f 0x1dbc2f1805b0886 0x11c4460832b1642 0x22dc00188c70b5e))) (q (q (w 0x110c29a8aa88657 0x220c30687950722 0xc446f68a910bd6 0x199e32a85af05fa) (w 0x1dbe1038a910f29 0x199c34d86310cf6 0x19545be85c70bb2 0x2a346fe883f0656)) (q (w 0x231c2d7863f117e 0xa9a195c8b70006 0x1e843a087d3045e 0xcaa117cb690f4a) (w 0x318c5dd84cb0a7a 0x231c2d7863f0d06 0xcae001801b002e 0x1a6c3298bc50621)))) (q (q (q (w 0xc463863f0cee 0x20fc27a8ace8ccf 0x5ac45e84710cce 0x6c00b832b117a) (w 0xc00d88c70db6 0xc642f1822e802f 0x6e3298ca114a2 0x8be23889d316d1)) (q (w 0xa443c8432b86d6 0xf92148c48f144e 0x1e640f1466786fa 0x1cb439a89870de2) (w 0x155236dc98303c7 0x1823d0c61f0c56 0x20c450040618862 0x220e18d831d1432))) (q (q (w 0x26d627d84eb1401 0x1d2a29fc53f091d 0x292615489d38462 0x1acc4bb4a91933a) (w 0xefc38388e0958b 0x113404c47078006 0x20d401b803500e6 0x1b1436f87891062)) (q (w 0x364438d8a5702f6 0xa0428884a70ec6 0xa6414a801d1336 0x28645ba89870dc2) (w 0x1ba437784fb09d6 0x55406c8acf0dd6 0x327442a8ae110e6 0x246c23884a10912))))))) (q (q (q (q (q (q (w 0x5c383895905c6 0xc47c89770006 0xc4bb88f90d66 0xde0a98834806b) (w 0x1ce27f814f159d 0x26627f805b01ad 0x5f40bf8855106a 0xc238852d029a)) (q (w 0x122425083bf09a2 0x1b7e16a8982889b 0x1c1e13a8bab11c2 0x5340b98cd31069) (w 0x1e6c36a86f30e0e 0x25642798471091a 0x1c6e0018017089a 0x1a8406b83c50a49))) (q (q (w 0x1c6c439850b02ae 0x1e444f289870f6e 0x11344ac84f3091a 0x1d8a1e2c00308e2) (w 0x2152226c4a10912 0x11340a6817d159a 0x1174307444d88e2 0x1bcc40687068e37)) (q (w 0x11c4246879b0daa 0x25dc226895909e6 0xe440268bb88e0f 0x55c35080d70a4a) (w 0x1edc38388730a16 0x12343c889e5130e 0x11344ac84cf09e6 0x12241e289310b62)))) (q (q (q (w 0xc4bb84710942 0x34f201ac017006a 0x2bc4567879b025a 0x27d21e2c471091a) (w 0x1c1e474844d8996 0x2d7a3c4c3911af9 0x171c54188db1baa 0x1dc43e78619144a)) (q (w 0x236454788f70dfe 0x236a3dbc3bf08e2 0x1e265b484a70f12 0x1bcc06c81671b61) (w 0x1edc23887890f4a 0xdac0f147b78b5e 0x9f437fc9830dfe 0xd400084710f6e))) (q (q (w 0x18424647b7802e 0x1bc43cc84a712f2 0x1863968735130e 0xb8c3db88d11306) (w 0x5c00081d708e2 0x1bfa3dbc035089a 0x23ca37fc27d08e2 0xcac33e88319686)) (q (w 0x28964c488f11746 0x289429e8a811521 0x9f437f82eb19da 0x11343db88e91196) (w 0x16bc00b81290002 0x55406c47b7806a 0x261c3c48a8e944b 0x36437586e916ea))))) (q (q (q (q (w 0xefc37f885f02aa 0x23423c4c00108e2 0x11344334a57889a 0xb8c3c48a5716c6) (w 0x23cc29a89c894af 0x23c4534832b0522 0x37d2148c3bf08e2 0x23cc0cf805706da)) (q (w 0x1c8c2018709121e 0xaa419181b70dca 0x78c54089f7133a 0xbac34582910a7a) (w 0x75c23886ff05ba 0x5c1e284fb04fa 0x232c4308707033f 0x5c3db800114ae))) (q (q (w 0x20720f1c0350b5e 0x11c437f88410132 0xc641a140998002 0x37c08886a7012e) (w 0x1d6c37987010c42 0x13fc265879b18c6 0x210440e88d11622 0x260a04bc2e30ca6)) (q (w 0x25c088c0d90e5e 0x25e23882e30132 0x5d404b8acd1085 0x5342d7847102e2) (w 0x44466688d0812f 0x5c17187890133 0x262148c0350b5e 0x13ac19185111bd6)))) (q (q (q (w 0x264c3e0819f09f6 0x239443088cb159e 0x78c0a680970522 0x145401a801708e2) (w 0x1341c883e4812f 0x67e67d88368133 0xe4c34c41e382ce 0x1f04567831d06ce)) (q (w 0x78c4c9810d1592 0x24cc37f82df05ae 0x78e48f8471089a 0x215c3758a191355) (w 0x78c0a6817101b2 0x201a0f1c8e304fa 0x2634471829184fa 0x21d40aa80d90dd2))) (q (q (w 0x5c04b88fb03c6 0x2cb42534097806a 0x1820f1c9870552 0x1acc4a9406188e2) (w 0xe4e359895086cf 0x183a345c64118c5 0x1844c146998baa 0x75c17186b311ae)) (q (w 0x1860008097002e 0x2bc237fc2eb13a5 0x23bc2798dff0a3a 0x18604b847100c2) (w 0x220a3adc50b1aa5 0x1bac1b884310a0a 0x43456487c11326 0x5c48f88e301b2)))))) (q (q (q (q (q (w 0x1844ad88fb02d6 0xc742e04789812e 0x10c428282df05ae 0x1f0436d8993159e) (w 0x5ac3c488e31592 0x1844ad891f11f6 0xad400b8471012e 0xe746a24035806a)) (q (w 0x5c42264061873e 0x9a412e8206812f 0x406080897884bb 0x9a60e2839f14f1) (w 0x2b5a1cfc5d9040d 0x170632c85f50666 0x37ea3c4c3111379 0x1ede3238c810c62))) (q (q (w 0xbf41888ded015d 0x5246f6835a9107 0xd6e2d285d11106 0x220e28785110b79) (w 0x16f252bc08112c5 0x2b3c26a85bd8862 0x59c401810d1592 0x134441a845b08a6)) (q (w 0x122412c88a90a5e 0x246c34184710942 0x2a0e4ac8171020e 0x1e94548c6d51305) (w 0x1f044bc81010672 0x9f465f433984fa 0x32bc5418872959b 0x2a0e56688550672)))) (q (q (q (w 0x286439282df1305 0x1bac658831b063a 0x1e4c2848993159e 0xce454182df82d6) (w 0x246c01a84711c12 0x1a6a590c0170006 0x19e418480ef0eee 0x2cb617489828eef)) (q (w 0x2b3c209843115a1 0x21540ae810d1592 0x114c40184d50eee 0x14bc268883508b6) (w 0x1284244852d1152 0x5dc094891b08e2 0xc64537445392b2 0x22a401b810c8eef))) (q (q (w 0x1224083817d1106 0x4364ac891b0942 0xc8c50c8b2d0e45 0x264c375890f0642) (w 0x21540a78c5509fa 0x114c43983c5021a 0xbc2086c91b0d06 0x42c15f82118422)) (q (w 0xaa44c189f70462 0x4043d287410daa 0x4343e0897915e2 0xd434188e104fa) (w 0xc59088f9002e 0x13d40b08ace8217 0x142c6de8872878b 0xc64139835088a7))))) (q (q (q (q (w 0x1f04080814d02d2 0xf1442a830908a6 0x23e408588e104fa 0x5c00184711642) (w 0x1b40434101806a 0x42e37480d8810f 0x2362139cbef11b5 0xd4139832b0102)) (q (w 0x220e62986a684e7 0x235c46886530db1 0xc4434d46d98c7e 0x19dc62f88829153) (w 0x194c36c875b10be 0xd4080863f04e6 0x1b661998c5284e7 0xce4000847105bd))) (q (q (w 0x32ac2de84a685bf 0x2794530848f091a 0xc644ce873b0e7e 0x2b3416f865316f2) (w 0x11c413980010672 0x40401a8683002e 0x1a6c36a86de802f 0xd623884a50f4a)) (q (w 0x1a9a139c0070715 0x194c19cc6a31c0a 0x28822dec63f0cee 0x47a3adc19306d6) (w 0x112c5a44883804e 0x16642d0895c9443 0x8161a28204965b 0x90c4584b45937a)))) (q (q (q (w 0x2d7e0b48a8a9693 0x206a5bec1570f81 0x18645134bb996be 0x64c4fb475b8eb6) (w 0x2f1639d8a811432 0x1d6a5fac59f0309 0x355a3adc19306d6 0xac44574c3d86aa)) (q (w 0x9f45e282a89917 0xa640c3879c978b 0x6162d38184830f 0x320a1c7c38f07c9) (w 0x1e7633b869715be 0x27944fb8541091d 0x25e43d2879f0daa 0x132c468454188e2))) (q (q (w 0x1cbc06d4c8d91ae 0x32c60bb885a993b 0x2f7a65fc5e90c19 0x26f2671c35105a6) (w 0x20ec2fa8d3d8fa2 0x17d63238b8b0652 0x1f0c1c58307133d 0x16442a78551005e)) (q (w 0x1f0e29c86470ba2 0x179c6418adf0c11 0x6c42aa483b990e 0x6c45274adf8706) (w 0x305422a860e8363 0x153c33c8bdf06fa 0x162c4a84c158aa2 0x17ac3e84d459142))))))))) (q (q (q (q (q (q (q (q (w 0x2a9e3238aa69aaf 0x2ce40a486311829 0x20ea0a4c5d10c8e 0x2f7c5034c158af6) (w 0x174459c82f70fa2 0x35f633b857b193e 0xc0c0d84da3914a 0x17443e185510a9e)) (q (w 0x7cc45186470a72 0x293c2a741b18af6 0x14e46fd85d10356 0x1ed455747c38c8e) (w 0x219c0a4886e8f6b 0x2abe2cd883a949f 0x43422983c510a9 0x25ac5578930821b))) (q (q (w 0xabc45544538b7a 0xc1c1948c3a9b7b 0x191c4b14c3b8fa2 0x37565f988349ba3) (w 0x2f1647081bf1789 0x16f448d896f118e 0x5262d181489bbb 0x231a6eec9d11bb9)) (q (w 0x15046e84deb855e 0x404238810d006a 0x23846f5803592de 0x16f46ee88ab0cee) (w 0x1194161410188a6 0xd601a88e0821b 0xb0e468814911b1 0x16140eb8c151b45)))) (q (q (q (w 0x5341a844538006 0x2c007878c8a83 0x20ec4604c158022 0x234455788da9b47) (w 0x37ae0a68bb49bbb 0x37d64fb8df71305 0x187c59b4df78e12 0x37e634e85d9137a)) (q (w 0x38064b385f512bd 0x19dc4ce83191a49 0x257c36d88be9a4b 0x1cbc14c46db8002) (w 0x15f42bd8da29c0b 0x1bc43cc80aa9b47 0x1cd44c689871a9a 0x11c413e89830e5a))) (q (q (w 0x46d18ddd0157 0x22f26d1c0030afa 0x22dc41f83c5013a 0x436d80ab1122) (w 0xc243e88da308e2 0x281a1e2c2d50606 0x27c46eec8d90ba2 0x1f446d183c51126)) (q (w 0xb5422980030af6 0x4046fc830305ee 0xf162c6875a8203 0x114e3e18d570c11) (w 0x29c446089b104ea 0x114a3adc57b0d06 0x9d446c88db0ba2 0x11c41b5883288a7))))) (q (q (q (q (w 0x2f144b547c380be 0x11c41e289630bea 0xf16463891b12de 0x231c1e280351155) (w 0x276c4b540358cee 0x11c43e189630bea 0x16f401a8dbd00be 0x2a0469240358202)) (q (w 0x160c3ad80011c02 0xc2c4858f0362 0x122408083bf006a 0xf142bd8452878b) (w 0x163c2c481b10b06 0xd40018101077e 0x405543c58912 0xf1416a84530157))) (q (q (w 0x6c42c1857b0eb6 0x4041df858f0b12 0xabc24480350006 0xc2c785890362) (w 0x122408083bf006a 0x19dc2be8830806b 0xd42de88f90006 0xd601a86831b3a)) (q (w 0x32fa080c6590edd 0x175c30741b188aa 0x16642cd8930878b 0x17d6132860c88a7) (w 0x13923adc265161d 0x189431080f381e6 0x20c619b82b68edf 0x213a419c5811b91)))) (q (q (q (w 0xe4455449b182be 0x2e924edc4430b8e 0x18c43638551133e 0x16842e8863f1672) (w 0x27c62c88c94933f 0x3082587c65517e9 0x17725e2c05902ce 0xc4434d869d0cf6)) (q (w 0x2fd616283128bbb 0xa4a26ec4dd01cd 0x6ec0f24c95831a 0x32fe25c8d8a8377) (w 0x12aa1fac5a307e9 0x160452f44ab8c82 0x336e3278cda94bf 0x37ea0c2c6410309))) (q (q (w 0x193c56f4d258c8e 0x33e62cd8cf895bf 0x34125b5c35916d5 0xd541bb4d0588ee) (w 0xdde2c28d7686ab 0x24526abc4bd1ad9 0x191c2ee491585f2 0xf5632883d48bbb)) (q (w 0x2f9a6b0c3571ac1 0xd5c0304be786ae 0x8ae0e1822a80c3 0x7823a2c32f0e89) (w 0x336c0f741e18326 0x158e2bf856283df 0x24ba1e6c36b0799 0x18fc587492f8612)))))) (q (q (q (q (q (w 0x35b637988e699b7 0x132c69b4d8b8f36 0xcc61988b2e9b47 0x334a597c38b0aa5) (w 0x97c3074dbd82ce 0x28c438b81e09b93 0x25bc16f88e083c3 0x16f44ac85bd006a)) (q (w 0xd454188e085bf 0x231c16f851512de 0x15fc52b42df8b7a 0x13b43544a5792d6) (w 0x1e22276c5ed0582 0x168c4f34a839b8a 0x37e6620856893cf 0xd46ec8d5310e5))) (q (q (w 0x2b4a6a9c5bd05be 0x3764439815513c2 0xd45a1896b037e 0x16f416f88e10cee) (w 0x17041988c829bf7 0x376416f43318cee 0x37a436e8dfc8b83 0x284c156885512c6)) (q (w 0x144418f850b12b2 0x354c2e088730a1e 0x246c23886831262 0x22ac16f88e10cee) (w 0x16f44b780351bf6 0xab45a18a56855b 0x25bc6fd88ab1642 0xab633b80350b7a)))) (q (q (q (w 0xb7e60c861914f1 0x440078b6510c9 0x29442f685ef0016 0x219a2e0c50b0ca6) (w 0x179432986771b86 0x295e12084028dbb 0x17cc63d4b219906 0x14ba60cc5390b26)) (q (w 0xb1419a4c7b82e2 0x37a63ff889a9aa7 0x327c451857d1149 0x22842c289529bf7) (w 0xd419b82bc9c03 0x228a704c2ad0cbe 0x1ffe3ff8de90b12 0x37a66f682010201))) (q (q (w 0x382e45f857d1181 0x1ad44f7c9ef12a5 0x2fbc15680350006 0x5c456688529c1f) (w 0x236c49584650a5e 0xc01a85890afa 0xcec1534e11855a 0x9f44af86db1502)) (q (w 0x382c0008e1111b2 0xab401a800317de 0x32bc43846db9c1e 0xd4001857d11b6) (w 0x32bc46c4e11855a 0x382c36d8e1110de 0xab401a800317de 0xcc442f46db8102))))) (q (q (q (q (w 0x38462be88508663 0x1744001857b140d 0x2ce417d8ded061a 0xab40d48d250c62) (w 0x281e7048e0f0db6 0x192c1868b93040d 0x16242be892a9727 0x24a42c1895c9a4b)) (q (w 0x38445144d259a4a 0x376403681809453 0xd941c887630f56 0x28a40af8dfd1592) (w 0x1a0c25086771426 0xcdc2bd865f0912 0xd450386db1c12 0xab40018bef1a4a))) (q (q (w 0x440058362806b 0x6a43db47ab801e 0xd670486db006a 0x22fa36dc1931595) (w 0x249a3dbc8910b1a 0x64c56d4a0793ae 0x25ec0c34a1380be 0x3620c3c1931432)) (q (w 0x3624ccc4791332 0x336c49b497d92fa 0x5342964a29927e 0x167c5268a2895b7) (w 0x125a514c65513fa 0x336e1c48ab70056 0x192433b88471341 0x14e42ca89d8908f)))) (q (q (q (w 0x37f611f82068b2b 0x2ade29c81ab156d 0x3282704c0bb1239 0x1ba44c6899d0632) (w 0xbde17b8bde9c1f 0x384632a859f1499 0x12a2205c40b1401 0x2832709c2a90072)) (q (w 0x19244544a0d8c92 0x37be6f788429153 0xd7270ac1930b85 0xe241c2800f0022) (w 0x441b0849c9c2f 0x30a6007800b1852 0xe66028839912fd 0x9f40c9818d0305))) (q (q (w 0x121c00841838002 0x386e23c84a49c33 0x22d2044c0890141 0x270c14c438d871a) (w 0x387613e8d949387 0x1f5270fca191a9d 0xba44e94e21837e 0x26344c1899d0552)) (q (w 0x36437586e91432 0x387c39d4e2384fa 0xa52713c27d1c4b 0xc8c190872505d2) (w 0x1bac3748a191846 0x1c96285827d18aa 0x1c9419282bf0529 0x26344ce82a90462))))))) (q (q (q (q (q (q (w 0x36437586e91432 0x1d1c0b088e104fa 0x1adc42a880f1026 0x25bc34183371a5e) (w 0x1ade3748a24857f 0x142c392c31f1846 0x204e13e8cbc8e8f 0x21cc4098a8310a9)) (q (w 0x19dc50686490e8e 0x200a409c8f911c2 0x1aa431685ed09ca 0x28364f9867716f2) (w 0x293a15fc2bf1025 0xaa416a855f0d42 0x28644c689871306 0x1ba42bd857d0b06))) (q (q (w 0x58406c8bfb0dd6 0x15f45fd481384fa 0x2ce465ec851149f 0x55c088867705aa) (w 0x204e69788131072 0xb6c70983230e1d 0x261c61187d505d2 0x31543748111131a)) (q (w 0x21c4429850b02a2 0x34bc409827d12ce 0x16140df8d188e1f 0xfb4429481384fa) (w 0x1c3c4098d7d10e2 0x15f44af470f9a5e 0x388c16a89671672 0x20e60b08bfb0222)))) (q (q (q (w 0x32f669780811979 0x1f444e2c08d1389 0x5340b48351102a 0x1d0415481b7197a) (w 0x21442be86610ffa 0x34bc13e82750102 0x214c409883d065e 0x4a469786771072)) (q (w 0xb54088470f8e1e 0x2fec2be88f11672 0x3e4189481582ae 0x18b427288470d36) (w 0x192468686a71746 0x19dc4f98dc51152 0x20544308dc518a6 0xa3c324870f11e6))) (q (q (w 0xfb4420470f8cee 0xb0c6ee87d0902b 0x9d42bd857d0b06 0x266c67842c3902a) (w 0x1fc44c387fd0daa 0x20563248661137a 0x20542c2857d138d 0xd4341850b0586)) (q (w 0x1c3c46d885f1a5e 0x26f46e287d08587 0x232c16188158c92 0xafc35a8bef0e1e) (w 0xb0e14782ba857f 0x28644c3899b0529 0x1c3e06c86eb0dd2 0x1baa41cc6170945))))) (q (q (q (q (w 0x55c06c499b830e 0x81c1638a0c938f 0x19dc324884718a6 0x2047058bfa941b) (w 0xc0c42e883f02a2 0x26f4324879d1a5e 0x2f9265ec2bf0c92 0x1ff43f88741130e)) (q (w 0xdbc0024be58cc2 0x210c0a88a4e800b 0x3674458886103de 0x162c5f24a4f8d06) (w 0x35441c8897c97cb 0x23c45f288950b3a 0x23cc6418b210632 0xbec18685ef149e))) (q (q (w 0x210c0a8850b0bca 0x273c43088b103de 0xafc65e88cb1162 0x35243304a4f8d6a) (w 0x205640a8a4e9643 0x293c40a8dd91161 0x42a40ac2bf0d6a 0x1e74455896b1c42)) (q (w 0x293e4708649055e 0x252e4c689871295 0x1c96470872510e5 0x2f9641a805b1261) (w 0x21cc285872511f1 0x21cc0a8850b149e 0xafc46381ef10aa 0x1040454725902a)))) (q (q (q (w 0x20546ec88c68117 0x2d1215fc725057e 0xca2392c6530c92 0x205632982051c0e) (w 0x2de2392c725057d 0x241a527cd551aa6 0x1a6c3298a4f05fa 0x1c9415f86770c92)) (q (w 0x7f40ff83348e4b 0x19246298ca0949f 0x32f63298d010cee 0x1b62392c725057e) (w 0x305c24a46d98cee 0x33c632486971996 0x9f40c98a0b1065 0x34663978d4e9417))) (q (q (w 0x23426a4c5ad1499 0x353a6a9c85f19aa 0x365265cc1611972 0x1f145734d558daa) (w 0x381406f47c595c6 0x42e3ea810a9afb 0x18a4316866319e1 0x1b4636883ce8cc7)) (q (w 0x9f41708a1d0f25 0x367c33c8e16943b 0x36761ad8cf19902 0x29e415486171bf1) (w 0x266e4cd88e69b3f 0x161c6cf861b0035 0x2e4a00dc397037e 0xe5c4be4ddd8482)))))) (q (q (q (q (q (w 0x142c6e1885a9bf3 0x194c33b801b1bf2 0xac40f78ab90bca 0x1b763a386dc8037) (w 0x90c3298d490036 0x229200dc6490562 0x11fc207474797de 0xa9c2e0827b134e)) (q (w 0x263465083191846 0x1d1c02f80dd0dd2 0x17944f986530cee 0x192415881ef1572) (w 0x17060038c66881f 0x194c6a4840f0db9 0x6c32482b10486 0x370c6a9401b8102))) (q (q (w 0x179432986771126 0xe446ee8bc2881f 0x166464183311302 0x224c46d88d100be) (w 0x17946a4801b081e 0x2aea00dc6490ca6 0x367a198c0dd067a 0x1c9216fc2df0c36)) (q (w 0x2dea00dc2bf0036 0x178c155833d9882 0x6fc6508d410632 0x90e1588242881f) (w 0xafc00d82b30e49 0xafe1a6852c8037 0x263436c880710d9 0xa4c4a9872d1906)))) (q (q (q (w 0x171c46b827d1416 0x64c47786491342 0x297236ec2d5117a 0x17c68b472599d6) (w 0x29760df8ae28e8f 0xaf615e89d10575 0x16340ca836f0a91 0x226413e88d6832b)) (q (w 0x1e744de89ef05aa 0xabc3248959117a 0x35061978d0c8a93 0x152600d85490579) (w 0x4041d7863707a9 0x16244f78d51124e 0x17bc0af8bfb0af6 0x7bc5c982fb109e))) (q (q (w 0x1924423869b0572 0x2564477867712a2 0xf5600d82bd0a92 0x1dec6f680af040d) (w 0x16942e886310cf6 0x8c1628dec815f 0x2ce42f686070c12 0x17442d28cf1015e)) (q (w 0xf5615e83d5015f 0x15263248ce11a79 0x192424f85d71851 0x1d04462467b8812) (w 0x19842f787fd0d52 0x2d0c1638d25040e 0x22623bdc47f07de 0x1dec4cb8c150b12))))) (q (q (q (q (w 0xc3a3bdc2d504fa 0x1dd447f83130226 0xfbc3fd8b43058e 0x22dc6d5866108fe) (w 0x26f4423877b14e2 0xc3e324867713e6 0xc3a3bdc2d516c5 0x16c68b430f952e)) (q (w 0x36344688db10de6 0x41c08987fd10be 0x81c18986611b8a 0xfbc5a182c71a4a) (w 0x19244de867708fe 0x2a5c4f98daf108e 0x2f4633430f861e 0x11fc1f780fd0012))) (q (q (w 0x16244b488648627 0x3054005800f0022 0x37641898ba3132e 0x80c0f7864913e6) (w 0x19ba462c5e51726 0x2e4c12f88c50bde 0x1ff2187c30f0bca 0xeea462c6611522)) (q (w 0x2fd422081190b82 0x1aa46f98c53048a 0x17b4423862d0cb2 0x192433b89bd0b6e) (w 0x16de250845707ee 0x914220808b0775 0x37643548df30302 0x17c422b840107ee)))) (q (q (q (w 0x18342ce85e51726 0x22e5c9825f0be2 0x7bc2f284570942 0xe322e0ca970b6e) (w 0xc3a1c6c6491992 0x7bc189430f8b82 0x28341638dc50572 0x26f4401847f07de)) (q (w 0xf54187864913e6 0xf5454b8549057a 0xf542a485b7061f 0x7bc2f2808a8627) (w 0x152415e84a10626 0x2a5c1ea830f08ae 0x22e15e80af07aa 0xb7a057c1bf05bd))) (q (q (w 0x2eca0f7c1bf072e 0x362458582bd8632 0x131465342df8fe2 0xc4e05680c6861f) (w 0x22f21eac6531689 0x254445082b11336 0x249c00d808b056a 0x1b7434d45498036)) (q (w 0x345a2dbc6490cee 0x241a2e0cc230dd2 0x1a6c65e85b705f6 0x254432486770ca6) (w 0x6fc4a945b79142 0x6c2db808a8dbb 0x21b43bd88bc8b6f 0x19dc65e82b30d36)))))))) (q (q (q (q (q (q (q (w 0x22c00d88ef0c92 0x235c2a485b70ef7 0x383c06c45498036 0x2b6447345b782be) (w 0xac415a821a908f 0x18c4662496991de 0x174464089fb0436 0x152410dc6490b42)) (q (w 0xacc45e499b8116 0xd6c2dbc84f0b6e 0x25a44cd8cf111ae 0xd6e2a4801b0116) (w 0x6fc2a4ce270551 0x22f4506c27d1337 0x28a44a988a10562 0xad446b80350cbe))) (q (q (w 0x18b43248c649453 0x13243248d490c52 0xd6c4a88a29056e 0x2752514c01b0116) (w 0xd6c2648a290b66 0x17443634a298116 0xdfc2d38a4d0c56 0x22c324835b1452)) (q (w 0xad43bd88d686b7 0x22c00d858d1142 0x25a44a845a786b6 0x16dc6ce821a8ef7) (w 0x254410d88d70ef6 0x86e045801b0b4e 0x249c2bd84c913a9 0x22c00d835b0436)))) (q (q (q (w 0x175c319838c8437 0xafc1adc69d0d36 0x1454442bf8c92 0x20441cb86730382) (w 0x23cc38a87710f3e 0x1a0c0ad81870d7a 0x131c32f801b0c92 0x64c472808b0436)) (q (w 0xafc44a88b111d2 0x6e045821b098e 0x1a6c60b86331169 0x61e14f80c50d3a) (w 0x20c404582430035 0x706490867a8037 0x6c0e08649030d 0x6e045821b098e))) (q (q (w 0x1dcc60984430a51 0x2b6c02f80df0dde 0x198c3358b2d072e 0x228c49484c70c92) (w 0x16bc045821b0036 0x131c32486630cd6 0x275a00dc08b0436 0x6c2d08c810c52)) (q (w 0x198a00dc08b0436 0x15ec4eb86291902 0x6e045821b0036 0x86a045c7d50dd1) (w 0x138200dc01b152e 0x24ec4698a5d0d9a 0x6c01a889d0f3a 0x70652e88d2830f))))) (q (q (q (q (w 0x320c18c899d11a5 0x1d0451881c11276 0x27fc69887fd0fe2 0x6c01a889d030e) (w 0x70616f8660830f 0x1e7449d83970b12 0x6c01a86b511d6 0x86e00d803511a6)) (q (w 0x28c42b185e314a1 0x90e2c486610fe2 0x169e49d859d1075 0x61c10d861f0486) (w 0xd400d86b511d6 0x24fc4fe83d4830f 0x90e266815a8437 0x24e444e858d015d))) (q (q (w 0x234c1cb80350036 0x6c01a89231276 0x24fc4fe84a10486 0x248c49c8937030e) (w 0x2752057c0350036 0x24fc25085af099a 0x248c49c8937030e 0x2be05780350036)) (q (w 0x29740c3cb431275 0x28c400d8035113a 0x19dc2c486610fe2 0x24e449f892311a6) (w 0xf22121c0350036 0x10d42178e1b000a 0x2b8c4ab82350b9e 0x169c1cb85370ac6)))) (q (q (q (w 0x1fec4c38a310eea 0x203c330875d0fe2 0x1a0c19b86b91022 0x162401a801b1202) (w 0x1aa430f86d8800b 0x186c5b443d594a2 0x178c1ea8869100e 0x61c00d80350ac6)) (q (w 0x1fc43a089871462 0x1447586610ffa 0x145400d80350cee 0x6c01a88d30b12) (w 0x24e4491893f0486 0x1605780350036 0xada057cdd910d1 0xe445c74187851e))) (q (q (w 0x1ba42bb898d130e 0x90e55d80dd036e 0x121eac5e51725 0x161c0f740058b7a) (w 0x19dc2d28a0283df 0x1ad447589b304ea 0x169e323853d0d06 0x169e2d382b5127d)) (q (w 0x122dbc4430a65 0x30fc35440058102 0x2dec2f187371172 0x13843fe87f11462) (w 0x2abc49d889d1272 0x234c00d8035000a 0x6c10d80350036 0x17d210dc081006a)))))) (q (q (q (q (q (w 0x103c44e45f58bde 0x234c01a801b1272 0x17d2207c0350036 0x1644138c5308d2) (w 0x179c18c88d30486 0x2274207893b1906 0x2bcc0b5867713fa 0x1ad400283bf127e)) (q (w 0xd410d88eb126e 0x285a207c0810036 0x1340fb83e7005e 0x36641a8814d01ba) (w 0xaa41c88319036e 0x1bcc26782df133a 0x15f433087fd0e82 0x22e4469893b04fa))) (q (q (w 0xabc2d88275155e 0x103c00284a1127e 0xad401a801b1272 0xd449b85a7081e) (w 0x360a1f3c40f0036 0xf7c4a581f70e5a 0x2b5c30688690482 0xc446f685ef1a02)) (q (w 0x9f432982d505fa 0x234c4ea8a1d1096 0xefc57982b31172 0x23ac35a893f000a) (w 0xd449b840f07ce 0x27f433b869b0036 0x24dc1f388eb0d6a 0x43217ec01b006a)))) (q (q (q (w 0x1ff2086c14905ee 0x13841a082f79aaa 0x86c475827d17f6 0x6c01a889d0b16) (w 0x6fc6758ad28683 0x24ec057858b07bf 0x22741a088b917de 0x6c49c821b11d6)) (q (w 0x16f449f40af806a 0x234c01a801b015e 0x2be040801b006a 0xbf432f84a11bc5) (w 0x2fbc49d857d0036 0x86e00d80351272 0x24fc2d984cb13a9 0x1400d80350436))) (q (q (w 0x1604080af05fa 0x7a00dcdcf1a19 0x6c200fc1fd04ca 0x58406c40af8b36) (w 0xd5c1ac84a28363 0x9961268bb48437 0x7a17ec1930531 0x158c4b3401f811a)) (q (w 0x8d463843418b72 0xd042b18ae30e3a 0xf2400c83788683 0x16c42764019879e) (w 0xd661cb82de86af 0xf921bcc76b0e21 0x1821f3c5ab06fe 0x16ac4ec405380a6))))) (q (q (q (q (w 0x107c20e854e881f 0x1f542af84a88947 0x15f447844ed930e 0x160c45b456391e6) (w 0xe5c54d45a79182 0x16ce65888948b57 0x2a7a2dcc36516ad 0x1041f145f588fe)) (q (w 0x23fc16f467b87d6 0xe8e02b83a28d7b 0x71e1cb8673038d 0xeda366c14f01b9) (w 0x1b662b885730096 0x71e4c38a31038d 0x56a388c4bf0959 0x186c513476b911e))) (q (q (w 0x64c2c6836b0da6 0x20c63218d488ef7 0x12b2447c4c31a21 0x14ca480c47d0972) (w 0x17a43fb494b829a 0x255e31284ac8fef 0x1232096c12d01b1 0x6e42df49699496)) (q (w 0x259440089328b7f 0x20e2400c95b1282 0x74241cc42f085a 0x27562b985710096) (w 0xb4e314862f05a5 0x13fc14a87310d29 0x29846f8462985da 0x18be23886f10f32)))) (q (q (q (w 0x3f2398ccdd1621 0x4e405882c70226 0x280e232840893ff 0x171c5544a17927e) (w 0x25ac1b5857f0a6e 0x19741c889630d2e 0x16d42578c810c3e 0x28cc4e581391262)) (q (w 0x19e450b8035129a 0x285e29685290886 0x15fc5e98b271b79 0x20a44a3894506d6) (w 0x180451d88ed124a 0x1a5c2e3815b1902 0x24d250ec6790c7e 0x28743008a3b0812))) (q (q (w 0x19e431f869708ca 0x15fc1cb86d0943b 0x209c02d89b31276 0x1a0c204892302b6) (w 0xab4232863f0886 0x285c31f8697143a 0x5dc294814d0cf2 0x301a156c52d02ea)) (q (w 0x24944a2805b0b12 0x2fa412582069367 0x10042da84af0cba 0x285e4d988288497) (w 0x320430285f90496 0x4e409e813b1396 0x534156800501f2 0x884294852d02ea))))))) (q (q (q (q (w 0x4ee33c86970d36 0x20a42328c811365 0x1433c813b1466 0x14b40ba814d055a) (w 0x11944d9413b8a52 0x139409c84b11052 0x4ec30f86250c8e 0x19e40ba82ad000a)) (q (w 0x4ee296814d0a52 0x3f4257800d0771 0xee209ec2c713fe 0x187c1f8424b8092) (w 0x16d209ec13d0d36 0x44c34d861f172a 0x4ec29684831466 0x285a156c679090e))) (q (q (w 0x5340c082ad006a 0x32044e5813b0a5a 0x606294846b0cf2 0x19742da804919cd) (w 0x10042418a33027a 0x5f409d813d8cf2 0xdac5b646058a5a 0x2514492805b0b12)) (q (w 0x11ac0c086051052 0x14b40a686791902 0x272c01a85290886 0x4ec09e852c8303) (w 0xd3450e413b855a 0x19e431f869b08d6 0x14a4296813b129a 0x14a42328181006a)))) (q (q (q (w 0x6060028934827b 0x4ec09e85291406 0x2fea09dc52908ca 0x21a468d882702a6) (w 0x5c45c08762827b 0x24e209ec65f027a 0x2462156c57d1902 0x24d425f86059902)) (q (w 0x19e409d813d000a 0x9740448404827b 0x16c44f83891052 0xf441528945009a) (w 0x1fec4bd877517a6 0x251c2c186610fe6 0x127422183651a5a 0x45408b85c70a5e))) (q (w 0x139445482c70226 0x12e4492869b0d2e 0x1432484c508fe 0x4ec33c8487027a) (w 0x113 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,66527433515093),(2,2072663),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,6235476935654773530689),(12,6653432566578965862614287772098630),(13,13892944031),(15,62871669679760696973426833),(17,14027448510),(22,604184865318429938479321612437),(25,107599010100150317097918532),(26,16979255381),(27,1116971880478416927),(31,1121523315305422983),(36,1108004270019068039),(39,18790817799),(41,2150190460839210870385625299820553),(48,262474421489161483201370275844),(57,562996688168673309),(58,62871559003799854209179781),(61,9187519004480523280552),(64,2072805),(67,315820256148460409418912161107197832716433),(68,9335065931620251803732),(69,1265563178176536614),(75,1121520015763562653),(76,8560226109437797523465),(78,1031448023216283817),(81,1949907),(85,3210116307782828728360),(87,127007486189744),(89,16779108542),(90,9150634525732254580777),(91,1026920227353051177),(104,14362591383),(105,70126220906302428560302276),(107,414377900465455112),(114,118761551470739),(120,62871706577752443885592712),(121,1126020317460258973),(122,1013428677374107793),(123,436895897662758920),(127,1062977069368484009),(128,8560329705972452130985),(133,423386197419933728),(134,1139536614907257025),(136,32989040255008),(150,153938003746847),(155,135255903707313),(157,139103322202328),(160,9076770979996205637767),(162,7010605009111549714582),(164,1139536613296578748),(173,136905574113496),(177,711654512695975969),(178,7563957791726800871560),(192,139102583947348),(193,51509734915701146394773334972493348868),(194,1121531562515243209),(195,12886278197),(196,1013428677374386333),(202,13134536697924534214661),(206,10773132750418941878276),(207,1135030811893923856),(208,6004316231099598000573751083728900),(216,18791276573),(221,89464348038147043567673352),(224,4464580496829645897783),(227,562163752206666397268494687689722889814020),(228,10847144917140509089798),(237,1071986467646464175),(239,33551602609416438540681262),(240,8621046651157975999391358970568708),(241,68627683438510039505848830281231294514),(243,89464348029149190027550728),(247,463918595274367017),(249,1035937876733272169),(253,1806001728584532012),(256,8781695134059420057773),(258,139104731275453),(259,12483674284),(264,307041168638452088749129244700),(265,8449581680389965119635),(266,13134550210374361653293),(268,130857454665901),(269,188022797295683),(276,13208337187768912715823),(277,108210298305266000844955695),(278,3547168),(279,463918596079820868),(281,1396146124410445839),(283,972894631259349140),(285,126941269622481847775969294),(289,589329584920166268654061879304),(293,609136020532996765652872659143),(300,123709554942109),(305,9298203975272059240620),(306,869298092913451057),(308,3800421137435417001991),(310,106115355779217),(313,954875284611965063),(319,1387177408666705956),(325,9076897086833086128275),(328,1396151622304178207),(333,50583239688224),(342,76473782417491798579273812),(350,909375),(351,76472970819351584565690561),(352,127557242003632),(353,16644374581),(359,1639378441399271468),(360,16510312603),(361,9113547359708362563741),(367,13909313462568936325175),(375,2535603289261842429467073706270749),(376,307041168638452088749129302044),(377,106115557138606),(378,106115557081245),(379,13909299928128272351273),(380,103915996954781),(382,1387164214594281513),(390,139100905971886),(391,123709354008777),(392,139100905914525),(393,810733704968315012),(394,1135012671898681500),(395,34088887443509),(403,106115691282591),(404,12953575596),(405,463926292795531337),(408,31434469634430462828216328),(412,139105000145140),(414,11474370266437979136041),(416,59487618020630001987182269152577003586),(425,80273342496835),(426,30225949719762040749342724),(427,113812943741087),(428,13909313462568936349751),(429,76473561128672742153453756),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,1035951067986968641),(436,107599010100150317097787465),(442,11953868503918762827780),(443,89464975227449398050234376),(444,2679079),(445,1387164214124494853),(448,139102650753183),(453,954875284611965060),(454,76472970778817538450620616),(455,4706083592785844875715963922743428),(457,1026943868732211265),(460,423386198627844103),(463,139104127238318),(464,12027736546106405347334),(465,12101532542244949114885),(466,972895731106570441),(473,188022327394323),(475,963883583378350214),(476,1035941177416278150),(477,1035945575462789254),(478,864770299802419233),(481,8560226109437932273733),(482,1139538263033880752),(485,127557309161648),(486,31133566511758590756855849),(490,16980025518),(495,36573843430016363559985183),(499,69218862422772157221511304),(500,586853704731496090487578239174),(502,66527433056285),(503,14698561690),(504,74357424381469331744735432),(505,1121531559225901108),(506,125907840344228),(508,112709740839044),(510,1396220894757969961),(511,113809252466820),(513,15504023718),(514,120406322233476),(515,89464348029142593159110664),(516,1139531116745236680),(517,507587455961990950708201242668),(519,8449626716386238996644),(520,1603340298196131908),(523,85837127740363342447116317),(524,107598235323386772811522116),(525,130567973429475023482552332),(535,13208337187768711651407),(537,13208332683068297371689),(538,108202698242201286787850313),(547,136903627808916),(550,136904298799264),(551,262472305868950137102397882384),(553,128108607766600),(573,257519336601526065335468851208),(579,137453651599507),(584,137455665160351),(587,118761551593620),(591,1139540462594072724),(593,9003056068993060839629),(597,136904701681880),(599,118761685827734),(602,972895730502197383),(619,137455463948487),(622,10404391531424638009371),(623,126035128804232467466305562),(624,206716307021865),(625,1098997070629601427),(630,15237483539476121313335),(641,139104261644445),(643,125908511531209),(646,15973490847),(652,869299194304921745),(653,31435650307130816536387592),(656,66527433597021),(657,959376134184804486),(661,53332018757661),(669,1387177409069375541),(671,12544240888116390019109),(672,869299194305052705),(676,3726490030009248718886),(677,107598382910851808959569961),(681,1062977070777794724),(684,9187582016384278388788),(689,8486529200182671515712),(691,2398324448454615752712),(693,1076488417469587590),(694,16711999717),(695,136904768676053),(698,8560329705974398263431),(699,1071984270166769830),(714,1040457422299799716),(715,414377900465430545),(723,8486403092796035375156),(724,1121531563521908952),(725,99135754595085519187116073),(729,8301791526421677801502),(730,1108005919353659542),(731,123709554950225),(732,1139540463466086469),(733,37783433354946641343717405),(734,2072825),(735,2150098843603716459575852614696964),(736,28412966787180675398361096),(737,10920940906132697063460),(738,1652879341253935148),(742,1639370194458026028),(743,201218077605934),(750,139103590269085),(752,1135037413527748780),(754,16980025517),(762,120410818732189),(767,8818485025670910410912),(770,76473782417535230362329172),(776,31133566403654604560826376),(782,1062977069368320145),(788,37783433354946639397535773),(791,15827783844637757218882),(817,9335174033409236967624),(819,70126147083295687033012360),(823,1071980419862626473),(825,1540287703248609299),(826,70126147096801536703266948),(829,8560262142083443753095),(832,74357940935341591244529842),(834,123709018349725),(836,1108005919353659527),(837,136904768790744),(844,1044961021591421101),(846,16980476092),(847,136903627808903),(848,1540284404713701407),(852,1949886),(853,9298185943824139460677),(859,27649384479),(862,7647037933447683301783553440145460),(863,1751936540138848260),(864,1121531005711491109),(865,1860031729436409875),(866,1787965337157812228),(867,9187541525778134745284),(868,1823994134176776196),(869,1842008532686258180),(870,153933708501000),(871,229254349103186),(872,3837283095438648672264),(873,31435797993673398306619428),(874,3547445),(875,1531292599292977237),(876,609138438975003871660595593416),(877,1950114167545806889),(878,8486511133003174191143),(879,169337474703413),(880,3481873),(881,1878046127945891859),(882,1751958533056086060),(883,1769972931565568044),(886,10331293683944152965152),(888,3514649),(889,3547417),(890,3219739),(892,3318043),(893,1134999473195065384),(894,3416349),(895,309517048717031858147919454238),(896,3547421),(897,3383583),(898,3514655),(899,9187491964187369340992),(901,252559716987521837668862312452),(903,423386197755600928),(904,9076811512392852250822),(907,3481897),(908,3547433),(909,1062977069167222960),(910,14499618272979467206722),(911,1783483730447679532),(912,2515281263158786803703400460992540),(913,1819512527466643500),(914,4464580474287509905446),(915,14942340130748496445506),(917,16980082861),(919,2531609),(920,37782068178777850683736093),(923,1950114167680049193),(924,62870636653085369849487502),(928,3547447),(929,4949482416688578056024804088381572),(930,135252883529885),(931,1261048032200564767),(932,14462535618802949144606),(933,32038895686789422668677150),(934,3350847),(935,80273342496875),(941,7674633752569565028488),(942,3187055),(943,62870636653085369849487496),(944,3252549),(945,1117016417009041568),(947,127557308907695),(948,3252551),(949,16711999704),(950,11363757359288130379812),(951,134704872775837),(953,3481929),(954,3514697),(955,869291495843684413),(956,128452353245149422426816524),(957,3726683702386955296809),(958,14610298737421724516418),(959,3219821),(960,3285329),(961,16980541645),(962,981897982156013608),(963,1026900988382969956),(964,139104596902045),(965,9298203973619302129836),(966,900800198816596040),(967,954843394345042004),(969,18791276609),(970,9076843046387410395302),(972,3514709),(974,139104597369025),(976,1112516666678870180),(977,15101264077),(979,864771401797632064),(980,1135006070264832052),(981,124809201172684),(984,1134987379439861884),(986,15201058422391413899296),(987,8412526037910505988148),(988,89464348038150891455676424),(989,127008023158985),(990,963850593599782998),(992,51682885672992),(993,454911396825079849),(994,255046176679795866753950859272),(995,3481957),(998,3449191),(1000,139101174472878),(1001,3481959),(1002,1860038328989442086),(1005,80273342496822),(1007,1035908187637710950),(1009,1008886589873487968),(1011,810728206269186100),(1012,1860053722890649650),(1013,657604719426961424),(1014,267426484283635801780595769380),(1015,1134992872366907445),(1018,28253823080),(1019,9076843046387611984070),(1020,7637744768021773295756),(1023,1026930677478531177),(1024,76167344708611022822998088),(1025,1117012568181407864),(1026,3121473),(1027,1396151622304153631),(1028,1697907642758242340),(1030,2293921),(1033,544992183452082217),(1034,139104932602047),(1040,1044961020786090148),(1041,1071984270032773325),(1048,136905708183753),(1049,13134568225872583925796),(1052,886468435123296013549608493126),(1053,139103792062657),(1058,1139538264443338948),(1059,328791913211961380),(1068,13208724497886757011494),(1073,906280312082334367367880622150),(1074,711649014467035166),(1083,1031441426750709908),(1084,1013427027637182621),(1085,139102919237789),(1086,153933574184968),(1087,206716307038249),(1088,136904768659657),(1089,56825601668094157741260933),(1090,136905573966025),(1091,20737630312),(1092,15237573608719084118071),(1093,1013427028107010208),(1094,123709353959584),(1095,139104932782281),(1100,544992733543440434),(1114,1139529467276443844),(1122,544992733543456821),(1126,8560320698224448217257),(1127,8302007721203017785480),(1135,7221260807318735326679160785797124),(1139,18791079977),(1147,15385039467770274086965),(1151,8486403092793753395252),(1152,1108009217821417670),(1153,129757875667113),(1155,1139545958541377694),(1157,119998505593084561551015940),(1159,122407650373614628820762655),(1160,98967322140813),(1161,1026930674324283446),(1162,815247201609703581),(1163,9003056068993060544681),(1166,1116972980930379896),(1168,15101264079),(1175,8560316177031829520541),(1182,1031443076219117701),(1189,123709555343393),(1195,1108020213004820678),(1200,13208337187768711503919),(1204,12545173129390964834357),(1208,1012738319093439253098075930628),(1210,619045282396215061833191186484),(1212,188022797295701),(1213,3416421),(1214,51682885550112),(1215,423386198426517512),(1216,436896997308620808),(1217,169328817659957),(1218,118761685926086),(1219,3383639),(1220,1135034664748851407),(1221,108210298305266001851637798),(1222,3383607),(1223,2547993),(1224,154485544902706),(1225,34088551882784),(1226,127007351972033),(1227,1026940575633997924),(1228,51682885238803),(1229,3800484172986658996265),(1230,170428463505461),(1231,9335174023512558469308),(1232,16980476117),(1233,186923151450197),(1234,118761685926038),(1235,2040039),(1236,7969952822025367494789),(1237,1387144422915194909),(1238,1387154319325175837),(1239,16980582636),(1240,1008892084880941089),(1242,2535563671855448907461402672087084),(1243,139104798802156),(1244,8006697641899207491636),(1245,8006751685094735937600),(1246,16980541628),(1247,810727102663262217),(1248,9150310206077084893214),(1249,163281503690788),(1250,7010555477762455625873),(1251,18791276575),(1252,16711999714),(1253,15101264073),(1254,869299194304913553),(1255,16980082869),(1256,16980123829),(1257,32038895686789422534418462),(1258,74357719601440902301991080),(1259,1121531562716569813),(1260,8560320698775009566884),(1261,586846752337617685906125824068),(1262,137455463833759),(1263,84633109218593665677074484),(1264,2547744),(1265,4501446951832616607794),(1266,3416405),(1267,9335151505515361149124),(1268,139102650802335),(1269,229251731570724),(1270,139104932954300),(1271,8486529217774857560160),(1272,1099008066954502308),(1273,16980287693),(1274,123709555286176),(1275,169328482099236),(1276,136905640345652),(1277,16980418748),(1278,139104663568468),(1280,262470492037476332793191841836),(1282,968384434159108228),(1283,75264709114047156185727048),(1284,139104999874748),(1285,3984960646211910934569),(1286,463926290647785513),(1287,3088693),(1288,1099002018566676628),(1289,3726571094802541387808),(1290,1139534415213011092),(1292,3416373),(1293,16980222140),(1295,2793781),(1296,99135754568056224505733137),(1297,3136315825087154921508),(1298,18791014431),(1301,16980082797),(1302,981901280825409620),(1303,900806791725064255),(1304,3383655),(1306,186922681532467),(1307,16980287676),(1308,15101141152),(1309,1139547610493419735),(1310,1139538263033618601),(1311,139104798802108),(1312,16510787774),(1313,169878707691570),(1314,34088551882788),(1315,1108005919353659590),(1316,6287809439765484010379097906970654),(1319,105565935476894),(1320,16980558062),(1321,12101532540045925842961),(1322,1135017063770292289),(1323,127008962502831),(1324,12581147876616525348872),(1325,1126020317795573917),(1327,13134545706772720951337),(1329,170979897262150),(1330,76473634987712128990462130),(1331,130857454403665),(1332,8412616123095850721344),(1333,105561505669174),(1334,9003056068993060806852),(1335,869299193499615293),(1336,8412616116501197168692),(1337,9298230997419579539660),(1338,954868682508214356),(1339,16845750444),(1340,3210102802481504731174),(1341,1071984268556165296),(1342,130857454665777),(1343,463918595878494249),(1344,11474352250389262934082),(1345,139104596779165),(1346,1135023660840157249),(1347,9298230997419579277484),(1348,12101519016052702871593),(1349,153934379614225),(1350,8412616116498780954676),(1351,1026930671908069430),(1353,6936818032816711508108),(1354,187470423957540),(1355,15101239497),(1356,137455464202303),(1358,1013428676904353937),(1359,120410617405597),(1360,229254349103172),(1361,1387144423049437213),(1362,16510730459),(1363,1139538264443338916),(1364,267426484283635819374929559620),(1365,12545173125541533229092),(1366,860217767947927560),(1368,71333560125763489279221905),(1369,23958126600),(1370,92368641007625),(1371,8560329707623531487365),(1372,105563586043937),(1373,279253416017133576),(1374,2793753),(1375,123709554925713),(1376,2810165),(1377,3837138962656239288328),(1378,1135043453593067585),(1379,47834259308576),(1380,47834460635168),(1381,238047824592932),(1382,35737819324445),(1383,50583239802912),(1384,262472306053458110236139733022),(1385,1396151622304055327),(1386,50583374045216),(1387,139104731644094),(1389,15101263905),(1390,170427993727014),(1391,8560320698774204096645),(1392,9150598488138068517021),(1394,153936527171616),(1395,89464237222577360865640456),(1396,15100797073),(1397,136903627808937),(1398,10920927395334150496294),(1399,135255903658143),(1400,51683221233749),(1402,1108004270019092630),(1403,1130534363924660398),(1404,7084252354570109820981),(1405,12102005421855090458632),(1406,815248850004713617),(1407,9002984003701568995476),(1408,13134568226422339821604),(1409,9298185943824139755625),(1410,130857454641328),(1411,10920940906132697063462),(1412,13208364209916567248966),(1413,15237506058024617959494),(1414,1531292598621872157),(1415,1121530463137833161),(1416,1531292598487629853),(1417,1121523316177813670),(1418,8523413684433733386406),(1419,16510337196),(1420,109960826789897),(1421,1013428677374386321),(1422,267426484283635815526437519368),(1423,8560302678878136615108),(1424,4464607518978239553574),(1425,414379000178819142),(1426,463921344993206345),(1428,136904834842678),(1429,9076870067985173766183),(1430,136904834859108),(1431,584377824689800799288105926788),(1432,1108009217821417622),(1433,1035937873579024425),(1434,95668787273879),(1435,16510361772),(1436,139105000005820),(1437,1035945576267300947),(1438,1044961021591658672),(1439,65289927286993155009855620),(1440,1071983718196297894),(1441,2048231),(1442,139104731693249),(1443,24092344328),(1444,1139547607807819828),(1445,62871559003799854343397511),(1446,137455463809135),(1447,3088741),(1448,8301827554674377588872),(1449,6936718953624775065733),(1450,1139538264443093156),(1452,1117012568382709880),(1453,9298194926832661831741),(1454,9298059818841827450941),(1455,153938137784337),(1456,9261364533069014925476),(1457,292766964819337247),(1458,135251608567967),(1459,1040457420756091049),(1460,1540287703248683081),(1461,32039670540121858879045636),(1462,3837283095438514454536),(1463,154487558414404),(1464,414377899525931016),(1465,139104596959389),(1466,1878047778421571637),(1467,2150190453584585897409895756611588),(1468,16980558014),(1469,13208364209366676987945),(1470,436900846740611103),(1471,16779231343),(1472,1139531116677685405),(1473,9150454357554480742416),(1474,170428463505427),(1475,15680200859556904206344),(1476,16980304062),(1477,139103590424749),(1478,106115690315806),(1479,12618969110135272095799),(1480,414377899123466272),(1483,139102650900639),(1484,725166955476254736),(1485,16644571177),(1486,108202698242201285109932073),(1487,591805464962424588981524570308),(1488,9150598488138068852896),(1489,981897982156210240),(1490,954875284611965093),(1491,12101519022650443767849),(1492,1396146124410396679),(1493,869298093987987615),(1494,53199119357155448965939336),(1495,66527433596959),(1496,153934379614215),(1498,869298093987987519),(1499,564565040962561218607280554141),(1500,10330987408381622779945),(1501,98964368818228),(1502,106114750791696),(1503,1071984270166999238),(1504,9150553421901131186296),(1505,127558852591782),(1506,3837215527698396643345),(1507,139104597016749),(1508,14905446628855839596585),(1509,1013416031648350367),(1510,869298093987979421),(1511,127558852673712),(1512,120410953269398),(1513,13134568226422474448964),(1514,544992734415757344),(1515,32038895664264827462058000),(1516,107598235323386772274356229),(1517,170427993604115),(1518,1639378441399271473),(1519,12953534641),(1520,4464580462741496823816),(1521,153934379614213),(1522,1117002668415320073),(1523,262470492369558262365773406226),(1525,7121289985949593681950),(1526,4464575992129231691817),(1527,2072807),(1528,1139538264174731440),(1529,106115489849489),(1531,3514400),(1532,3088416),(1533,8121024544),(1534,544994935452770340),(1535,841831266974935055394060419076),(1536,869298644079050780),(1537,1892542),(1538,25300303880),(1539,66527433064456),(1540,544992732268199953),(1541,27918278760),(1542,18858582120),(1543,134702322122836),(1544,127008761372873),(1545,12101532530700077023273),(1546,981897982156275784),(1547,1067478469435760772),(1548,136904701681871),(1549,68916594024816563794845828),(1550,10920940921525859852293),(1551,76170185763930494244798588),(1552,3837138962656105070600),(1553,1860038328989499447),(1554,5030552625516973389041000359534712),(1555,136903627808918),(1557,981902380337037398),(1558,154485075099686),(1559,138551350992993),(1560,9298285048309339881502),(1561,3726656680789190901768),(1562,118211795820679),(1563,1108003720128938134),(1564,12544348975607361216585),(1565,139103724642493),(1566,262470492295739760873408970758),(1568,2941239),(1569,16510189727),(1570,1107989424329973917),(1571,170437120548914),(1572,1134960438653132854),(1573,74357498236005667501834374),(1574,15436906723),(1575,93698872310119710633418802),(1576,73752444949314404689027219),(1577,1139548161054335150),(1578,18790735901),(1579,120411020517574),(1580,137455463809199),(1581,1108013067185963206),(1582,7674633752569565028492),(1583,137455463686303),(1584,53198639737299335484866695),(1585,136905574121688),(1588,118211594469526),(1589,574473697957081921931403395206),(1590,1396172513025081351),(1591,421967749342159459622661963987299036446724),(1592,215511728767022),(1593,73752924623204367514050724),(1594,2293897),(1595,1531279404817883141),(1596,1031448024021876937),(1597,123709018071197),(1598,1076486768202145926),(1599,9187586565073144701118),(1600,16980590821),(1601,16980435134),(1602,14020088505352483135548),(1603,15503728817),(1604,864790092622602292),(1605,136902150111284),(1606,1121515610669908022),(1607,4464580486932766097461),(1608,1098998719897436308),(1609,9003056068993060610221),(1610,11363464594523139973161),(1611,1531279404817883209),(1612,1387177408398270493),(1613,37480722203628425615786021),(1614,2531336),(1615,1035953266741813289),(1616,16980582590),(1617,9150490359409638965264),(1618,1062977070509400240),(1620,123709488177312),(1621,186923352809557),(1622,74960817064825511073480744),(1623,35737819324447),(1625,75566940623003906559590578),(1626,1121530463204942039),(1627,1121515068766961812),(1628,3726679181193598279709),(1629,32988906012704),(1631,1139534415213011077),(1632,9187586568371478134985),(1633,8449581680390569533588),(1635,15100805201),(1636,1098997070630109317),(1637,1121515068766961797),(1638,16711950537),(1639,1139541011276013700),(1640,1531277205324726301),(1641,153936527097873),(1642,3800466176181677662239),(1643,139104999612590),(1644,138003206561927),(1645,8560320698775210991749),(1647,1556655),(1648,1581231),(1649,619028357324096065914090545309),(1650,972894630990553221),(1651,86871821705350),(1652,15101255881),(1653,20871848040),(1654,15101173920),(1655,123709555220639),(1657,1387177408264028189),(1658,107598235323386772274618404),(1659,123709555220637),(1660,1108012517094449353),(1661,15100805265),(1662,1044962122311262409),(1663,1139534415213011140),(1665,8560262138234817093768),(1666,188022595969055),(1667,127008962699465),(1668,169328817692725),(1669,124808865546388),(1670,1695934),(1671,16980303935),(1673,11474370266987869519910),(1674,227054990278726),(1675,153935990218760),(1676,1265567024185491497),(1677,15100780689),(1678,1035953266741813302),(1679,8560262141533687939208),(1680,8412679160296561352741),(1681,1067452079008948356),(1682,1035953272043544681),(1683,2924853),(1684,8818611126460476784800),(1685,1319590975911280644),(1687,139102516682909),(1689,123709554950289),(1690,247607956756593339174915981316),(1691,136905573990601),(1692,9187586557925178097814),(1693,1400686560898859058),(1695,18791014429),(1696,13893116063),(1697,1008926177124515936),(1698,8412724196295184293984),(1699,7121298999746992775313),(1700,1121531563521777865),(1701,13909340484167639949353),(1702,227056332455986),(1703,1387164214124494889),(1707,9187514494833447780552),(1708,2150190453584401461496005454520324),(1709,9076870067985174806567),(1710,8265123243004034785401),(1711,9076870068535266394247),(1712,262474119257666047147497807878),(1713,11437445230550093045801),(1714,153933708402696),(1715,127007083511974),(1716,1396172513494884393),(1717,66527232073769),(1718,29058736169),(1719,1387144422915153961),(1720,137455665529022),(1721,15973490865),(1722,1697913688528707625),(1723,89464348038150891925479432),(1724,137454927274174),(1725,954875284611965077),(1726,270245117116547080),(1727,1531279404348096585),(1728,1531279404482338889),(1730,15504023750),(1731,15237506057474727665705),(1732,1697904892972613687),(1733,22884720681),(1734,1139514613868970012),(1735,1860043276791988297),(1736,119688268305299409180672066),(1737,1387247788820561973),(1738,11363649245956354228265),(1739,1035941177416278159),(1741,1139536613296603300),(1744,9113790580479540109508),(1745,136905574064329),(1746,1099008066954502340),(1747,9298190405637694103591),(1748,15503728799),(1749,981897982156111924),(1750,144295676237479092629783422816950273032236),(1751,119860593524790),(1753,1135026966690889852),(1754,16980435151),(1755,1035947774888738918),(1756,562997787881906205),(1757,16510730467),(1758,153936527368209),(1759,130307497402559),(1760,125907236135081),(1762,1433759),(1763,139100905971871),(1764,1062977069368336553),(1765,1139516270989172894),(1766,1139534412461113501),(1767,12819202207),(1768,1139547061609234532),(1769,13134550211474074664996),(1770,9150454358652784410640),(1771,1062973220607885481),(1772,16980025503),(1773,105561505865782),(1775,1013419878059147280),(1776,10805518440),(1778,864790092891234356),(1779,53199193144132843315757192),(1780,589329584920792354773838282921),(1781,869298093987192865),(1783,8301899612812734611484),(1785,15101190304),(1786,93098061459255695694430212),(1787,117277168147358637894205444),(1789,1035953269896061033),(1790,105015844151468),(1791,563003285440184352),(1792,8486511172590022500448),(1793,463918596079869984),(1796,74961259836229473207877752),(1797,8486529193585601749044),(1798,1265568125979082825),(1800,1121530463137734857),(1802,89464348029153588610990121),(1803,1031444175731146949),(1804,1126013170231779475),(1805,188022797295635),(1806,11363649245956488470569),(1807,1878056573507878953),(1808,15237474527328594223145),(1810,1400675013006606377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e24e8c81182d 0x162408acc811289 0x226413e88d4822f 0x1a6c49282d5022e) (w 0x24d445d8649098a 0x45e002813b0cf2 0x4f633c8dc70d35 0x3f400480bd0225)) (q (w 0x131423f84e5027a 0x1a5c17d8005126a 0x1a0c08b8c0f0d36 0x44e044813b0cf2) (w 0x33ea08bc60517f5 0x196c4ee413d82fe 0x14bc235882684bb 0x212c08b814d02ba))) (q (q (w 0x22408984bf0972 0x301a044c13b0cf2 0x205a089c05902ba 0x207a08bc16702aa) (w 0x45e08b886102a6 0x301a152c3070e55 0xd445d42c78b1e 0xdac5e942fb9172)) (q (w 0xf464048660860f 0x25122dcc5b916e9 0xd946c946058ba2 0x226a34dc61b091e) (w 0x359240bcab51632 0xd8425648a980b2 0x30ac01a8a2c9233 0x277631b84ac9367)))) (q (q (q (w 0xaaa4ffc65b14a1 0x117c6d54a0399d6 0x26de30f89b6942f 0x1c424abc61f12ad) (w 0xec45df47118cb6 0x6642a34a1d8be6 0x11a413880a88333 0x155401281f684e3)) (q (w 0x5fc0534a278356 0x361402584029453 0x193470b84948097 0x292e1758c949467) (w 0x284632880c31421 0x234a48cc35f1231 0x2c2a526c8d5006a 0x136c1a04a5d96fe))) (q (q (w 0x261c518836916d2 0x1bac374842d12f6 0x156c4bf80dd0da2 0x10b61cb857f0a6e) (w 0x28644c389ad16d1 0x136e69f86eb0dd2 0x35fa4d6c4ff15a9 0x22ea530c77b0c2e)) (q (w 0x348c3634a91800a 0x2a6e2d086410aaa 0x1d040df89610555 0x2b666938cf4955f) (w 0xf22571c6b10f4d 0x12321e4c42f072a 0x10dc1dc442f88ea 0xdd63b2837495e7))))) (q (q (q (q (w 0x28644bd8b0106f5 0x78439947658336 0x129a0f0c27d0e5a 0x2a545304ac19582) (w 0x5dc2984a958326 0x12b40678af31603 0x59c5454b278962 0x2c9e32d8b269517)) (q (w 0xb5430b8a2b0a89 0x195c26084ac9457 0x2dfe25c849496af 0x33a5c9c6510929) (w 0x167c6254b95972e 0x2ece03b811e8b3f 0x167a5f4c6430929 0x37a45df459f8caa))) (q (q (w 0x1674318867d0cfe 0x25da5dfcb430bce 0x19446484bf5800a 0x2c6e2358b1a981f) (w 0x279450c8a351355 0x15943e6823a946b 0x11c456089828477 0x1cc617687308f9b)) (q (w 0x71e02b8051038d 0x56a3fbc3b10fed 0x14dc3f64ac18c86 0x6fc56e47ed837e) (w 0x211e13e8846982f 0x372536c5a114d9 0x30a602881c5185a 0x27da385c3230e15)))) (q (q (q (w 0x17c3dc4c3f910e 0x19741d884ac8f73 0x31960b08bfa9897 0x3142633c5370da5) (w 0x16c6034c518ca2 0x325617682989923 0x303a628c48118a1 0x1941f24c0f8a46)) (q (w 0x3582653c469075e 0x163c2e14cb18862 0x292652482a68b87 0xada633c19318cd) (w 0x28ac2474cbd95d6 0x28ae4f2897b16ea 0x16ee30a861b0b75 0x16ec39886130c51))) (q (q (w 0x331631f8dd08c2b 0x24a38dc5db0e35 0x1446442498492 0x1c4c4c682aa99bb) (w 0x1244c483b899e3 0x189433289571686 0x34ea67ac6570c42 0x34061428bdb08f2)) (q (w 0x32f2688c5a10add 0x232465088c9102a 0x32f466e88ba997b 0x3de02f80f6997b) (w 0x314a66ec247040d 0x348e464867713f2 0x348c1018381120d 0x232465e82fb0ca6)))))) (q (q (q (q (q (w 0x1ba2101c8c9102a 0xad406c88911b0e 0x23241018ca085f7 0xe0623183c48407) (w 0x12621e2c007018d 0x11f46138ccb0626 0x9346bb8c8a997b 0x115c50b4d2386a2)) (q (w 0x349e12a81e4942f 0x34b633185af13ad 0x16bc65a864119e9 0x33d61018683056e) (w 0x13fc45c86431979 0x33d265ec83f0406 0x34cc40d4cf5877e 0x34c606e814d02ba))) (q (q (w 0x22fc3218c971171 0x216269ec4ab02b6 0x23040df82a90c32 0x279429683491a7a) (w 0x1ba4518898d0dd6 0x17c67b883f1a62 0x33d464582b51122 0x216667a8cf7197a)) (q (w 0x1aa465ec3490a59 0x33642b58b5699eb 0x15ec42c456b8c66 0x34c645b84c118c6) (w 0x1dac4ab804918f9 0x195c67a8d310c4a 0xcf46b44d318982 0x1a9c03d83191182)))) (q (q (q (w 0x178c45786210c46 0x22fc260865719ea 0x34dc69882b51122 0x318a67ac4c11a62) (w 0x33d4698c6410b42 0x19042d44cf58982 0x34f626086570b53 0x322a580c46b1601)) (q (w 0x16b444888b703de 0x88466e4d518b5e 0x3376162860f0c1a 0x31626a9c4b90a59) (w 0x194c63f4c59865a 0x355617a835098ff 0xfca6b0c2830b7d 0x5f422688b703de))) (q (q (w 0x224464588bb0ca6 0x22a1f9c8c7056a 0x206c33e8b5f12ea 0x1154234845d1b56) (w 0x17bc6aa408b918e 0xff440d86a504f2 0x1e94374874116be 0x194c4ba89790faa)) (q (w 0x220445c81bf117a 0x23040f788b70b5a 0x322c45d83f3134e 0x113646382b51122) (w 0x36ac2f7871b14ed 0x19f45ef82c10c1a 0x1ba45dc4d778cfe 0x25d422687d502f2))))) (q (q (q (q (w 0x22dc2d6808b1aee 0x269c46081ef037e 0x322c44883f3117a 0x22e46388bb056a) (w 0x19ac2c384c3116d 0x186432085a10aca 0x23045bd82a9117e 0x28c435285e30bce)) (q (w 0x2aec3748319131a 0x5e440d805916be 0x33d445e8653029a 0x348a1f9c8c70116) (w 0xbd42f388c10b0e 0xc6438b86a50bde 0x17c5728abb0dde 0x217467a88bd02ae))) (q (q (w 0x231c329808b0e8a 0x2d345bd444d87e6 0x2d364c68a3107fa 0x1d40548c1b07d5) (w 0x206c026827908d2 0x2d343748b5f01ba 0x34dc4608641117e 0x16b4261856f0ed6)) (q (w 0x55c1f9844d116e 0x1d1442e8cf5117a 0x1d646386530116 0x1b221f9c4c31a6d) (w 0x1c8c529839b003a 0xa141058bd70ad2 0xaa43dc81e50c32 0x263451887170ee6)))) (q (q (q (w 0x1ba437783210646 0x17c57285871576 0x1d431083f3116e 0xcdc46188b3037e) (w 0x21740ab89a71182 0x22c67a88bd0e8a 0x231c64588c70ca6 0x22e15a889080eb)) (q (w 0x384203ac8c700ea 0x6f4616444d8c86 0x17120dec61b1762 0x19b414185cf05de) (w 0x28c45a682a90866 0x14dc17d8239131a 0x2b9445f8abb0dd2 0x22dc2bd85a100be))) (q (q (w 0x230c3218d490ade 0x20fc0b0820309f2 0x194c67a88bd00ea 0x230415a8891037e) (w 0xbbe4638c8b134e 0x22dc2d08a8d01ed 0x2a3217dc3f318c6 0x13440d83651a06)) (q (w 0x1e4406f8b5f19a2 0x199445f8b4d0dd2 0x22e417d86210c82 0xad44488c8b05de) (w 0x22f403a883f02c2 0x269c460865319ea 0x6f469542ef918e 0x1c5c58881a108ea))))))) (q (q (q (q (q (q (w 0xdb437586ef13ca 0x3dc2c380df06d6 0x12f445b88b900be 0x23040df82ef0986) (w 0x322c4488161134e 0x22cc67a88bd056a 0x1d441f88c70406 0x1bcc473808a8343)) (q (w 0x231c1018b0d0f36 0x68445d8075107e 0x26b2045c8b71172 0x22c26588bd02c2) (w 0x20fc46382031172 0x22e0d088bb00ea 0x179c121831918fd 0x224402f81ef1182))) (q (q (w 0x22ec15a8c8b0cd2 0x58424489b90342 0x1d441f84c7117a 0x1562045c8c70116) (w 0x22dc69b862112ea 0xad4645889103de 0x22c3b588c100ea 0xbbe0d088bb118e)) (q (w 0x22fc2468b4d0f21 0x190427f84711122 0x22e415a8c8b0c42 0x22f46a889d718c6) (w 0x80c3b588c105de 0x1d441f88c70ca6 0x1d604581a11176 0xbd418285eb150d)))) (q (q (q (w 0x6866c58b0c8117 0xbbe4738abd1345 0x1d432f81d70575 0x156622e8b3c85f7) (w 0x11f424c80ad0961 0x1fda2b4c65d0c9a 0x174c6d245c58cba 0x1f9a336ce170ccb)) (q (w 0x22442ba8ab70ad2 0x22dc2d3858f0a72 0x382a283c5070af6 0x141e2838a710f76) (w 0x1f9c48b828b0201 0x19344488575156e 0x29c42c7865d0a72 0x141c25d88b70b4e))) (q (q (w 0xee2080c57b08fa 0x141e62b828b8d12 0x103a124c43f0491 0x12c1db440f8356) (w 0x169c538843f9b0a 0x15d635888c88ad3 0xe6e1cd83951879 0x10e421b80a31309)) (q (w 0x12f423e84ac8f77 0x17546d247e78cae 0x230e3e881488fef 0x3d21e1c3c30915) (w 0x33a445e40f588ce 0x80c46386b51522 0x81439544678d06 0x22c4245c65b166e))))) (q (q (q (q (w 0xe7a233ca9108ce 0x36ac3c4869d0ede 0x351a1cfc3111436 0x17b44ff491784f2) (w 0x17162c885c492eb 0x1ea62508a910f51 0x2f1a4c2c65b166d 0x268e32d8985040a)) (q (w 0xf9e03383a907cd 0xdfc24080bb0939 0x2b41af449d8c9a 0x2b63f3869f184e) (w 0x334a1e2c00d0789 0x118c05247e782d2 0x9b417a8a929373 0x196c3a2426184c2))) (q (q (w 0x22f40ab885d04db 0x58441f814d1aa6 0x2a1e0a68d53117a 0xe4445b805b0da1) (w 0x5fc232881b0886 0x12e4480852d0a52 0x2a1c03a81010cb6 0xce633b83388203)) (q (w 0x12f466580ad088d 0x192419c4a8788fa 0x2ade12280929527 0x14ba55ec2cd1bf9) (w 0x28b422f8b3d9bc2 0x24d44ba8089055a 0x250449b80050cee 0xe2a156c6b10d6a)))) (q (q (q (w 0x20e2014c0290846 0x85c6fe44238856 0x205c06d4217858a 0x10dc53e81e4902f) (w 0x100c2f383b7036e 0x20e62c88d850096 0xd521a0c55b0681 0xd56247848d0826)) (q (w 0x324a209c6b31285 0xd7c62d4a7d8c9e 0x29962418a64969b 0x31ca58ac67f1629) (w 0x227a5d8c64f035a 0x23ea5dcc89d006a 0x2be614987ef15f2 0x1cc25e3ce170a9d))) (q (q (w 0x19345e34bd788e2 0x24fc01a894c978f 0x244648884269837 0x1fda61ec6b312b1) (w 0x7223fbc64d06fe 0x22520e4c3a106f2 0x157c1554379977e 0x31ce3268cb298b7)) (q (w 0x35fa645c65b1661 0x15c38486bf08ea 0x298c155405180a2 0x3b40a346bf88e2) (w 0x2fa62638be894c7 0x1562536c64114d9 0x166c65345598b46 0x16ae2c385aa9927)))))) (q (q (q (q (q (w 0x2c52653c21719b9 0xe40e44b158c62 0x7262c387b88073 0x9823dcc58118cd) (w 0x86c485426182f2 0x242e12a8bc48437 0x71a3f6c5810fd9 0x286417e41c780be)) (q (w 0x2c9e59383ba85fb 0x2f16499858312d9 0x319e4b6857d12c9 0x236a659c465179d) (w 0xe2668c8d10b06 0x129c4bc81dd0862 0xc375879f01b6 0x1a44246403988e2))) (q (q (w 0xe450c89e51306 0x9f454082a9054e 0x264253403988e2 0xc2bd847101b6) (w 0xaa20eec79f0dd6 0xfd2669c27d1502 0x1a62488c5d31222 0xc0400f469984de)) (q (w 0x9e44e6855905e6 0x19961be8664803f 0x2c66ec35f1b09 0x33f467ac011001e) (w 0x340e29c80030af6 0xdf4332864f1221 0x24465df84651a06 0x1cc2681c67d1685)))) (q (q (q (w 0x340c48845bb8b76 0xd440a68ace9223 0x20fc05582d50d22 0x183c2ea8329055e) (w 0x15ec238883d04ea 0x2b42691c4650006 0x43c0fc868f0ef2 0x540748451064a)) (q (w 0x25c437a87810e9a 0xd943d687af0f66 0x144c1558bdb1112 0x10c42af855d07ca) (w 0x36c253804d0722 0x1d043798701130e 0x1e443cb815d029e 0x2c345788acf0f36))) (q (q (w 0x14542c28d2309fe 0xefc001857b08e2 0x7a00ac6b108ca 0x53c4178871065e) (w 0x7e567814d02ba 0x214c01c84ff1182 0x11c4342801512ce 0x244429e8465077e)) (q (w 0x1a9a074c00109aa 0xc640d483650f42 0x279415588b1091e 0x1a44375855f0156) (w 0x2a0456780d91592 0x23d429e857b08e2 0x1ac40018585112a 0x23cc297814d021f))))) (q (q (q (q (w 0x244423286b101d2 0x362074c67d0002 0x232415788fb067e 0x157c15582a904fa) (w 0x1d043798987094e 0x1614456879b0f22 0x23240d487a083f3 0xaa418c827d0d4e)) (q (w 0x157c56443258556 0xd94297814d064a 0x22b40fc8a81091e 0x3a44b9896d0b0a) (w 0xc2bd8471006a 0x4488853d08ca 0x16ec45740e98cfa 0x210430782af0b8e))) (q (q (w 0x1ac4465868504ea 0x1194001857b08e2 0x1614449803511c6 0x3a4001891111b6) (w 0x23cc2c2889481d3 0xc6462d8ac883f3 0x9dc3548357022e 0x15ec16085ed04ea)) (q (w 0x2ac19d899c864b 0x6a413a88c911f6 0xc946d983f50ab2 0x161445688e31502) (w 0xd44b9891f12da 0x3a4488853d0006 0x1b544fb88b0864b 0x11c425387a50d62)))) (q (q (q (w 0x7c41f283911bb6 0xdf4001857b04ea 0x7c61fa81a90316 0x2ac0ee86910d9d) (w 0x2e8c1ae82af1b56 0x36bc008800b001e 0x156407484710582 0x1ac423280030af6)) (q (w 0x45c08741dd864a 0x232c4798a7706ae 0x3a448886b11746 0x9ac12f82750002) (w 0x119419281f104ee 0x17b46b9410f83ba 0x119434241178582 0x22943588895002a))) (q (q (w 0x2c8a00ac3251222 0xc9400a84eb08e2 0x134333878483bb 0x1bcc42d80db1a82) (w 0x1234578879b0a1e 0x5427581dd0722 0x43c44986b1112a 0x1194001857b08e2)) (q (w 0x56000832501d2 0x5f467681171b6d 0x214c27f801e821f 0x230435881f9021e) (w 0x16144b388db0072 0x11c4000801503ae 0x11941df80030af6 0xc9407489110a7a)))))))) (q (q (q (q (q (q (q (w 0x7e4978350802b 0xabc460403982fa 0xca401c88530c2a 0x171c01a8c670bb6) (w 0x546fd82750c1e 0xe623280030af6 0x21c4342807310a5 0xe42f082211796)) (q (w 0x183c01a8c6708e2 0x37ec13a84650af6 0x382a01cc0150006 0xd46338615055e) (w 0x37ec13a860f0b8e 0xc232857b002a 0x43e3bb82a681d3 0x22fc13e80ab1502))) (q (q (w 0x21440be82af1a3a 0x15f44af890d01d2 0x37ec64f82750072 0x158a01cc0150006) (w 0xc63380390d62 0x22b201cc015006a 0x23c2055c9650b16 0x2f3c64388950b16)) (q (w 0x3a62bd80ab0d62 0x3a208bcc87179d 0x11940018035177e 0x15ca00ac039002a) (w 0x19643188a77047a 0x33d42c489968073 0x86422b845f182a 0x3a62bd85e71a06)))) (q (q (q (w 0xe2c003802518d5 0x37040d3860f08be 0x7cc692826b0baa 0x3a62bd81fd01d2) (w 0x1aa43ff8a5714ed 0x7762f38bbf1686 0x1d0a0f8c4570881 0x181c30685d303d2)) (q (w 0xe2c0f5855483d3 0x187c31581e908be 0x75453b80070d46 0x7a635484890482) (w 0x62c0d48a450b4d 0xe2c33e86a30f42 0x15ec22b845f001e 0x7746688d2503e6))) (q (q (w 0x5407486a90632 0x7ae00384890006 0x24820fcca4315f1 0x2af41f7800f09a2) (w 0x7ac303860d0ba6 0x34942bd865f0942 0x3a435480a303ba 0x7ae2448003002a)) (q (w 0x8f66db85831829 0x183412282770121 0x7e2048c4570882 0x101470c827d006a) (w 0x62c0d481ab0b4e 0x8f46688d2503e6 0xfba0fcc003002a 0x15541c58a27157a))))) (q (q (q (q (w 0x1a8c30f862b03f2 0x208c048823d0cfa 0x373c0f481eb0776 0x1aa405183190652) (w 0x34940f9857b0942 0x5424480e903ba 0x160c42940918006 0x2d8c43a41e99092)) (q (w 0x7ae01a87ef0d62 0x7a40f5873111f5 0x9f423880350006 0x1554014812483d7) (w 0x1dbc1f78637005a 0xfba122c2c5059a 0x193c151802d0c6e 0x15ec12281eb0b4e))) (q (q (w 0x17b411e8cd11a4a 0xb346e7832903ba 0x17bc10382cb058a 0x5424480e90122) (w 0x324092402d8006 0x340f58d1b00fe 0x6a40d581f90b4e 0x373c16682c5005a)) (q (w 0x34940f983190652 0x17bc53b820719a2 0x3a40ee80910bda 0xb600180150912) (w 0x128432f84d10a51 0x17e400a848900ff 0x15ec0d5838b0a9e 0x7740488d2503e6)))) (q (q (q (w 0xb458b862b0c3e 0xc00a848901d2 0x17ec0038c6a8193 0x1e842a8838b004a) (w 0x2c5c30f862b0192 0x34940f9857b005a 0xc24480e903ba 0xb604885ef002a)) (q (w 0x1224016845f00fd 0x163c4564015802a 0xd449c402d9266 0x82c2a3407f928a) (w 0x23ac00a88ec8123 0x7bc49340c991f2 0x7766558ad0824b 0x1220f5c4c704b1))) (q (q (w 0x2ec27141f98cb6 0x8f62d08cb48177 0x129421882311b59 0x261c253899d0552) (w 0x32c2118c27d131a 0x129427d84eb037e 0x12345d482a9094e 0x1ba44f2898d130e)) (q (w 0x91613e84710dd6 0x24a43cc8d9117fd 0xe8458987350ed2 0xe44218892b13ee) (w 0x12940db81bf03b2 0x26344c382a9094e 0x13c13e847111fa 0x24cc12280db00aa)))))) (q (q (q (q (q (w 0x2f6a165c92d006a 0x353c1aa81d91502 0xb2c396879113ee 0x91402780db00aa) (w 0x11c447e892d04fa 0x36a027c0351266 0xac445b41d980aa 0x226c00a8931009e)) (q (w 0x11ac40b42cb91d2 0xaac39f8c7b0de2 0x1a9c4958319037e 0x862192c89b1686) (w 0x17b422b85310cd2 0x33b4192867d182a 0x194c6e2817116ca 0x35a2192c0151262))) (q (q (w 0x2724495833b93c2 0xd5600a89310c62 0x6fc55d8d1b1631 0xd5c5a1892a86af) (w 0x23a4517815506aa 0xc9445b88670562 0x24c444d88d1009e 0x34fc165404f802a)) (q (w 0x2c443cd86f311a2 0x24cc238804f1092 0x144a3404f806a 0x33641dc8b568597) (w 0x107c22d86970c66 0xc961fb84c10c7e 0xb2c1aac4c10a51 0xe2e4908db686af)))) (q (q (q (w 0x130409d8357064a 0x1e8c1c543258596 0x37cc6db43578276 0xb2c5c0838b88be) (w 0xeee51586ea8743 0x34946de844186d6 0x21ec4608c8112ba 0x14bc495838b0cf2)) (q (w 0xb2c25f84b91276 0x20bc192896b06ae 0x27ec692438b9a36 0xe2c4798309180e) (w 0x14bc1d0887102a6 0xb2c25f892b00b6 0x20bc192896b06ae 0x17446e4438b9a36))) (q (q (w 0x15ec69281f30bba 0xe840a68c908743 0x24ac68d882f0a4e 0x25ac1658357097e) (w 0x36ca192c38b064a 0xd5e310867d0cca 0x272a1c5ccaf10e9 0x16b465a43a18982)) (q (w 0x1b0411e896488a3 0x33dc527423d8326 0x2c412380fd040e 0x1a8c353813905a2) (w 0x16d4241867d07de 0x14a43dd86571b66 0x1304294845f0982 0xb462fe852881fb))))) (q (q (q (q (w 0x3f626080fd0a59 0x23ea125c24b12ad 0x8bc4a7445b856a 0x1aac07e89331282) (w 0x138e32189410c82 0x344566809710ad 0xad447d89f911c6 0x22b427180d18742)) (q (w 0x1e443a081e289c7 0x238c6bf827d0f36 0x24cc07e894f08e2 0x27e4311861f01a2) (w 0x190c4a0864112ca 0x22b4271896d0b5e 0x189430f8d3881a3 0x25c49940d181a2))) (q (q (w 0x2b342bf887510ae 0x23ec4718017195e 0x27e44568973056a 0x190c4a0864112ca) (w 0x1e4204bc0d1129e 0x18bc6c0873f03c6 0x187c48f89731266 0x16bc32089650c46)) (q (w 0x9f4321894108e2 0x21d2271c94f13f2 0x2b3442b8caf04b2 0x238c27184cb08b6) (w 0x22b4068809712da 0xf1c06d409793f2 0x2da43d286f3045e 0x346499894108e2)))) (q (q (q (w 0x25c12cc5af1969 0x131c63143c7915a 0x16bc04b894108b7 0x25c6d144e3915a) (w 0x3445df896c812f 0x138c2448017012e 0xad447d83c7129e 0x170200bc973115a)) (q (w 0x101a04bc31f00be 0x1f0c00b40d18b1a 0x25b460c843e878f 0xefc250801703de) (w 0x24ca1e3c3c712ca 0x1dac69b896d03de 0x138e3188d5a880f 0x5c07e8407129d))) (q (q (w 0x2b0a203c4c70c86 0x772289c05902ce 0x25e425383710862 0x261c3cc8caf1446) (w 0x253c396873508e2 0x1b044b283a113ee 0x247c4b9864113f2 0x101c4a080170a2a)) (q (w 0x253a0eec4cb1a6e 0x77449983c701fa 0x7220eec4071282 0xaa439e8717047a) (w 0x253c15888c904fa 0x6fc0ee88fb03de 0xac4101423d802e 0xdc413e854886e3))))))) (q (q (q (q (q (q (w 0x77447d818512ca 0x8f44998017037e 0xaa413e83708743 0x5c0df81dd11f6) (w 0xdfc0108a9a878f 0x24cc4a088011986 0x9f47128a8112ca 0x18b41e382b11192)) (q (w 0x3f44a783a10c56 0x75c28a891f12e6 0x132c0ee88fb002e 0x3452010c23d1266) (w 0xe444a7872d08e2 0x25042cf807b13ee 0xfc1b886230d82 0x75c2658b0f089a))) (q (q (w 0x25b40ee88fb002e 0x2b044a0403f8042 0x12ac1b88965152a 0x844b681dd11f6) (w 0x3f600b803f1266 0x1ba42c9853903c5 0x2a5447389651502 0x195448f897304fa)) (q (w 0x253c4a0837108e2 0x24cc07e84c1098e 0x23ec010896d007e 0x29fa00bc01703ba) (w 0x11ac63d402188e2 0x1e6c30c8aca807f 0x3f60c98a610ef6 0x3d200bc01711c5)))) (q (q (q (w 0x28c44c540f58996 0x21fc3fe87f10e82 0x78e2c281dd837e 0x20da11ec47f18f1) (w 0x1dc138437182d2 0x5c00a89768743 0x1f0428b8ace878f 0x101e1e3895b08e2)) (q (w 0xcbc4e68dc505e9 0x5ac47d8169106e 0x55c43a816110ae 0xf1e1e3895b080e) (w 0x9d44818dbf16cd 0x10c61b981e0880f 0x20da226ca1913ed 0x63c3f6451796be))) (q (q (w 0x149e2f38c7e831f 0x36122a4c67d0d4d 0x6cc05e821307b2 0x1fdc2ca80690f62) (w 0xb4055837f1926 0x84e456858512da 0x21da1ecc37f181d 0xf640d9802b8056)) (q (w 0xe9c2aecdb308fe 0x1994649821307ca 0x19342ca837f0fee 0x16144b680ab0af6) (w 0x84e456802d08d2 0xf1c2c9cc11129d 0x14e401682131282 0x2ac456858512da))))) (q (q (q (q (w 0x19641ab86a48427 0x5a447182430632 0x119422a85f912b6 0x1641bf864d1b4a) (w 0xf1c4a08213106e 0xb4456858512da 0xa32121c57b0156 0x31cc43a800915de)) (q (w 0xf6423f89810366 0x179c1ab8db30722 0x33f432c804b1b0a 0x19943fb85950a72) (w 0x84c41b80590c9a 0x16144b683c71282 0x15ec055802d115a 0x13140698db28427))) (q (q (w 0x90c109895b047a 0x2504326837f0cca 0xb4055857b078e 0x164c456858512da) (w 0xb42c2896d0a72 0x1572016c8ad0156 0x19342ca87f70cca 0xebc4a783c71282)) (q (w 0x2ae6c283ab074e 0x6f42158bd916d5 0x35fc5d38a890c2e 0x13f44f2897b0ee6) (w 0x37c5b886eb0dde 0x17c1b5858d02be 0x34c5b9884c81a7 0x253c15888ed11aa)))) (q (q (q (w 0x3f445d86451292 0x6f61df848909a2 0x30e421584fb089d 0x2a2c5d38a890926) (w 0x1f2437987750f32 0xca109c36b0f96 0xce2498d7f0c2e 0x1454109836b0b1a)) (q (w 0x13346c589051292 0x6f60de8489077e 0x13440de82b111d9 0x12241df80fd1176) (w 0x5346998828837b 0x17c0de80df1516 0x3f445d80b71286 0x1c82109c6f30a7a))) (q (q (w 0x2a24239842b0892 0x27943b98d7f174e 0x37c5b886eb0dde 0x2b6c28a805f06d6) (w 0x41c0de8949120a 0x8f455f8828847b 0x2b6c603423d837a 0x17c2c682b1129a)) (q (w 0x3f445d80b71286 0x2352121c53d037a 0x213412188ed01a6 0x252405b8943047a) (w 0x34e07e88bb0a7a 0x84c3cd87cb0065 0xce069836b0b1a 0x2532109c5b7174d)))))) (q (q (q (q (q (w 0x1fec330823d8562 0x21340be82130eea 0xdac2c6849309fe 0x14f405b894301a6) (w 0x23b40de80fd1176 0x138411e40d38066 0x23b406989e50fe6 0xce07e88bb0066)) (q (w 0x34e11184250bc1 0x291a0dec6b1118d 0x2172109cdab0772 0x130442c423d82a6) (w 0x26344c38b8e8487 0xd5e321845a851b 0x7d46eb43a78b5e 0x61423288cf07d2))) (q (q (w 0x16bc2ad88ff0996 0x23020fac391074e 0x7d632981f5177e 0x277c6de8cfb1035) (w 0x22c41018b0d107e 0x2794379865f00ea 0x7d425387a50f3e 0xf661d388b908e2)) (q (w 0x22dc2658adb1591 0xe9c45c81f507b2 0xb4616886a883eb 0x7d432f8075056d) (w 0x90c25587b683eb 0x36ac34488b70426 0x7d445d84c10cae 0x7d41aa88ba8427)))) (q (q (q (w 0x92e312824a8487 0x1884272813919cd 0x16d4344848304b2 0x115c50b82130a5a) (w 0x195c121846508be 0x4e60fa88bb0982 0x80a0fac009019d 0x22c409c88bd0d66)) (q (w 0x126203ac65f00ea 0x318a09cc47d015a 0x175430e42038b5e 0x90e2c78c128427) (w 0x15c028861711bd 0x6f2028c0df1afe 0x2a4446481bd80ea 0x1ac45f788c886ab))) (q (q (w 0xf660148224874f 0x109613c84691695 0x268a215c31d0dc9 0x1ea446344498c8e) (w 0x217222dc8bd00ea 0x11245cb8a71175e 0x231c35788c908ce 0x116c45d88bd00ea)) (q (w 0x1d446388bd1912 0x9d42ce8bce8893 0x1d46f288c688b7 0x13f64ff8a908957) (w 0x179c27e84ab1191 0x2eec6a584e08abb 0x6f446484fd0bc6 0x231c448855d1182))))) (q (q (q (q (w 0x6f645888af00ea 0x20fc546815f00a1 0x14f42be88b71172 0x2eec2338a93073e) (w 0x231c45888b31192 0x17bc0de81d700ea 0x1ff4379865b0bda 0x12ac3f9897b13ca)) (q (w 0x1ac45dd40519182 0x1d446386610afa 0xd5446088b100a2 0x13f42ba40519162) (w 0x1d446388b100a2 0x1d446388b1074e 0x231c2d386bc80a3 0x6f646088af00ea))) (q (q (w 0x16c602825d0479 0x11ac50b881b0cfa 0x112211ec44900a2 0x26fc60341018202) (w 0x22dc0a6817f0af6 0xc3c29781370c1a 0x112402884570bda 0x231a187c075118e)) (q (w 0xaea1aac07517f6 0x6f46818a1708b6 0x19841aa814d111a 0x22ec03a88c70892) (w 0x231a1aac0510202 0xd5454b80750ad2 0x1440808449061e 0x169c63c8e0a861f)))) (q (q (q (w 0xd562248075118e 0xd543308a970379 0x196403a88c70892 0x40445d830f0c5a) (w 0x2334705410180a2 0x1444c2857b01d2 0x22e400a88bb177e 0x6f62248075118e)) (q (w 0x33a445b823d1679 0x22ec44881bd0cc2 0x40445c801505f6 0x1d4463844900a2) (w 0x16c0a98c0680a3 0x40621e8d9680eb 0x6f632f84891741 0x26f402882d51189))) (q (q (w 0x6f449a864913a2 0xdac2a541bd91aa 0x14432385c7128a 0x25ec4e8879d0d3a) (w 0x24d444f86610fe6 0x24944a38c3b146e 0x20ec2bd859b0b3a 0x2044a2423d928e)) (q (w 0x2dec55785ce85f7 0x1ff43f88a310866 0xc3e29b889f10fe 0x9f444c832914dd) (w 0x16c413a8051147a 0x4344a2830f055e 0x8f446a81bd08ca 0x249404e88c2821b))))))))) (q (q (q (q (q (q (q (q (w 0x16142c18945113e 0x1d7411e810d0afa 0x145419b86b9101e 0x15f408a409d8d06) (w 0x1344299410d8cee 0x456615845f13e6 0x1442818a351099 0x1a5c4db864b14a2)) (q (w 0x14bc1b583070b8e 0x197c6f981150112 0x25ec51c89250cee 0x4344a286610fe6) (w 0x1a7410b860a8113 0x36d4615845f0bae 0x251c6418d030bce 0x27447680810112))) (q (q (w 0xd442fe892e8113 0x3264623884d0d52 0x1ff43a086d504fa 0xabc13a80510cc2) (w 0x253c35888ed11aa 0x340c4a3857d0112 0x37cc615852f128a 0x8a40ef409d99da)) (q (w 0x7941b48b7b0866 0x1fc438c897b1462 0x6fc02e87fd0fe6 0x249404e889f10fe) (w 0x20a423285370afa 0x33ec297894711aa 0x37cc61584d51a06 0x253c482894919da)))) (q (q (q (w 0x313a02ec9450112 0x22643fe82d50e82 0x1442c1827d0cc2 0x101c1578275128e) (w 0xaec66f82f2813b 0xddc12683fd06a2 0x1d0438c8839128e 0x163c02f86610ffa)) (q (w 0x28e4492809d113e 0x16444ea409d8cbe 0x45632c85e70a72 0x14204ec09d11a9) (w 0x27402e41bd85e6 0x2244a786b111da 0xca43e8872a80bb 0x2ce405b4089865a))) (q (q (w 0x1cdc17d409d8606 0x27402886610ffa 0x320c4a385850cee 0x276044889f11aa) (w 0x15ec2be86050c11 0xb543e885ef1132 0x14446a835104fa 0x251c04e82af04ea)) (q (w 0x23b44a780891906 0x1744a186b50d5e 0x2fec086823c80bb 0x2e42044c05d029a) (w 0x166c08b409d89fe 0xd2402e411788ca 0x796157805083bf 0x1bac44f8a191932))))) (q (q (q (q (w 0x5345fd80d90b0a 0x1abc4a1817d109a 0x2354044894f00ba 0x22460189468113) (w 0x17ec4db408983be 0x29420efc6a916f2 0x314c34e861f0bf6 0x77c10b823f0cee)) (q (w 0x22447686b1129e 0xd0c3fa875483bf 0x4340a689cf05aa 0xc7c02e8bef128e) (w 0x1ac44a78dd910d6 0xc1a11ec08911da 0x249411fc661169e 0x1a5c2f785c70cde))) (q (q (w 0x2044a2867707aa 0x250c5f78947021a 0x253c32581df0d6a 0x77e04488ed0d62) (w 0x1c243728283054d 0x1514105801d033a 0x1fcc3a0897b0a8e 0x89c33085370ffa)) (q (w 0x24d44d083d50b8e 0x25144a481d703be 0x2fbc4a3810d0102 0x253c6ec886b063e) (w 0x8f404488ed0d62 0xf7c44f419d80a2 0x2fbc4a3810d033a 0x253c0288dd910d6)))) (q (q (q (w 0x235404488ed0d62 0x43444389aa833b 0x1ac44a78bef128e 0x67413e808911da) (w 0x5c4657886a821b 0x1ad44a1810d109a 0x67402e808911da 0xcc49a405d91aa)) (q (w 0x43605e8c1e8113 0x256a0cec16117a9 0x302441b41df98ca 0x3022113c14d02f2) (w 0x14644ad883702d2 0xb442b82271802 0x164453e423d915a 0xe8441b42af8a72))) (q (q (w 0x2b945af804d1266 0x21d40ab8c0d01ba 0x215c1138329065e 0xb4456895b047a) (w 0xa8c10e8328844f 0x1ff43a082a704f6 0x49c32886610632 0x2f7a11ec17d0186)) (q (w 0x9e441b42bb81da 0xd4415d88751152 0x8f4606817d0242 0x300442b80c3044e) (w 0x486471802d115a 0x20da113c1bf1641 0x13146038059153a 0x24ca11ec02d115a)))))) (q (q (q (q (q (w 0x22b4016823d17aa 0x8f40ae819e847b 0x48401681df0242 0x25da016c02d1bc2) (w 0x2502016c02d0562 0x9846f3412189ea 0x62c112419f85ea 0x8f6002892483bf)) (q (w 0x2502130c2851ac1 0x14215dc94f078e 0x10c43dc42f38562 0x330217dc27d1a9e) (w 0x13cc24643038c82 0x217c5be88d2861f 0x353409689d286ab 0x267417582a9094a))) (q (q (w 0x1d04238827d1306 0x261c3cd86d50de6 0xd52096c6d70f22 0xd445d58b8d0a16) (w 0x16ec42085ef05ea 0x11a4307860d0b8e 0x224c5af881d177a 0x1b5c3cd86f3025a)) (q (w 0x183a1aac33708e2 0x9e423483511b7e 0xca46948d70873f 0x154c2aa85d50c62) (w 0x5a402c8b7106ca 0x227c2d6839f1052 0x124a1cfc641056a 0xe7c69043a78b9a)))) (q (q (q (w 0x260c4fb82d50316 0x1a521cfc2b509e6 0x11a430785c7021e 0x1234414861304f2) (w 0x1bc43cc880b16be 0x1cb439a86d5131a 0x227c46a827d073e 0xad42d684f306aa)) (q (w 0x2b5c69489ec821f 0xd563298815040a 0x2d7a087c10f0576 0x209c1cfc2a9131e) (w 0xd4449d8279037e 0x55c5fb43df8a4e 0x267443483fd8e7e 0x16b41ef8319065e))) (q (q (w 0xf7e13e82b5113a 0x209c17a84690ecd 0x1bc46798b5f1096 0xaa439d873f1432) (w 0xd14293893b037e 0xd5415d83df0696 0x43c44e88d304fa 0x16b444082b50b5a)) (q (w 0x1884671410f85e6 0x290433543458c4e 0xf7e26186570b5a 0x10c613e8e251ac5) (w 0x33c00880b109c9 0x183c22e8049134a 0x18841ef8347065e 0x16b43358625074a))))) (q (q (q (q (w 0xc3a058c4c30cae 0x1b543cc82970c36 0x1f2c3e488d311c6 0x10f60c988331416) (w 0xfa405480410491 0x11a45f980a50c1a 0x2d7c16a882d04f2 0x1cfc50c86f11306)) (q (w 0x9f40df82a90e76 0x171c069843d11b2 0x16a42b7888f0162 0x2c632b85ad0986) (w 0x214c16a8bcd0491 0xeb43148695014a 0x183c1f485c701a6 0x184c13c84690c1a))) (q (q (w 0x202c5af830f105e 0x1cd436a86f10f32 0x25b413e84f31a9e 0x2c449d88db12ba) (w 0x1ec2d4856f111e 0x16b4261866b0c46 0x31ba058c2b50cae 0x28644c6898305d6)) (q (w 0x11d41b986eb0dd2 0xa6c06c83230642 0x9f40ab8b91159e 0x124442d430f89e6) (w 0x228c45288ad061e 0x2c44538893113a 0x16a4310862300f6 0x130c447856f0cd6)))) (q (q (q (w 0xad4000810f0cae 0x22a03dc2f30b5a 0x19f460a408b8696 0x17541948d710046) (w 0x4dc304860d160a 0x6c2011c5a10ca6 0x212467987350de2 0x2092058c27d05ea)) (q (w 0x9f41a88279073e 0xff4433410f9136 0x43c18c832f1ac6 0x6fc01185ef0162) (w 0x2344494856d1256 0x2ed421840239136 0x179c2f7892b05ea 0x10c44d3892a8163))) (q (q (w 0x784495410f8632 0x18c416a89c91b2a 0x1540878d7106a2 0x15613c80b104fa) (w 0x24ac39981bf170d 0x24bc4e48d950af6 0x35c41a8863105aa 0x43e0c9853d04fa)) (q (w 0xcbc433815701b9 0x9e40588055021e 0x9f468c8b5f104a 0x15465c884880ab) (w 0x234413e889b0046 0x8e15a82f300f6 0x1ec01183551265 0x15650689288047))))))) (q (q (q (q (q (q (w 0x1ee44e856f113d 0x16a44a982fb12a1 0x24dc45086530ed6 0x20aa058c2b513ea) (w 0x21b40a9804d0742 0x1d1459b80d901b6 0x256c3988245109e 0x250c329835508e2)) (q (w 0x130c4aa89371142 0x9f415a80b10996 0x249415a804e8163 0xad444d404f8982) (w 0x16a4495892905f6 0x249c329804f0ed6 0x226a027c0b11246 0x80c49589291336))) (q (q (w 0x131c0ad86530b52 0x13c321827d124e 0x2202058c2f30046 0x13c058810f8b5a) (w 0x27d2027c2f30046 0x13c46888d7191a 0x9040ea40238046 0x24ac4cd8928809f)) (q (w 0xad444d85990b42 0x24aa058c8d104fa 0xad444d80550a4e 0x24ac0df82a880ab) (w 0x364374898d0ada 0x2c402a827d029a 0xad444d834911a2 0x186c56740558046)))) (q (q (q (w 0xbec3ce89468163 0xd45268bb9128a 0x56e31f888f0912 0x604418834d147d) (w 0x56e31f888f02b6 0x5260ad834d0291 0x227c449812d1139 0x13cc56a415b9142)) (q (w 0x15245164181829a 0x15641a481810582 0x7862d68831069e 0x255446b824501b1) (w 0x20c40a681e1126e 0x16fc15441e1830a 0x123416e819108ea 0x26344c189f71496))) (q (q (w 0x1bac3748a1913ca 0x13cc06c827d1292 0x78446a89351286 0x19ac26182bb02b6) (w 0x53419b8831030a 0x194c00086410b5a 0x78601180550292 0x179c1a486311ae1)) (q (w 0x24d417d89471392 0x912101c8d5128a 0x9f423880d91a9a 0x16b4293893a848b) (w 0x36412286e88697 0x24dc5af8826848b 0x33cc425817d02f2 0xd3e13e86e90e5a))))) (q (q (q (q (w 0xaa418c81bf0695 0x9141a7898d133a 0xaec101814d04fa 0x8c0f080550292) (w 0x5f427f8840848b 0x11c40c088d7159e 0xaec101824511a6 0x8c02a8149029a)) (q (w 0xd241ef418183c2 0x8c02a818103c3 0x1cc40be883c8303 0xcdc44f847102b6) (w 0x784449827d113a 0x1540a48181115a 0x186c4f540238046 0x52606c8dff0dd6))) (q (q (w 0x1542d688810045 0x2812011c2f3056a 0xf8a02ac67d090e 0x9bc38d415b8752) (w 0x213400a884a8303 0x80e2d18ca483c3 0x24ea122c4bf1231 0x28a21a5c947002a)) (q (w 0x5dc297434f84f2 0xe7e593890086ab 0xea627984f91095 0x183a1d6c0051285) (w 0xb5c68443df883a 0xfa6260813a87c7 0x14ca1fec01712b5 0x124442f443188c2)))) (q (q (q (w 0x57c5b8443d8a16 0x2dc028444989fe 0x21d40ab8ae4816f 0x11c42cb44619266) (w 0x129635989ba88cf 0x15da11ec23d1265 0x4b2255c5e90762 0xd41e3812d8d66)) (q (w 0xace159805089a3 0x260c39a833f17ed 0x140e17184fd862e 0x123e2478b8517cd) (w 0x63427d84eb0461 0x239c42382ef0dd2 0xd41e384710002 0x88611085e08463))) (q (q (w 0x2f614480bd0545 0x26b2177c6d519e5 0xd41e388431572 0x149e54f88608a33) (w 0x267415486ff0529 0x152e13e873f0e6a 0x415382610555 0x15a62f986a88abb)) (q (w 0x15b644d836b1139 0x51e0468333028d 0x51c48a82f91765 0x2452075c0b901d6) (w 0x47e0a3811f00ee 0xd820ecc1d90ab9 0xb9c42643338016 0x2244a242e791da)))))) (q (q (q (q (q (w 0x10c60bd84308113 0x1576475803511d9 0x23b22bac6311685 0x2aea2c9c8ef0982) (w 0x1acc456459782aa 0xcce00783328b33 0x8f626484bd0479 0x167e15d84c31265)) (q (w 0x24ca2d3c31f1721 0xdea2cfc59f0992 0x15e02b80df0e5e 0x9f45738e1f0e29) (w 0x32746a745b580be 0xaa44c788e68b6f 0x9f400085bf0b77 0x22743e6889e8b7f))) (q (q (w 0x173601188e88b83 0x16da2eec4c10a59 0x16fa2dbc27d00be 0x5241908475031a) (w 0x13cc0ab8b91159e 0x16fe15a889c831b 0x11e4361812f09b9 0x211c0c881830436)) (q (w 0x261c38f87230df2 0x263415481b9133a 0x3274679412f84fa 0xbb40a781108307) (w 0x6e642588690323 0x9f46798a4b025d 0x86e2df88ea825f 0x137601a8503078d)))) (q (q (q (w 0x272a281cccd11d1 0x1aa22dfc8d1191a 0x130432986a70ad6 0x255c26b824a8ad7) (w 0x32c258424b8c42 0xc6c21540cb890a 0x121632b8a468857 0x15b441e852b1141)) (q (w 0x355c3a2856b113a 0x195c4d38d41065e 0x12c62d088a30b5a 0x135e40c8ab50a35) (w 0xac418c899300a1 0x20f418284d7122e 0x135e011852b02ae 0x14c40a9846b1031))) (q (q (w 0x14418c83491326 0x228426082b10ad6 0x16b42bd836b09ae 0x216c2d088a30046) (w 0x135e32b8b370962 0x309c09c869f03e9 0x135c44e8643097a 0xbbc41e44b18962)) (q (w 0xc06180805085df 0x216c3cd874505dd 0x229c44b830f192e 0x29b2177c4f304fa) (w 0x1e145ef85d507be 0x1524318867f166e 0x194c2488d41065e 0x1b24175872287bf))))) (q (q (q (q (w 0x74191832108ea 0x37fc61481110536 0x216c0ab81491326 0x13cc17788a307be) (w 0x269c45288a7112e 0xac4028827d0046 0xbbe250807b0ca6 0x269c260824b1969)) (q (w 0x18fc4d143df8ca6 0x22b4177889289af 0xefc1ef88a109ae 0x1b946fb42ef8046) (w 0x70c2b6836d0e6a 0xbac53c822f0c5e 0x170423883c705ba 0x229c44b889d1772))) (q (q (w 0x227c1cb827d077e 0x1a843a2885a89af 0x245c1828b368a37 0xbcc329899d0632) (w 0x1d0437987e71032 0xe5c329851b0f4a 0x227c01189a7114a 0x152c456451b9142)) (q (w 0x1bc428583191942 0x14406c897d1326 0x146c41e81610562 0xe5c19b88a71142) (w 0x227c01189a7114a 0x2ad40a68d328a37 0x22b417681830222 0x275c26385a1057e)))) (q (q (q (w 0x269c452827d09ae 0x146c0118653077e 0x131c67b452b85e6 0x20f4158805109ae) (w 0x269c452851b0a56 0x224a158c8930046 0xac615882ef0962 0xbbe19b85b30a59)) (q (w 0x12c6364870d1be9 0xdce1b9819b0da5 0x227c32d82051411 0x22ac37d8677000a) (w 0x1abc1e344d78562 0x14ae41d8dfa8a37 0x22ac44f8bb90a35 0x1bea28dc4890562))) (q (q (w 0x146c15888ab172e 0x216c0a88bf88b83 0x2e2c29541518b82 0x19842bd86af115a) (w 0x22ac28d898502a2 0x135c44e41518562 0x176459b415182a2 0x2ee432d83090d3a)) (q (w 0x9e407843099a5e 0xc2437d40f182f2 0x54415888ab107a 0xc265ef8bcc82a3) (w 0x126e31086330935 0x2294297839715f5 0x216c2d9832f1806 0x19843fd877500ea)))))))) (q (q (q (q (q (q (w 0x228425c889f066e 0x2ad440c82b11156 0x90460144d782a2 0x7cc3ff8403022a) (w 0x146c09e84d68a37 0x54445082b11156 0x2c6c45044d79136 0x146c03a452b82a2)) (q (w 0x135c295881905de 0x22ac44d81511142 0x1d444d42ef8562 0x5444f898501d2) (w 0xbbc15888ab113a 0x206226bc1511142 0x54445084d7027a 0x1524676878489af))) (q (q (w 0x216c2d9832f1a82 0x227c32d833709ae 0x22ac177889d002a 0xbbe0a888a10562) (w 0x227a26bc0151139 0x222c44e80151952 0x1a646fd451b88ca 0x227c5fd89850af6)) (q (w 0x5342328117002a 0xac445582ef0a36 0x227228dc1511142 0x2284177851b152e) (w 0x14fc14b415182a2 0x1ff436a86190c2e 0x2bca177c7f313ca 0x1dc39c80a10082)))) (q (q (q (w 0x135c45540a18202 0x32ca080c4cb098a 0x284402844d78b36 0x30e06180508a37) (w 0xac46318645056d 0x269c11788a4856f 0x5ec2ee452b86d6 0x25ec34683068a7f)) (q (w 0x2ad40b386eb16e2 0x269c4528819102e 0x226c1b582b1112a 0x20f40af809c8b67) (w 0x224c4e585b30a7e 0xac444a86b31142 0xc642d088a30af6 0x1acc45089cb0ad6))) (q (q (w 0x14ac44f82b1112a 0x227415b85a11146 0x1acc45089cb1136 0x7d204ec2b1112a) (w 0x7e409c856b027e 0x1304418852d1916 0x190c250807b0cae 0x1baa03dc89d08fa)) (q (w 0x195c19c413996ea 0x27445641f58c7e 0x1ec24481f5013b 0x1404e407b8982) (w 0xa3435b409d913e 0x5d442d82b7863e 0x225444b842d156a 0x22b40a683970562))))) (q (q (q (q (w 0x228c44989a7114a 0x2744eb852d0b42 0x1432989cb1136 0x1bcc512409d913e) (w 0x11c41cb84a70f4a 0x14ac63d885a8a57 0x2c4440c883d08d6 0x1e7c37989e51b7a)) (q (w 0xac444a84a70f4a 0x11c44d388a5072e 0x131c44d889f113a 0x14456809d0202) (w 0x1e1203dc07b113e 0x22b409d89750f46 0x27603d88ab0d62 0x274080c1511129))) (q (q (w 0x1442b68a2a813b 0x22740408cd71146 0x7cc33087f30cee 0x27fc5c482470bce) (w 0x22ac04e84b9097e 0x1ac4080409d80f6 0x1404e889e82a3 0x1ec4558151115a)) (q (w 0x228435a810080f7 0x76c352409d80f6 0x7d444f41018bde 0x166404e88ab000a) (w 0x27445582b1112a 0x141a03dc07b1142 0xa24028409d8802 0x76e3108b6082a3)))) (q (q (q (w 0x1420f9c64d0cd9 0x68c02841f58616 0xa2617f80508347 0x31a151c2a300a1) (w 0x2fc02840c7851e 0x2e605c8050817f 0x14214fc29f00a1 0xa8402840c5818a)) (q (w 0xac632280508543 0x14217fc64b00a1 0x193c028430b8ca2 0xa1e14380508a0f) (w 0x1420d4c1a900a1 0xa3c15c41ad835a 0x6ce14781b28573 0x14218ac28f0629))) (q (q (w 0xbe4028429d853a 0xc36186805085f3 0x142295c5e500a1 0x273c028453f93d2) (w 0x16665db80508adb 0x142072c0e500a1 0x274402845b39352 0x179662280508b83)) (q (w 0x1422f4c28f0ce9 0x148c02845f395fa 0x17ee6e580508a47 0x142302cdd900a1) (w 0x2b7c0284607922a 0xf561ea80508c27 0xc4a30bc28f1535 0x2e4c0284313851e)))))) (q (q (q (q (q (w 0x188e62880508c3b 0x142313cbb100a1 0xa3c1e2462994fa 0x2f605e8050851f) (w 0x142086c10d00a1 0xabc028402d805a 0x3ae0758050855f 0x2532028c11f00a1)) (q (w 0x269c49d411f80ba 0x50c55b43c5927e 0x192e02d887c8c8b 0x174c307841d0aa5) (w 0x6fc13e85ba883b 0x269c4a388d50c9f 0xad444f802305e6 0x18fc331866a8ca3))) (q (q (w 0x15cc58287aa8cab 0xf1401a89468ae7 0x19fc143863c8cc7 0x19a60be88548ccf) (w 0xbe2336c65b186d 0x3822028c051028e 0x14562414799ca 0x19be0b88cec85f3)) (q (w 0x242228c2b108a1 0x196c5524091841e 0x24ec50682f2841f 0x263c5724675934e) (w 0x9f434fc1570552 0x24e469e82f3126e 0xad444e81bf0cea 0x19d64d3893b0046)))) (q (q (q (w 0x33fa352c74510d1 0x2a5c34e8cbf199e 0xf1e01a83c68d6f 0x124a0f0c1e110a9) (w 0x2e0c5d646b98f32 0x49a0ffc1ff106a 0x27944b446bd860a 0x4ac15346c19432)) (q (w 0x202c642848c8257 0xa9e39a86d50f32 0xdf42e985a30a9d 0x1b0e32888ec86fb) (w 0x374a328c6511299 0x85c30446cf8f8e 0x8e4392421795ae 0x2dac6bf4235846a))) (q (q (w 0x194602e86508473 0x27c30646d391da 0x336c063409f8a62 0x125424b86370902) (w 0x14c62d1837f0c9a 0xdf40338d1f001d 0x18dc23f85e906c2 0x193424a893d0176)) (q (w 0x2ee29885a306fe 0x17a41b0845507cd 0x168c1bf84810666 0x3c22a815a87cf) (w 0x188c1b0861c82b7 0x19ea24ac37f0176 0x16ca0adc15b08ba 0x1252298c6130c6e))))) (q (q (w 0x2ec298837f02b6 0x1abc471415b8b46 0xdfc05d861c892b 0x44a05dc15b08fe) (w 0x213c41588a11c02 0x1abc0168c2e8227 0x25b440988e2805b 0x56e03d86af005a)) (w 0x56c298c00500b9 0xf5c6c280bb0976 0x15b8176 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,66527433515093),(2,2072663),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,123703179010133),(11,138555177050236),(12,6653432566578965862614287772098630),(13,13892944031),(15,70126110122245297188110493),(16,463918596079820841),(17,16711688264),(20,116561655931021),(21,8449568167941815705733),(22,9298118372237341630516),(25,7895661374394757357609),(26,16979255381),(27,1116971880478416927),(28,9261337509272361509036),(31,123705729720465),(36,1108004270019068039),(37,15504023687),(39,126456656355462),(40,48362899556350420451467316),(41,2150190460839210870385625299820553),(42,8080642288718942806148),(43,3726571094802541314053),(46,14362288214),(48,262474421489161483201370275844),(57,562996688168673309),(58,544992734415675409),(61,1376296),(63,1139536064413335652),(64,2072805),(67,315820256148460409418912161107197832716433),(68,8412679184485817327657),(69,76170886965428710440149149),(72,13134550210374361554989),(75,28412966823211121684848671),(76,8560226109437797523465),(78,9076834032590415126728),(79,71939646569749314500960393),(80,569512871704852527901645709457),(81,1949907),(85,9298199470571108237436),(86,1121514519010648196),(87,127007486189744),(88,50583239548960),(89,16779108542),(90,9150634525732254580777),(91,1026874047126208553),(92,86321663205428),(93,125908578640073),(94,9002970478055991173172),(95,86321663090740),(97,117108525670452),(98,117107988668468),(99,702643465285042229),(100,9150598488138068787264),(101,1108004270018650259),(104,89464237222577361335427080),(105,138554371768461),(107,414377900465455112),(114,118761551192116),(116,8301989706253074374761),(117,5903674262249337397300),(120,7674768878700193783944),(121,1126020317460258973),(122,1121520015763562641),(123,3579051196404717658141),(126,454910296507981865),(127,1062977069368484009),(128,1126035162612236463),(133,423386197419933728),(134,9298118361792853803060),(135,16711852233),(136,32989040255008),(137,69521499525876708394606688),(138,127008962363560),(139,127008694149313),(143,16644751446),(144,9298113844446847803421),(146,67707225059972261620408361),(149,11437229051169432920091),(150,4612122915425703354421),(151,68627642574071256218776735126068305961),(155,135255903707313),(156,1265558229099184181),(157,139103322202328),(158,15101075601),(160,9076770979996205637767),(162,7010605009111549714582),(163,614083549339026091572433305720),(164,4612122914324044087328),(168,12013690932),(173,69218862427275754835222625),(177,711654512695975969),(178,7563957791726800871560),(192,1044947826982265005),(193,562979093835128840),(194,1121531562515243209),(195,12886278197),(196,1013428677374386333),(198,20771337609743357579689869806819074052),(199,32644797613767974040477737),(200,562980193548099613),(202,13134536697924534214661),(204,107598382910851810972770309),(206,4464580493530171252765),(207,477901982812807839588769955976),(208,4612077878329112600605),(209,95119098552372),(212,125905424130100),(214,125905692565556),(216,18791276573),(217,774711505958502453),(220,64078898313332905461866549),(221,89464348038147043567673352),(222,106115557081140),(224,4464580496829645897783),(227,8376892688969767052955846305038345),(228,10920936402533539455012),(236,93702081674230687441715241),(237,1130533264211607716),(238,4464580496828504924201),(239,8707709976289488240677),(240,9150598488138068492316),(241,544992184458731561),(242,12953395252),(243,89464348029149190027550728),(244,8486403079601895841820),(245,1121520016568869021),(247,463918595274367017),(248,1071980420265459854),(249,8523427206229543993549),(250,103915459944500),(252,118761685926023),(253,1806001728584532012),(255,5030515478852723785504544193970192),(256,8781695134059420057773),(257,1062975421241958576),(258,139104731275453),(259,12483674284),(263,15973703895),(264,307041168638452088749129244700),(265,1044961021591396497),(266,13134550210374361653293),(267,9335160517663089557693),(268,130857454665901),(269,1121512861085466664),(272,1135037413527748797),(275,4464607518978239553577),(276,13208337187768912715823),(277,108210298305266000844955695),(278,3547168),(279,463918596079820868),(280,262472305758287684308461592617),(281,1396146124410445839),(282,4464612022574645682223),(283,972894631259349140),(284,6896281739058409687844818612436996),(285,2231322579063310801896093310566414),(286,1121515618522071112),(287,36573991008493446672064585),(289,12101609091893742321705),(290,74357239909517294144897156),(292,131402243891334),(293,9076901592632139636936),(300,1121530462735098025),(302,137453383458975),(304,262463237633895815541051154436),(305,9298203975272059240620),(306,869298092913451057),(308,3800421137435417001991),(310,118210453299357),(312,7416370328337436999816),(313,954875284611965063),(319,1387177408666705956),(323,12550823988),(324,106115557072948),(325,609136020643681736443536408775),(326,1860034479557951543),(327,85771907293237),(328,1396151622304178207),(333,50583239688224),(334,12684927028),(335,12684795956),(336,11074183220),(337,9002857882567748780084),(338,16980123821),(339,11400650846885726822460),(342,954829648368926785),(343,127008962355252),(344,16712114228),(345,16711491636),(347,391851654850732063),(348,16644571189),(349,138552828133500),(350,909375),(351,76472970819351584565690561),(352,127557242003632),(353,16644374581),(355,544975689837969416),(357,139103657705574),(359,1639378441399271468),(360,128108205899966),(361,9113547359708362563741),(367,13909313462568936325175),(371,7896071240446439505981),(375,1697912591500353589),(376,307041168638452088749129302044),(377,16711688244),(378,106115557081245),(379,13909299928128272351273),(380,1116958684795822145),(381,3800484189479467655209),(382,1878056573977665577),(383,16980549684),(384,106115556941876),(385,1121531562515169481),(387,107598382910852910686052425),(388,869298094659068061),(389,16443416628),(390,139100905914420),(391,20771337624603474639971722296952266783),(392,139100905914525),(393,702644564997996597),(394,1135012671898484789),(395,34088887443509),(402,1139537164662710374),(403,106115691282591),(404,12953575596),(405,463926292795531337),(408,31434469634430462828216328),(409,981900731069595794),(412,16980558068),(413,463904850170945568),(414,11474370266437979136041),(416,7261357684284088551168453196193858),(418,74053827750395782869803165),(421,8486515701484524347494),(423,8301971688004395319432),(425,80273342496835),(426,123709018349727),(427,136904768757973),(428,13909313462568936349751),(429,76473561128672742153453756),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,1035951067986968641),(436,107599010100150317097787465),(440,1134986279256858657),(441,31435797993682744155455493),(442,15052921508301967499268),(443,89464975227449398050234376),(444,127006478434344),(445,1387164214124494853),(446,1099004218328064201),(448,1139538262832316561),(453,9297870650064822001717),(454,76472970778817538450620616),(455,4706083592785844875715963922743428),(457,1026943868732211265),(460,423386198627844103),(461,262474421489152474352848510994),(463,334876068919159280285525790960335214231686),(464,7416370328338242347144),(465,12101532542244949114885),(466,972895731106570441),(467,110024793861848718532845612),(468,954848891298914397),(470,139103255052384),(473,188022327394323),(475,963883583378350214),(476,1035941177416278150),(477,84936373348858888844771381),(478,864770299802419233),(481,6896593732291355463455466140115026),(482,116556286443604),(483,8322211925),(484,886464203882927368394676707396),(485,127557309161648),(486,31133566511758590756855849),(488,4464580490782197588004),(490,16979968052),(492,584371778990724007074964283556),(495,1121523865665331400),(497,169329153237045),(499,567042432309136510279140540469),(500,1139547610023682263),(502,66527433056285),(503,14698561690),(504,74357424381469331744735432),(505,136905573982409),(506,125907840344228),(508,112709740839044),(510,138555176222816),(511,113809252466820),(513,15504023718),(514,120406322233476),(515,127008962519209),(516,1139531116745236680),(517,507587455961990950708201242668),(519,8449626716386238996613),(520,1603340298196131908),(521,1008923972664475713),(523,85837127740363342447116317),(524,107598235323386772811522116),(525,130567973429475023482552332),(526,1044961021390094500),(529,108211478896886720404004943),(530,7416460400330923974791),(533,14352044306644888641580),(534,309516143387834301619544260616),(535,186923151433747),(536,1013428677172764817),(537,13208332683068297371689),(538,108202698242201286787850313),(542,75567051073711091548348470),(543,1040457422366949576),(544,84936373348858888844812341),(547,136903627808916),(548,4612068861783472054280),(550,229251865813028),(551,262472305868950137102397882384),(552,1121520016703430708),(553,128108607766600),(557,127007553233065),(560,84634105432843987058434089),(563,414379000178384913),(573,257519336601526065335468851208),(578,1121516718235771078),(579,137453651599507),(581,16980304065),(583,462835528747471249291685814464702667276343),(584,137455665160351),(586,138546586066998),(587,118761551593620),(589,1130522268021588116),(590,1031441426146369683),(591,1139540462594072724),(593,9003056068993060839629),(594,65591309826833867824857160),(597,1044962121573064870),(599,118761685827734),(600,6247229765881876970832994345467908),(602,972895730502197383),(616,436896998315450421),(619,127008694149296),(621,3800421132488285790237),(622,391859901187940405),(623,126035128804232467466305562),(624,206716307021865),(625,9261373541367915528231),(630,15237483539476121313335),(638,35738154885173),(641,1121520015158870080),(643,16443547700),(646,15973490847),(649,3837215527698396659729),(651,10331311667556605763625),(652,7084252339178490732608),(653,1013428127953821748),(656,66527433597021),(657,959376132037197876),(659,8080619765770184294430),(661,16979959860),(664,16980295801),(669,1387177409069375541),(671,139102650622004),(672,869299194305052705),(676,16510574782),(677,129359674862200497646247966),(681,1062977070777794724),(684,125907840344240),(686,1139528367697559616),(689,8486529200182671515712),(691,2398324448454615752712),(692,15503843518),(693,9187528011130022199486),(694,16980082740),(695,136904768676053),(697,609138438975003867262011965606),(698,1892579),(699,1071984270166769830),(713,9187455935386055524416),(714,1040457422299799716),(715,2398355982998258835464),(716,564565040962561218605871243316),(719,1135044009858662472),(723,3394583751268703141919),(724,136905708314840),(725,12101528030948740333609),(730,3726571095902254342182),(731,454903698230255657),(732,1032518466029992391832404197429),(733,328793012723589158),(734,2072825),(735,1121520008716419126),(736,16980123700),(737,10921017467326362361892),(738,127008962699471),(742,136902620020800),(743,201218077605934),(750,136904298913952),(752,1135037413527748780),(754,1107989422853562420),(761,797224555756265524),(762,120410818732189),(765,1139516270854783028),(767,8818485025670910410912),(770,16979845172),(771,783720903834050612),(776,31133566403654604560826376),(777,8560320698774203703348),(778,563009332753899549),(779,75264081897717704300724277),(787,8449626711987856973876),(788,1044961022799355956),(791,15827783844637757218882),(802,927846536733384838),(805,153936527073297),(807,463910897484996649),(808,14362878038),(810,76473745614134475029651656),(817,9335088446873300566118),(818,1099005318041018569),(819,9076897086833086128180),(820,9150598476589773553692),(822,118211795796118),(823,123708816744605),(825,1540287703248609299),(826,75263565325831590744875039),(832,74357940935341591244529842),(834,123709018349725),(836,1108005919353659527),(837,136904768790744),(844,1044961021591560365),(845,102770059001129490444623923),(846,16980476092),(847,29319144598014989129007135),(848,1540284404713701407),(850,9076752953499510800414),(852,1949886),(853,9298185943824139460677),(859,1139534415213011132),(860,235851418869828),(862,7121222423158889545868),(863,3210116313280856645670),(864,1878051627853119541),(865,136903559659584),(866,1787965337157812228),(867,9187541525778134745284),(868,1823994134176776196),(869,1842008532686258180),(870,153933708501000),(871,15680200893645992788004),(872,3837283095438648672264),(873,14362001472),(874,3547445),(876,609138438975003871660595593416),(877,1950114167545806889),(878,8486511133003174191143),(879,169337474703413),(880,3481873),(881,1878046127945891859),(882,1751958533056086060),(883,1769972931565568044),(886,10331293683944152965152),(888,3514649),(889,3547417),(894,3416349),(897,3383583),(898,3514655),(899,9187491964187369340992),(901,16948995741288587545664319651470950404),(903,423386197755600928),(904,1013428127752855750),(907,3481897),(908,3547433),(909,1044947826982125741),(910,14499618272979467206722),(911,1783483730447679532),(913,1819512527466643500),(914,4464580474287509905446),(915,14942340130748496445506),(919,2531609),(924,62870636653085369849487502),(928,3547447),(930,135252883529885),(931,1261048032200564767),(932,14462535618802949144606),(933,32038895686789422668677150),(935,80273342496875),(941,7674633752569565028488),(943,62870636653085369849487496),(944,3252549),(945,1117016417009041568),(946,15385071003414905135109),(950,11363757359288130379812),(951,134704872775837),(953,3481929),(954,3514697),(955,869291495843684413),(958,14610298737421724516418),(959,3219821),(961,16980541645),(963,1026900988382969956),(964,139104596902045),(965,9298203973619302129836),(966,900800198816596040),(967,954843394345042004),(969,18791276609),(970,9076843046387410395302),(972,3514709),(976,1112516666678870180),(977,15101264077),(979,864771401797632064),(984,1134987379439861884),(986,15201058422391413899296),(989,118761685917903),(990,963850593599782998),(992,51682885672992),(993,454911396825079849),(994,255046176679795866753950859272),(995,3481957),(998,3210116313280722427957),(1001,3481959),(1002,1860038328989442086),(1005,80273342496822),(1007,1035908187637710950),(1009,1008886589873487968),(1011,153938138046481),(1012,1860053722890649650),(1013,657604719426961424),(1019,1040457422299799725),(1020,7637744768021773295756),(1025,1117012568181407864),(1026,3121473),(1027,1396151622304153631),(1028,1697907642758242340),(1030,2293921),(1033,544992183452082217),(1040,1044961020786090148),(1041,1071984270032773325),(1048,136905708183753),(1058,1139538264443338948),(1073,906280312082334367367880622150),(1074,711649014467035166),(1083,1031441426750709908),(1084,1013427027637182621),(1086,153933574184968),(1087,206716307038249),(1089,56825601668094157741260933),(1090,136905573966025),(1092,15237573608719084118071),(1093,1013427028107010208),(1094,123709353959584),(1095,139104932782281),(1100,544992733543440434),(1108,153934379606033),(1114,1139529467276443844),(1122,544992733543456821),(1147,15385039467770274086965),(1152,1108009217821417670),(1153,129757875667113),(1155,1139545958541377694),(1157,468410098126192657),(1159,122407650373614628820762655),(1161,1026930674324283446),(1163,869299194304897169),(1164,9076770979991910400132),(1166,1116972980930379896),(1168,15101264079),(1175,8560316177031829520541),(1189,123709555343393),(1200,13208337187768711503919),(1208,1012738319093439253098075930628),(1210,16980304079),(1213,3416421),(1214,51682885550112),(1215,423386198426517512),(1216,436896997308620808),(1217,169328817659957),(1218,14429986988),(1219,3383639),(1220,1135034664748851407),(1222,3383607),(1223,2547993),(1224,154485544902706),(1225,34088551882784),(1226,127007351972033),(1228,51682885238803),(1230,170428463505461),(1231,9335174023512558469308),(1234,118761685926038),(1235,2040039),(1237,1387144422915194909),(1239,16980582636),(1240,1008892084880941089),(1241,9335034403677772824780),(1242,2535563671855448907461402672087084),(1243,16980566252),(1244,7563957791725995540620),(1248,9150310206077084893214),(1249,163281503690788),(1250,7010555477762455625873),(1251,18791276575),(1259,1121531562716569813),(1260,8560320698775009566884),(1261,586846752337617685906125824068),(1262,1108010317400170694),(1265,4501446951832616607794),(1266,3416405),(1267,9335151505515361149124),(1271,8486529217774857560160),(1272,1099008066954502308),(1273,16980287693),(1275,169328482099236),(1277,16980418748),(1278,139104663568468),(1279,16980492503),(1280,262470492037476332793191841836),(1281,544992733677674534),(1282,968384434159108228),(1283,75264709114047156185727048),(1286,463926290647785513),(1287,3088693),(1289,3726571094802541387808),(1290,1139534415213011092),(1292,3416373),(1293,16980222140),(1294,1044962122311327951),(1295,2793781),(1296,99135754568056224505733137),(1297,3136315825087154921508),(1301,126039851215756280784781365),(1303,900806791725064255),(1304,3383655),(1305,8449590689239293116622),(1307,16980287676),(1309,1139547610493419735),(1312,16510787774),(1315,1108005919353659590),(1316,767554863252613549362604507166),(1317,11363757328498919055401),(1318,139102583947318),(1321,12101532540045925842961),(1322,1135017063770292289),(1324,12581147876616525348872),(1325,1126020317795573917),(1326,124830815355190006914932806),(1327,13134545706772720951337),(1329,7010605009111549714574),(1330,76473634987712128990503090),(1331,130857454403665),(1332,8412616123095850721344),(1333,105561505669174),(1337,9298230997419579539660),(1338,954868682508214356),(1339,16845750444),(1340,3210102802481504731174),(1341,1071984268556165296),(1344,11474352250389262934082),(1345,139104596779165),(1346,1135023660840157249),(1347,16711868629),(1351,1026930671908069430),(1353,16980558037),(1355,15101239497),(1356,137455464202303),(1359,120410617405597),(1360,229254349103172),(1361,1387144423049437213),(1363,1139538264443338916),(1364,267426484283635819374929559620),(1365,12545173125541533229092),(1366,860217767947927560),(1368,71333560125763489279221905),(1369,23958126600),(1372,105563586043937),(1373,279253416017133576),(1377,3837138962656239288328),(1378,1135043453593067585),(1379,47834259308576),(1380,47834460635168),(1383,50583239802912),(1385,1396151622304055327),(1388,93393356942914879471820836),(1390,170427993727014),(1392,9150598488138068517021),(1393,7084207323526202368121),(1394,153936527171616),(1396,15100797073),(1397,136903627808937),(1398,10920927395334150496294),(1401,1035942826683719814),(1402,1108004270019092630),(1403,1130534363924660398),(1407,9002984003701568995476),(1408,1013428676367474833),(1409,9298185943824139755625),(1410,130857454641328),(1411,10920940906132697063462),(1412,13208364209916567248966),(1413,15237506058024617959494),(1418,1130530513351966886),(1419,16510337196),(1420,109960826789897),(1422,267426484283635815526437519368),(1423,8560302678878136615108),(1424,4464607518978239553574),(1426,463921344993206345),(1428,136904834842678),(1429,9076870067985173766183),(1430,136904834859108),(1431,584377824689800799288105926788),(1432,1108009217821417622),(1433,1035937873579024425),(1434,95668787273879),(1435,16510361772),(1436,139105000005820),(1437,1035945576267300947),(1438,123709017759848),(1439,65289927286993155009855620),(1440,1071983718196297894),(1441,2048231),(1442,139104731693249),(1443,24092344328),(1444,1139547607807819828),(1446,74357498236005664011894916),(1448,8301827554674377588872),(1449,6936718953624775065733),(1450,1139538264443093156),(1452,1117012568382709880),(1453,9298194926832661831741),(1454,9298059818841827450941),(1455,153938137784337),(1458,135251608567967),(1460,1540287703248683081),(1462,3837283095438514454536),(1463,154487558414404),(1464,414377899525931016),(1466,1878047778421571637),(1467,2150190453584585897409895756611588),(1469,13208364209366676987945),(1470,436900846740611103),(1471,9003024536098215444676),(1472,1139531116677685405),(1476,16980304062),(1478,106115690315806),(1480,414377899123466272),(1482,9335020881329924489350),(1483,139102650900639),(1484,725166955476254736),(1485,16644571177),(1486,108202698242201285109932073),(1487,591805464962424588981524570308),(1489,981897982156210240),(1490,954875284611965093),(1491,12101519022650443767849),(1493,869298093987987615),(1495,66527433596959),(1504,9150553421901131186296),(1505,127558852591782),(1506,9298194951023394496617),(1507,71335183677961896652873934),(1508,14905446628855839596585),(1509,1013416031648350367),(1510,869298093987979421),(1511,127558852673712),(1512,120410953269398),(1513,13134568226422474448964),(1514,544992734415757344),(1515,4612077878327770497053),(1518,1639378441399271473),(1519,12953534641),(1520,4464580462741496823816),(1521,153934379614213),(1522,1117002668415320073),(1524,1121520016569286852),(1525,7121289985949593681950),(1526,4464575992129231691817),(1527,2072807),(1528,1139538264174731440),(1529,106115489849489),(1530,136347764326487),(1533,8121024544),(1534,544994935452770340),(1537,1892542),(1538,25300303880),(1539,66527433064456),(1541,27918278760),(1542,18858582120),(1544,127008761372873),(1545,12101532530700077023273),(1546,981897982156275784),(1547,1396172513025105961),(1549,1139547059529613432),(1550,10920940921525859852293),(1552,3837138962656105070600),(1553,1860038328989499447),(1554,5030552625516973389041000359534712),(1556,3800358072196891148295),(1558,154485075099686),(1559,138551350992993),(1560,9298285048309339881502),(1561,3726656680789190901768),(1562,118211795820679),(1566,1117015861279785025),(1567,544992733207896100),(1568,2941239),(1569,16510189727),(1572,1134960438653132854),(1573,1040450275608510671),(1574,15436906723),(1578,18790735901),(1579,120411020517574),(1580,137455463833775),(1582,7674633752569565028492),(1583,137455463686303),(1584,53198639737299335484866695),(1585,136905574121688),(1586,66527433596957),(1587,9298194966416557285481),(1588,118211594469526),(1590,1396172513025081351),(1591,421967749342159459622661963987299036446724),(1592,215511728767022),(1594,2293897),(1595,1531279404817883141),(1597,123709018071197),(1598,1076486768202145926),(1600,16980590821),(1603,15503728817),(1605,123709488275606),(1606,1121515610669908022),(1607,4464580486932766097461),(1608,544992734415683601),(1610,1387177408263913501),(1611,1531279404817883209),(1612,1387177408398270493),(1613,37480722203628425615786021),(1615,1035953266741813289),(1616,16980582590),(1617,9150490359409638965264),(1618,1062977070509400240),(1619,127557309030589),(1620,123709488177312),(1622,74960817064825511073480744),(1623,35737819324447),(1627,1121515068766961812),(1629,32988906012704),(1630,123709555220671),(1634,139104663568484),(1635,15100805201),(1636,1098997070630109317),(1637,1121515068766961797),(1638,16711950537),(1640,1035937873579024438),(1641,262473514684107295089345601574),(1642,3800466176181677662239),(1644,138003206561927),(1646,1040457417802956932),(1647,1556655),(1648,1581231),(1650,972894630990553221),(1651,86871821705350),(1652,15101255881),(1653,20871848040),(1654,15101173920),(1655,123709555220639),(1656,163281637924902),(1657,1387177408264028189),(1659,123709555220637),(1660,1108012517094449353),(1661,15100805265),(1663,1139534415213011140),(1664,4501446954581060010003),(1665,1892571),(1666,188022595969055),(1667,127008962699465),(1669,124808865546388),(1670,1695934),(1671,16980303935),(1672,136904567349461),(1673,11474370266987869519910),(1675,153935990218760),(1677,15100780689),(1682,1035953272043544681),(1683,89464347867006408832720904),(1686,76473745596118427051294889),(1688,16711983320),(1689,123709554950289),(1690,247607956756593339174915981316),(1691,136905573990601),(1693,1400686560898859058),(1694,136904567431383),(1695,18791014429),(1696,13893116063),(1697,1008926177124515936),(1698,8412724196295184293984),(1705,123709488275616),(1706,7121298993149788815517),(1708,2150190453584401461496005454520324),(1710,8265123243004034785401),(1711,9076870068535266394247),(1714,153933708402696),(1715,127007083511974),(1716,1396172513494884393),(1717,66527232073769),(1718,29058736169),(1719,1387144422915153961),(1722,1697913688528707625),(1724,137454927274174),(1725,954875284611965077),(1726,270245117116547080),(1730,15504023750),(1732,1697904892972613687),(1734,1139514613868970012),(1735,1860043276791988297),(1741,1139536613296603300),(1744,9113790580479540109508),(1745,136905574064329),(1747,9298190405637694103591),(1748,15503728799),(1751,119860593524790),(1753,1135026966690889852),(1755,1035947774888738918),(1756,562997787881906205),(1757,16510730467),(1758,153936527368209),(1760,125907236135081),(1762,1433759),(1766,1139534412461113501),(1767,12819202207),(1769,13134550211474074664996),(1770,9150454358652784410640),(1775,1013419878059147280),(1776,10805518440),(1781,869298093987192865),(1783,8301899612812734611484),(1785,15101190304),(1792,8486511172590022500448),(1793,463918596079869984),(1798,1265568125979082825),(1802,89464348029153588610990121),(1803,1031444175731146949),(1805,188022797295635),(1806,11363649245956488470569),(1808,15237474527328594223145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa459b85f91b41 0x2e8c29388428b67 0x16ce19485b28a4f 0x17435a800511f6) (w 0x56c6e085a30c9a 0x2ec25d86af06fe 0x120423f833282b7 0x1ac42d988ee8bd3)) (q (w 0x168c1bf864d1b82 0x56c25d83ad12b6 0x21b22d9c0bb098a 0x44c60385f502a6) (w 0x380441588a100b2 0x11a46a183d71b0a 0x131422e845502b6 0x235a089c5b30176))) (q (q (w 0x56e47781e50222 0x53c415808710d9 0xbb40ad814d02ba 0x9d40f2845b0976) (w 0x1314477837f0b46 0x3cc42740878176 0x18342f78207010e 0x1ac433e88ef04ea)) (q (w 0xeb44ad81130b46 0x370405d84c50976 0x9d4160408786fe 0x256c2d186b111de) (w 0x2ec26284bb075a 0xb0409b88ee81e7 0x168c0adc5ed0d62 0x131425d83ad12b6)))) (q (q (q (w 0x3fc47743d78176 0x3cc6a185d30d62 0x256c08985a3010e 0x2ec26284bb075a) (w 0x103c1f381a8810f 0x18dc23f89d906fa 0x21e2d1864d010e 0x3ce4a9881311ad)) (q (w 0x11fc1be833319f2 0x193431686370902 0x2ec26280871142 0x30434c81b281ff) (w 0x1b5464a884f10ee 0x168c4a9887f0ffa 0x1ac447788a10226 0xeb44ad80ff010e))) (q (q (w 0x2ec262818b0976 0x1fdc01581b28667 0xae07f80870666 0x2284015859501e5) (w 0xae05d84c5010e 0x18c433e837d1a85 0x178c54c82aa81e7 0x6fc3fe8b210e82)) (q (w 0x22844a98e0110fe 0xd7c0a8863c81ff 0x12c6c286130bd2 0x3cc07f85390cca) (w 0x168c32688d707ae 0xac04380bb098a 0x17540d685528057 0x78c04c8be081e7))))) (q (q (q (q (w 0x235c4a98e01037e 0xac3d086590316 0x131404388a10226 0xae1bf85a30176) (w 0xb4055881312d9 0xac002807b0d5e 0xb605d84bb00ba 0x21e05d84bb00b9)) (q (w 0x1a9c0028329185d 0x18c4015802d1b82 0x266043837f0c56 0x13b2055c47f07cd) (w 0x1fcc06c86610a3a 0x1cb439a8a190de2 0x30bc22d896d13ee 0x1401581130d5e))) (q (q (w 0x27640d4818b010e 0xb604c802d0b46 0x12ec46a80050929 0xae016802b0176) (w 0xdfc3d080f3166d 0x12241df84a50b46 0x132401584c512b2 0xefc252402d8176)) (q (w 0x132401589590912 0x30f2043c0bb098a 0x2ec26284c90056 0x18b415088768133) (w 0x168c079802d166e 0x100c4b5402d86fe 0x23e207fc1b7037e 0x13240158099005a)))) (q (q (q (w 0xac4a68bf50176 0xb605d84bb0992 0x44204cc0051299 0x2fd2089c16105da) (w 0x1324015894d010e 0x67a043c0bb0976 0xd4441a8873023a 0x55c18c8855009a)) (q (w 0x6c406d814d02d2 0x1cd43788111062e 0x37ac06c411d8532 0x1cd44c686f1133a) (w 0x47414b82d50e5a 0x2ac43b88e104fa 0x62c26289590ab2 0xb405d84c90056))) (q (q (w 0xb0c04382750356 0x2ae05d84c9005a 0x309208ec11111c1 0x21542348279093a) (w 0x55c0b0883510e6 0x1324015895902d2 0xb20a8c0bb098a 0x67e05d84c90586)) (q (w 0x7dc06c81b71859 0x215424e80c1195a 0x238413e811105da 0x25dc016808704ea) (w 0x2ec264802b1b36 0x168c05589d91a16 0xb60cf81d706fe 0xb40b5815111f1)))))) (q (q (q (q (q (w 0x1324262802b12b2 0x6b4151402b8176 0x1b543b68808805b 0x62c55540878ffa) (w 0x2ae2a7855106ca 0x2ee0de85ff0a5d 0x195c260828b0909 0x67e34d89aa82a3)) (q (w 0x5464d3840102a1 0x175c50d81010621 0x1a4c249410188ba 0x78e6dc83c68357) (w 0xa2e32d82ff0671 0x1942150c05f058d 0x7bc49142c7800a 0xad615a807a8667))) (q (q (w 0x106411c437f81fa 0xbbc0cd8aa10822 0x1fcc4bd89e506d6 0x200c4d38db68337) (w 0xb1e24582c68473 0xf5e2eb86df0d39 0x163c0f2c1e500f5 0xacc002811e87cf)) (q (w 0x157469688f8881f 0x34b44a64411877e 0x20a220cc3bf000a 0x1bac23fcdbd15d2) (w 0xdac657886b1456 0x198c00289350afe 0x106403f8c1b134e 0x1fe20782c70822)))) (q (q (q (w 0xdac4fb83c90335 0x31b43fd87750daa 0x9f429b87fd0e82 0x1fa0cdc7f11462) (w 0xd6a03fc00500ba 0x1804294435b8c92 0xd6c0c3829f093e 0x144a684c70caa)) (q (w 0x269c0f78662853f 0xb1c14f8c1b0112 0x14c403f807b077e 0x226365837480ff) (w 0x1e5a14fc3211339 0x325c1b5857f0d9e 0x113c3b0801886b7 0x15fc18340198efa))) (q (q (w 0xdd662488d2860f 0x4861d4812110ad 0x23521d4c1e3109d 0x103e46b88d3002a) (w 0x267a208cccd1249 0xacc03d429d853a 0xd9435c87348567 0x16f408f44199306)) (q (w 0x9d613a807a889f 0x2e720d4c1a900f5 0x1d7c30344819882 0x1e32242c75b0be6) (w 0x1abc3f1449587ce 0x127e2d7807a893b 0x3460c989c301a1 0x179c21f8c8714f5))))) (q (q (q (q (w 0x350a252c5911b0a 0x13262e28591160a 0x350c28ec5751439 0x240c22d859d083e) (w 0x107e2f3820f190e 0x18c425b8b350af1 0x300c5a180a3065a 0x116e32c85e70762)) (q (w 0x182c23180751055 0x2cdc19785db10da 0x13246a286591806 0x249c4d38959190e) (w 0x107c22d8d43132a 0xaaa20fc5e7041e 0x1d041c88b4309c6 0x162433087fd1b12))) (q (q (w 0x269c4ac86590bce 0x235c20f89430632 0x2bc6818d42883f 0x107c4938995190e) (w 0x25442038114815f 0x1ff2057c32d015e 0x2bc60141159ada 0x30441d589dc815f)) (q (w 0x186410a43ab8cb2 0x85610882f1052e 0xd42178c26f0449 0x269c4a344078652) (w 0xce0198924883f 0x116e0b5815510d9 0x209a264c16b1361 0x138e4148835002a)))) (q (q (q (w 0x21ca298c16b1055 0x57c42a455182aa 0x1656675899c8abb 0x269c46d80210569) (w 0x323426388d511a6 0x33422d7c5150982 0x20722d9c913094a 0x1d42ffc8411a36)) (q (w 0x13142d988d107da 0x14542d788e1081e 0x184e2d288448b5f 0x30fa30ec64713cd) (w 0x188e2c580b70326 0x1ea31bc5a106ad 0xb1c3d8464995d6 0x195635a891c8ca3))) (q (q (w 0x22d2331c0050f61 0x1f8c1b08655097a 0xd7432887a719fe 0x194633187bd0f62) (w 0x21922d8c5b100f5 0x1ad43d38b97175e 0xd7c1b087110fc6 0xd7430e87870afa)) (q (w 0x24741b18c110fbe 0x10144d98c15111e 0x19443d883ff07f2 0x2e5c06784b28c3b) (w 0xd7c35a87a70cb6 0x1ec420289b306c2 0x194426983ff07f2 0x197c28a861d077e))))))) (q (q (q (q (q (q (w 0x1ec30987868967 0xd741b1858f0b12 0x57c6e680128cab 0x27fc2f78bfb029a) (w 0xffc1fc84051366 0x1e9c30e86550ca2 0x1ec425987e3058e 0xdac1dd80d88967)) (q (w 0x1ec12c87e302d6 0x18fc11c80fd0afe 0x10144d984b31006 0x18741ff83f90f62) (w 0x185a12cc6510f1e 0xdfc3d343bb8c26 0x200c1dd878704b2 0xd741b1861d0966))) (q (q (w 0x1ec420286510f1e 0x191212cc3ff07f2 0xc2c05e437f8086 0xeee0b38530817b) (w 0xd3a0b9c1730849 0xfdc0f9434f88d6 0x27632d809c83e7 0x310a078c46301e1)) (q (w 0x196c12544258cb6 0x12ce2be88628497 0xf1a1a2c16f0689 0x5b402841a18342) (w 0x27e235809e80a3 0x1ea133c26700f5 0x69403d426b84d6 0x68e0d1807a834b)))) (q (q (q (w 0x1ea12dc25b00f5 0x167403d45318b4a 0x9de13b807a8b3b 0x1ea12fc25f00f5) (w 0x1b403d41ed83da 0x18e031807a80db 0x1ea033c06700f5 0x73403d41cb8396)) (q (w 0x69e0d3807a839b 0x1ea035c06b00f5 0x75c0e9407b83ee 0x7460eb81d083a7) (w 0x6ca0dac1d70369 0x75c03741b383ae 0x1c60eb807080df 0x61a0fbc1d70585))) (q (q (w 0x964145418783ae 0xfe41ff84051366 0x1abc0ebc6510f62 0x1982145cd4304b3) (w 0x16843c6891d022a 0x4562bd85a30a62 0x2474161c6b103ad 0x260c3a587248b4b)) (q (w 0x8ac2aa85070a76 0x7241bb818b0416 0xd741b1874f037e 0x1b5438c874100be) (w 0x19843f88a310ffa 0x8ae08a87db03ae 0x35741bbc4bf163d 0x33743ef822b0f1a))))) (q (q (q (q (w 0x10141fc835f06ba 0x8ae0eb811507fe 0x184e28381a90aa9 0x154c2ea83270689) (w 0x62c00987a70aaa 0x30fc16a82ed05c6 0x184c3ed827d1132 0x75c1ae83630456)) (q (w 0x1f7a115c865022a 0xddc3c685831b0a 0x4541af835d0fc6 0x185e35987a6864f) (w 0x75c11586af064d 0x195c26183028457 0x75c15a86168607 0x101469e8d43064f))) (q (q (w 0x8ac48e83f907fe 0x6cc17986168c3b 0x15546a1821f0c3a 0x24743208d3d0d8e) (w 0x75c1ae83630456 0x4541ff840507f2 0x8ae0678c68822b 0x6ca30ec6b11239)) (q (w 0x1b1c2aa8645843e 0xd7c11546518c82 0x45608a812906c2 0x8ae2aa86450a9d) (w 0xa2a322c1a71041 0xfe41ff840506ee 0xd741af878d0b62 0x2945f980928517)))) (q (q (q (w 0x34c11085ef02fe 0x1ac4307860d0f4e 0xffc1fc81d70d06 0x9643f1422188d6) (w 0x1e1c015878c86bf 0x7421bbc58b0b1e 0x14c430941d18482 0xffe08a87bc87f3)) (q (w 0x1942202c2fb0fb5 0x4543c346138b42 0x1e32202c4050ca3 0x1f7c1b180fd1822) (w 0xa2a202c651080a 0x198432ac7870b12 0x2d32331c405022a 0x6ac47b466586c6))) (q (q (w 0x25ec4f2836b060e 0x150c0d58c8e8cf7 0x21e3f989e5010e 0x21c2a2836b0515) (w 0x198c3f982ef12f6 0x1e1c20281d70caa 0x130448c4087822a 0x45632b83270fc6)) (q (w 0x21e043891d080a 0x6ae043856f0f1d 0x1f6c145c1bf0b69 0x1e1c0d585ad0f1a) (w 0x269c3ef81150c26 0x199208ac36306ba 0x96448e41ab8b3a 0x4542d24259822a)))))) (q (q (q (q (q (w 0x33dc189849a85df 0x11f41ae89a51686 0x1e9c043878f0972 0xc9e12c87e305de) (w 0x2a5c23e865b073d 0xbbc3d383270972 0x21c3c782590fc6 0x33dc0638496810f)) (q (w 0x19c44f140c786ba 0xecc1d18d5916ee 0x1f1429b87710f3e 0xbf40688251072e) (w 0x127c3c6878700be 0x19ac418857b0b42 0x2fa43ef862d08de 0x1d3c1a989a70c86))) (q (q (w 0x75c17180870f7a 0x18741ae80c70f4e 0x31e0eb80c70f4e 0x1f6a068c9830fb5) (w 0x9d2128c319133a 0xb541a8824d1c2a 0x1b5438c858901a2 0x155a068c74104a2)) (q (w 0x9bc11581b30c06 0x18041aa425984ea 0xa640c585550aae 0x193412c835105aa) (w 0x1b5412880d10f0e 0x5dc1b1835d0e82 0x131c48e82c30f4e 0x34606384c50f1a)))) (q (q (q (w 0x160c1978c030fbd 0x1e9c06887fd0cc2 0x1e34263891d0586 0x1e1a068c0c7098a) (w 0x160c2c487df094a 0x946043878d0cc2 0x183430585310bc1 0xd3c054824900ee)) (q (w 0x1fac078827508d6 0x5340a9804d00be 0x315406c80db0026 0x219412887fd0de6) (w 0x1a0c16187a701a2 0x2474262878d03ae 0xd7c063c0c7098e 0x9260f787da81a3))) (q (q (w 0x269c01187df056a 0x1ef43d380d1123a 0x19640d540d1810e 0x75c35980d08357) (w 0x1e32063c0c70fc6 0x59c1cb87eb01ea 0x32bc08887cd10ca 0x21c3de89a70fbe)) (q (w 0x1e3c35987e305c6 0x1e9c3ed81d7018e 0x5424e40d1856a 0x21c3de81d701eb) (w 0x27a128c0c70f1e 0x119426583eb173e 0x1acc48587e30fd6 0x1e3401185ad0f4e))))) (q (q (q (q (w 0x1e1c07e81930b02 0x269c06887df0c26 0x31c3c78251123a 0xd8c1ae81d7010e) (w 0x2e7c04f806e810f 0x119426582b307d6 0x269c043835d0b5a 0x1bc124878c80df)) (q (w 0x27e4d387df0942 0x27c1fc832b0f0d 0xd8c1ae806f0f1a 0x12844d387df010e) (w 0x27e04382b280df 0x31e4d387df0492 0x1f8c06380230c2d 0x1e32037c1d700de))) (q (q (w 0xac404f81ef110a 0x1e3c4d387df010e 0x1be48e87db00de 0xffa04fc09f1239) (w 0x4fc06740c780de 0x59c69987ea81a3 0xbcc3d384c1029a 0x31c04f80b70fc6)) (q (w 0x21c48e806f0f7a 0x1e9c3c6805f0662 0x6fc3f182f308a2 0x1e1c2c087db016e) (w 0x1bc3de809f018e 0x21c48e89a70fbe 0x125432d824480df 0x21c60386b10f4e)))) (q (q (q (w 0x1e3204fc06f03ae 0x792063c65b048a 0x1ac43d380c700be 0x1bc04381d7013e) (w 0x13fc64b8650813f 0x1fcc4f281d70026 0x1bc04383e70cc2 0x2e9c2218684818f)) (q (w 0x194433087fb0eea 0x1bc04383e703ca 0x32a43c640c7818e 0x2b8c04f814d018e) (w 0x1faa063c1d700de 0x5743d388651602 0x146c009815f029e 0x27c063878f0972))) (q (q (w 0x75c037849d010e 0x75c07a806e8027 0x1f7a04fc0130f7a 0x1bc1bb857d0356) (w 0xd02063c09f0f1e 0x129c2548477086a 0x14dc5188397130e 0x11dc4b887e481eb)) (q (w 0xe5c51883410966 0x3d209fc9870ce6 0x1fcc4bd835306d2 0x1fc40d587df0a6e) (w 0x1ef40eb80c70cc2 0x2c7a07ac06f0026 0xd741c8849d098a 0x1e342d8809f0f1e)))))))) (q (q (q (q (q (q (q (w 0xb7c03781d701ea 0x31c33081ab0fbe 0x1f6c03780130f7a 0x179c069860a81eb) (w 0x1a0c03880b50152 0x1e9c0bf846b0cbe 0x75c35787e30d62 0x5fc110888b00de)) (q (w 0x2f7c35787e308d6 0x1e3c18583610cce 0x1e9c0438363013e 0x75c3c380f50d62) (w 0xa2458b407180de 0x22a4432832f1796 0x199c5ef80710fd6 0x1e3c185836306c2))) (q (q (w 0x1ff43798087013e 0x1e1c07a80c70cc2 0x1abc3f186b10f4e 0xaaa038c06f03ae) (w 0x6fc5bd80b5857a 0x1c432c87df02ff 0x1fc451887fd0e82 0x3d403780c70cc2)) (q (w 0x1f7a037c7db0f0e 0x1e343ed81ef19ba 0x1e3c037802b07f2 0x21c00987bd013e) (w 0x2d42009c35d06c6 0x2eba037c27702f6 0x24cc015855b18ce 0x1ea038c4a10576)))) (q (q (q (w 0xa8a04fc26b034e 0x10bc36440c78616 0x25bc4d3896681eb 0x25bc01188f48357) (w 0x23b444788e883af 0x31da110c02311f6 0x91613e837b143e 0x926135825f040d)) (q (w 0x24c44a683970951 0x966260892084a3 0xb0e2e983850aa5 0x7ca177c47d16fd) (w 0x9dc30742fd87f6 0x1cd43788dbd106a 0x117c47c82e30532 0x9d4298860e864f))) (q (q (w 0x2382198c45f0ba6 0x2534198834183de 0x24c41c2864d05de 0xd3e263896b098a) (w 0xbbc4a6834112d5 0x131449883850c9a 0xc9c4bb42ef898e 0x18c40c581a90d2e)) (q (w 0x174c2988bc70aa6 0xe1432683fb07ee 0xd3c26384c51262 0xec05242ef85de) (w 0xbf4177403b8152 0x87401381b2814b 0x117c2e98557084e 0x170c60e8088804f))))) (q (q (q (q (w 0xa0414b40898b16 0x339402a8c568153 0x1ac405788ee80ab 0x2b606080ac8503) (w 0x2564056847d196d 0xebc0e68576815b 0x5060a081d48183 0x31ba177ccc90625)) (q (w 0xe2457f42fd88ea 0xd060158926864f 0xa4c29b857f15b1 0x69c171827d12a2) (w 0x81a0d1c18b0346 0x1b9c3a4425b84b6 0x18e0318c608527 0xd3e2e581970a8d))) (q (q (w 0x254c4f785830681 0x175c10b869c8683 0xa045f7895a86a7 0xf4c1ed84ac86bb) (w 0x69c2ea85530c1e 0x15646a18483130a 0x1ac40ad88ef04ea 0x15ec32d808112b6)) (q (w 0x160c493858513de 0x334a0adc35d12a6 0x242403d81e5036e 0x288c0d4435f92aa) (w 0xd941ee835f0316 0x17e42a7436188e2 0xca430f862b0d52 0x235c1b08645166e)))) (q (q (q (w 0x3ec272436184ea 0xd7c31680670026 0x15341038383166e 0x183c2f78b9f0baa) (w 0x24dc46b83610c1a 0x19f432f8943099e 0x9d416085591a86 0x254c4f783410afa)) (q (w 0x1284002895b0502 0x56c02e40fb8af6 0xeb207dc8ef01f6 0x3ec358895b02b6) (w 0x56e1ae895281f7 0x56a07dc0fb0b0a 0x3ee07d89270b06 0xc8419182151131))) (q (q (w 0x1d0413e899d18aa 0x25ec3fe86d50de6 0x25442e086610fe6 0x196c43682051672) (w 0x3ec4aa8677172e 0x235c1d68683066e 0x85632d820482b7 0x109442783ed10d9)) (q (w 0x1b544c182890602 0xb5446b86610ffa 0xd066f083508503 0x2674409831904ea) (w 0xd7633087fd0e82 0xd421afc0af12a6 0x178c18c8137101a 0x1bcc3a082270556)))))) (q (q (q (q (q (w 0xd860df86610ffa 0x254c1af836383ca 0xa0446b865b015e 0x2d63a080b48503) (w 0x7943fe81bf044e 0x254c46b835d0cc2 0x1e2c0de435d815e 0x24bc4278c990512)) (q (w 0x25440bf82750b62 0x28c41cb89270056 0x1fc416f87410daa 0x2bc4a986610ffa) (w 0x256c1ae8003126e 0x56c140894311ae 0xbfc3c1400381f6 0x241c3b78338815f))) (q (q (w 0x350a0adc65b1702 0x213c46b815b07ae 0x19843fe86d512ea 0x2a4a140c95b075a) (w 0x2a8c46b42df8cb6 0x19843fe86d50502 0x27ec626428191de 0x17ec483863d058a)) (q (w 0x2bc6a184831712 0x2fbc140853f05fe 0xeb433b89750cb6 0xc47786b112b6) (w 0x17bc107400381f6 0x25d4057830d1746 0x2ae45fd40fb842a 0x10940b18bfa8503)))) (q (q (q (w 0x15f4307826b04ee 0xd4c5d1416391e2 0x196c2f3859d041e 0x29a464742c592ea) (w 0xc440b1845d0673 0x23c42be82170bde 0x196c05785d711e6 0x58e16a89f311d6)) (q (w 0xb540b185b10671 0x175c05788eb0d3a 0xb14479857d13e6 0x121c140416391e2) (w 0x23cc2be81631746 0x4c4ba8677058a 0xf420b1c08111e2 0x23ac0c9828189ea))) (q (q (w 0x121c54983d51086 0x196c33b820f0bde 0xce604088f10b16 0xa060c9858b0501) (w 0x363470e8a0f09c1 0x23ac1408a1b05aa 0xce45d189f3015e 0x2044ba88f102c6)) (q (w 0x89c46941638026 0x122c0b143399276 0x19845ca856282c7 0xc644ce898d0fe2) (w 0x17435a80091712 0x85434e4009800a 0x6960d2807a86a7 0x158c13a806b130a))))) (q (q (q (q (w 0xd762bd8c9f1a4a 0x16c44c282750349 0xae632f82b900d6 0xee433684d3095d) (w 0x1ff436d895c86bf 0xae43928661037e 0xc64027835d06be 0x2044ba865f1712)) (q (w 0xf2464d404f84fa 0xae629b83071ba6 0x58c0408009009d 0xc35a800500ba) (w 0x2424588ca8013 0xc35a800500ba 0x29944c285fa8013 0xbfc29580af0016))) (q (q (w 0x196c62680090a7e 0x1740b1808112ea 0x2600186b5000a 0xb1416a82f709c1) (w 0x23c4465827d1436 0x13e2eb8353015e 0x242f3820f0016 0x174040897502c6)) (q (w 0x2600186b5000a 0x179c107804f001d 0x122c02e404f92ea 0x23144654163800a) (w 0x13c2b1869d05aa 0x241c16684e4809f 0x109400784831712 0x19dc02785d90bae)))) (q (q (q (w 0x8ea027c9750cb6 0x8d411481c312c2 0xb6c362871f0466 0x27943608a31085e) (w 0x1fcc3f881970e82 0x198461f83730ffa 0x13a0cbc53704fa 0x3ec2b6404f8102)) (q (w 0x1740048163009e 0x2600186b5000a 0x13e4b6858506c1 0x1baa07dcbaf10e9) (w 0xc841918211089a 0x55c5c88cbb01b2 0x41c4b988e304fa 0x122415d826d10ea))) (q (q (w 0x1abc61786b50a42 0x183c2bd8bae82c7 0x122415d826d10ea 0x1d2108c6af185e) (w 0xaec1368875178a 0x1abc4998c2f0912 0x1dd43fd84e080eb 0x2c0c355859d1442)) (q (w 0x179c025860912ca 0x118c499883700ea 0x1d6357821108ba 0x3c3dd845509a5) (w 0x1a22114c20f0c16 0x17b4007865b09a6 0xaec03a865f0452 0xc35780090912))))))) (q (q (q (q (q (q (w 0x259431181e48467 0xf6c1b8899301e6 0xc64471823308d2 0x19f435389850d12) (w 0x17b4108800f0bfa 0x30bc32f80750452 0x122415d865b078e 0x1d600186af0012)) (q (w 0x261401e85d5071d 0x1c502800f17a2 0xf62fc85f7001a 0xf944b2862300cd) (w 0x17e401e84210ba6 0x1c50283c70bee 0xf600684890576 0x2c144b286230b61))) (q (q (w 0xf4107800f0ba6 0x238c24482bb078e 0x3a01ec6af185e 0x8462f38995041e) (w 0x2f140b1836311c5 0x122415d865b12da 0x35e20b1c6af185e 0x3c2ed832914ee)) (q (w 0xf40b185e7041e 0x1abc24482bb185e 0x4141a481228453 0x1aa44c2867f0446) (w 0x3420085ed0d46 0x2c52082c26d0cb6 0x7f462c81cf076a 0x41401e822902c6)))) (q (q (q (w 0x122415d865b00ea 0xc3578009185e 0x16140ac8bfa807b 0x321c13c896d106e) (w 0x9b443a803d04ea 0x1abc61784890576 0xbd201ec0090006 0x30bc01e807599c2)) (q (w 0x34d201ec0030012 0x124c21782e906da 0x30fc3f989e50d82 0x2f140f281970cc2) (w 0xc44b9891f12da 0x238c49988570242 0x12ac2b941058912 0x179c2ce81cd041e))) (q (q (w 0xaec32d8275020a 0xa0405b41058912 0x672091c3c712ca 0x215c49981050b1e) (w 0x25b42c28c64820b 0x2f42091c1230096 0x156403d800f008e 0x65c61f89650316)) (q (w 0x28140188973123e 0x3424482bb000e 0x5662d882c100ce 0x2f444c28047013d) (w 0x5646338559001e 0x238c108896d03ca 0x9d42d880670582 0x215c0828a050246))))) (q (q (q (q (w 0x122415d803d0242 0xc0048c2f0d5e 0x27da003c007001a 0x2b7201ec07b0316) (w 0x1d0436a803d036e 0x16c403386610ffa 0x238c4b2857d04ea 0x16c42f380c0808f)) (q (w 0x25b402381e480cf 0x1f52023c02b00ce 0x1140a540678a16 0x33433f866d0206) (w 0x30c4197826d0a92 0x3632d800d10ea 0x238c1ac805d175e 0x11c49985830cc2))) (q (q (w 0x1abc4a086af185e 0x87c020807a808b 0x73413186091786 0x25b42f3804b0b3a) (w 0x30bc3578275008a 0x179c2ba8d5e8083 0x35ac49940458cb2 0x12c4b280450b36)) (q (w 0x1d04518817e808b 0x238c27087fd0fe2 0xe5c0ee88e2808f 0x11c4b2802b1266) (w 0x30bc35a800d0da6 0x1042c286af1282 0x30666a86d2801b 0x1614081c15717a9)))) (q (q (q (w 0x25044b2802b1266 0x2f72082c04512da 0x2a436580890fba 0x1c6436a841517c6) (w 0x64c3fe8bfd0de6 0x2dc0ab8bed10fe 0x14f4018891f0942 0x1b4c06080708063)) (q (w 0x25b400681050062 0x1ad40038041008a 0x1e00180090d5e 0x1bcc601832f08c1) (w 0xefc2c786610ffa 0x25b40f788e2801b 0x1ad4369800d0063 0xc3578009185e))) (q (q (w 0xac02389648083 0x145a022c9411266 0x26542cd8a7308d2 0x1bcc022896d0bce) (w 0x25942c586610ffa 0x30bc02089330056 0xc35780091282 0x128431188e28083)) (q (w 0x2504499802b12ca 0x11e0948460808b 0x109431a8289018d 0x43402388751862) (w 0x1c640e4818b1026 0x25b41df87fd0de6 0x263c02340718cb6 0x21fa023c8750552)))))) (q (q (q (q (q (w 0x1c6471896d00e2 0x1c2044c58f0205 0x1044a08045001a 0xc0048c2f0d5e) (w 0x1614113400d800e 0x1aa42f185e712da 0x6f4683804e8083 0x55c4998993016e)) (q (w 0xcbc19688750112 0x196c1e380410632 0x2612020c4890576 0x238a022c60f0baa) (w 0x30bc357800d0082 0x1eea006c0030012 0x2c146d982c109a6 0x179c2ce8bcf041e))) (q (q (w 0x1832020c2bb04ea 0x2592027c5ed0f76 0x24cc2e385d3047e 0x20dc1b88c9080e3) (w 0x36cc038860f08c6 0x2f14269809d009e 0x25b415d82751266 0x13e32f84890082)) (q (w 0x1c6c633842501f5 0x264a038c2750ab2 0x30c4471831902ae 0xaec32d867d0d4e) (w 0x1c46d940898912 0xb0424482bb0112 0x10402781e504ea 0x238a027c65f0912)))) (q (q (q (w 0x24cc0f286610336 0x15ec29885b112ca 0x1224020896d009e 0x319442b40418cbe) (w 0x1745d7887504da 0x24cc3308c2f06b2 0x16c44b688e30d5e 0x13e357857b0b3a)) (q (w 0x1c6633802b1789 0x238c044c3191325 0x13436a803c813b 0x1c43308c070ffa) (w 0x9d42f785e703aa 0xd64330403d91c6 0x27401e86a88153 0xbd42f78b04807b))) (q (q (w 0x35042fa8bf31b66 0xdc40ab885710ea 0x9d4027803d02c2 0x1c00680411282) (w 0xc3578009185e 0x24617800d03ca 0x72c3ca40038006 0x2a3c51540078b3a)) (q (w 0x1fcc3a0899d11b2 0x2669286610ffa 0x22006c2ad1275 0xf540408b890632) (w 0x19dc5a189ff0bde 0x1402e800319d2 0x1d044ce88d08013 0x3201ec6610ffa))))) (q (q (q (q (w 0x2633b8b430012 0x153c5538bf11749 0x320416486310492 0x14c432385d113f6) (w 0x18244ed860c801b 0x1c12f85770a6a 0x1062ce81cb0bd6 0x23aa027c2c711e1)) (q (w 0x66c465409d858e 0x349447488f30cc2 0x122c33b8b430102 0x33a404083d5009e) (w 0x1745c489ff048e 0xc004809d000a 0xbe01781b28013 0x248470b89f30719))) (q (q (w 0x4ec67f8a9708fa 0x174004804f8972 0x183a004c003000a 0x30629885d504d6) (w 0x301207dcb3d0005 0x11ac41b805b02ce 0x24cc5e2866101f6 0x3ee00480030d62)) (q (w 0x40e001880d0a5d 0x115c5d184830a4d 0x16c32580df02a6 0x40c22f846b103e) (w 0xc33087fd0de6 0x3ec47488f30b06 0x40e32d83f081f7 0x3ee0018ce901f5)))) (q (q (q (w 0x3ec15d86b10191 0x41600480030cbe 0x40a086c4b91241 0x2a402e41239242) (w 0x24358896d01f6 0x2f14358800911c6 0x52e00486b11266 0x5662c180a91195)) (q (w 0xe8c1e78423027d 0x28c40e3877506d2 0x1fc43fd897b130e 0x14dc2c183970fe6) (w 0x23a40ac88f2827f 0x3ee07d805d0296 0xc07d8a970209 0x17144118db281f7))) (q (q (w 0x80453b41058b22 0x167402082490ae2 0x19fc31886590bce 0x5660a68bd48297) (w 0x1aac581814b0a5e 0x179c08289651686 0x340c49989410576 0xc22f86b101f6)) (q (w 0x50c19a414b8012 0x15e40f884b70482 0x19fc0a58db30762 0x2d0c05186a90c62) (w 0x179c0018d030576 0x1ac400480fb0cb2 0x10dc1208af68287 0x36142018105076e))))))))) (q (q (q (q (q (q (q (q (w 0x2d0c68185910096 0x1672082c5e70d52 0x12e40a686d917aa 0x36cc22f85290a5e) (w 0x24cc32c85e71a06 0x1ac45a186310286 0x50e004800301f6 0x50c4c48b9b0b39)) (q (w 0x197c07d86b1020a 0x41458180090006 0x1ac407d80090006 0x86401c86a2820b) (w 0x50e232859b09ae 0x19642f38003020a 0x1644411410581f6 0x14bc0a682a08297))) (q (q (w 0x117c082837911d2 0x340c5d1800301f6 0x37ca0b1c0fb020a 0xe20acc58f02b2) (w 0xe62f38bcf0432 0xc1bc815902c5 0x50c08288e901f6 0xc07d85e70cb2)) (q (w 0x226416a834081f7 0x3ec00488e304fa 0x50e2ca88e2820b 0x76a0acc68d060d) (w 0x58e2ef81af070e 0x2404354843b0205 0x50a0bfc47d0972 0x245e281050632)))) (q (q (q (w 0x21a082c0fb04ea 0x21e0058011001e 0x236c46c867b1815 0x19ec428414391a6) (w 0x33b20cbc84b10a6 0x32640cb819b82fa 0x19843fe87f30daa 0x19f404383310286)) (q (w 0x41407d865b0d4e 0x103a0cbc0031a1a 0x65c02e834b0152 0xd2a054c0030a2a) (w 0x2a42c180e9130a 0x2122054c0fb0006 0xb54176822500fa 0x30fc44c85db0316))) (q (q (w 0x261433e80e9010e 0x9f402e865b0d4e 0x2a449188d1002a 0x3ec13a80031a1a) (w 0xb54178407d820a 0x1fcc1b2802916ea 0x69c2ea86610aa6 0x165446981430a62)) (q (w 0xca40748319020a 0xf400180fb00fa 0x1f418c832901d2 0x7da01ec0fb0006) (w 0x19f4043407d8cbe 0x2a632d8d0d0d4e 0x3a635485e3044d 0x4164b68c9910a5))))) (q (q (q (q (w 0x3ea01ec07d0079 0x36ba03ec03d03ca 0x1a9c33e8db701d2 0x30120a1c65b1a1a) (w 0x65e68d881d02a6 0x21040cec14f17a9 0x2e3402f887f032e 0x2ccc0a188d111b6)) (q (w 0x65e001807d01f6 0x1bcc6ba896703b1 0x82433087fd0e82 0x50c0cb83190652) (w 0x50e03e8b3301f6 0xa240a6814f17d5 0x21044c28bd504de 0x1f4599803d11a2))) (q (q (w 0xc07d81430336 0x6f42a08bd4832f 0x3a433f892b17be 0x3ec32d8cdf0d4e) (w 0x67442941af9666 0xcbc6ba88711256 0x65c33081af0632 0x1f459981430336)) (q (w 0xf607d803d0006 0x248c1cb85830381 0x1741a5840f002a 0xf60018515007a) (w 0x196c25c8cbd02fd 0x1f601e80fb0006 0xe5c35485e31615 0x19843f888d111b6)))) (q (q (q (w 0x35520a1c07d00ba 0x3264424817f82fa 0x9d400483591266 0x337c3fe86d501f6) (w 0x5fc08241978006 0x9d40048cdf032e 0x1ff436a800301f6 0x1f402e86610286)) (q (w 0x5340ae8dde8287 0x65e17685830222 0x16c0a68cfb105d 0x65c49581830222) (w 0x337c0bf81e905da 0x50c0388cd104fa 0x2407d803d04ea 0x33dc42041438006))) (q (q (w 0x26745c685af07da 0xc33087fd0e82 0x65e07d831900fa 0x4cc48780830e45) (w 0x1a440a9841b026a 0x219c41282dd0d1e 0x20e2c18295125a 0x21c4417805b1ac9)) (q (w 0x25404141359256 0x20940a980dd0266 0x38409a858310ce 0x2864378870507de) (w 0x1d0404385e906ca 0x11ac2a9873b0e7e 0x17544ce844308ae 0x9f419881a70182)))))) (q (q (q (q (q (w 0x15ec2d980711a4a 0xca41978209032e 0xf400081430632 0x174001800901f6) (w 0x1c607d81e500fa 0x1a1400c864b1081 0x2374000851509aa 0x18ac3188a5c8107)) (q (w 0x108c0418087004e 0xd94206864d0886 0xe5c2d588d9079e 0x234446d813f00be) (w 0x1224000800911c6 0x28c44c387fd0de6 0x19843fd87750fe2 0x2ccc02e80fb007a))) (q (q (w 0x9e03e800300e2 0x4bc2fa832110e1 0x25b44b3892b020a 0x1d040048813133a) (w 0x19843f887fd0daa 0xa7c09740839666 0x259c4958871012b 0x117c1aa8c1712da)) (q (w 0x1b540138083010e 0x19843fe87f10e82 0xf407d80091a1a 0x2ccc001807d00ba) (w 0x1c4599819700e2 0x22a46828018804f 0x110c211835510be 0x1dd42d58243081a)))) (q (q (q (w 0x4fc37989871462 0xe5c3fe87f10ff6 0x238c46888db10fe 0x4004851511ba) (w 0x2ccc001803d0912 0x1f402e80fb00e2 0x1aa40a680ba8033 0x24ac02f8c0719be)) (q (w 0x3ec0018b3301d2 0x9e01380710032 0x4d201ec1bf1405 0x64606803d027a) (w 0x2ccc0138319065e 0x6607d800300e2 0x44007800b0025 0x2c14007c4570017))) (q (q (w 0x340c2ce8275179e 0x176c30540118bce 0xd246f9402788be 0xca413780270016) (w 0x6468185e71806 0x33ba00cc0fb0006 0x1a1407d40278972 0xf600c800308ca)) (q (w 0x103c01e83550371 0x2428a894108ca 0x32a402e801501f6 0xc44680190006) (w 0x1854420403d8032 0x2a2038c8e311a6 0x16c44c281810692 0xaec00a81b880fb))))) (q (q (q (q (w 0x171c038807d00ba 0x242d88275194a 0xf40bb817d0032 0xc54b800301f6) (w 0x79432f81f70032 0x3784654400981f6 0x15ec01ec0030032 0x327c34c898480e3)) (q (w 0x12fc1d58465007a 0x3ec00480030032 0x2d43fe403d80e2 0x6fc2c2887f0672) (w 0x103c00a81171276 0x1454004803d00ba 0x2607d80190006 0x640048a970005))) (q (q (w 0x336463e84ac8007 0x196c35386a90c66 0x14c407984248013 0x56c2eb800a802b) (w 0xf62a4800a8033 0x23c005405d9a1a 0x2c22b83ca80e3 0x20e29881a9083a)) (q (w 0x22043c67d14b5 0x99c12d408f865e 0x2a635383510cfe 0x2a05ac5d5165d) (w 0x19dc4ba815b0202 0x27940cf40bb8cb6 0x3ee38d800a81d3 0x235a03ec07d1951)))) (q (q (q (w 0x117c00541018d66 0x2d0c3188039143a 0x147400541059a06 0x2a09ec5e7041e) (w 0x4fe4ba80af041e 0x179c2ce8b050279 0x7b4041414384ea 0xa8a0c0cd030806)) (q (w 0x2a0cbc0bf16a6 0x66e319867d1896 0xb628381f50059 0x1fa20cec2870d01) (w 0x1420cfc28508ea 0xa0c149405181de 0x742077c2ab0552 0x292a025c4030096))) (q (q (w 0x196c02e41af84fa 0x6e616a8ab08367 0x27ec09f85ef0619 0x7062ea8202827f) (w 0x179c681814b0015 0x4162ce81048297 0x12e454b847d0246 0x71e32683268247)) (q (w 0x29a0e5cd271049 0x1c60b6816500e2 0x59403884590015 0x26ba053c27700e3) (w 0x29a00cc9750032 0x59602680a782da 0xd940c5853116a9 0x23dc5ba829912c6))))))) (q (q (q (q (q (q (w 0xcdc00c41cd9432 0x1f3c3e382b88033 0xa545ba87330ee2 0xc44020896b06d6) (w 0x9f41b58a1b05aa 0x23844b188031262 0x2044ba80bb02b6 0xcdc00c891b0cb6)) (q (w 0x10627884e70d06 0xc4410b85eb12d5 0x24c42eb8a1b0afe 0x2ec0ad89631006) (w 0x15ec32d808112ea 0x2a020c041066e 0x64020415b8946 0x73e16f893e8083))) (q (q (w 0x73a00cc0190082 0x16f400c885509ea 0x10624f8a3a8033 0x2b120e7c31315e9) (w 0x8dc40141d18032 0x30d41d28055028e 0x2aa202ac47d0976 0x259435585370afe)) (q (w 0xb3c2ed860f0946 0x18c40058445072a 0x1a9c2a48a010fb2 0xc6418e842b1a1a) (w 0x269c4b68973123e 0x154a0a3c2091266 0x9ac2ea81a707b2 0xc64520814683b3)))) (q (q (q (w 0x5ac24f82d71326 0x109465d826b1282 0xdd413e8caf10ea 0x13c4273865702d6) (w 0x51e24f856f1282 0x109454f826b01f5 0xdd41d28caf10ea 0x127c32b866b0c4a)) (q (w 0x51c32481210986 0x6600c81d10d66 0x3ee2e281f31005 0x51e35982df12ed) (w 0x14e42c885d10155 0x258c6628a1913ca 0x24c437680fd0dd6 0xcdc4b580bb02d6))) (q (q (w 0x215435989770032 0x2ae0a3893f09ea 0x20447082fb12c5 0x640a3893f0156) (w 0x25b2055c6b312ee 0x2ac4d386b30b7a 0x7462de8940828f 0xbc2a741dd950e)) (q (w 0xbe6408631154e 0x77635981dd0155 0x12f42238ccb039d 0xba0e7c65708fa) (w 0xbe31f85a10ba2 0x1c9c5008bc90375 0x35bc28f83cf072a 0x286438b877307c6))))) (q (q (q (q (w 0x17c06f86eb0dde 0x5ac335859f0b0e 0x25cc4b286410b42 0x139c32b85bd123e) (w 0xbec47141bb89e2 0x51c0ee81bb0b7a 0x6600c86b30156 0x28546a981190d6d)) (q (w 0x46619289528157 0x2a0a3cce902a1 0x130412c81470f46 0x2a1c0a8c937028f) (w 0x3f44a841bb8032 0x1cbc6de41dd805e 0xe0416a882b1306 0x15fc22041e99436))) (q (q (w 0x174441589511b7a 0x17c4306860908b2 0x21b45c081e90016 0x127c12f88d7195e) (w 0x18fc3c481fd03ba 0x269c08c888f124e 0xd9409c80d48233 0x2c640a6811b084e)) (q (w 0x117c21882d50a66 0x10400585d71436 0x464260825907d2 0x1060dd8019111e) (w 0x1ea06ac337030d 0x254c49381a318ea 0x14ec39a86f1134e 0x46403682708233)))) (q (q (q (w 0x5b403b806303aa 0x235c135849f134e 0x18c1dd811080c7 0xb8c2128dc511ae) (w 0x21b465788d680c7 0xff406a806300db 0x51c00c81bb0082 0x18e0e781508083)) (q (w 0x13fc08cc5bd07f9 0x640318147109e 0x66c5a140418082 0x2484294810308be) (w 0x12e4031ca9708fa 0x19bc6f9800a8237 0x62c2dc413982e2 0x154406f8d7d0dd6))) (q (q (w 0x174416a86790272 0x3f44b189fb1902 0x346c41a415180be 0x4e20cdcdbd02e3) (w 0x1044ac8087810e 0x32bc47041a38032 0x1040d181bb90e6 0x258c50c80e88347)) (q (w 0x1bb407e89770dd6 0x12fc49f893109fe 0x157400c89590972 0x3a602081a310aa) (w 0x1e8c09d89210015 0x13fc031893e8277 0x2154074813b12ee 0x10400c89590346)))))) (q (q (q (q (q (w 0x13fc091893e80c7 0x68c42a813b12ee 0x18c020801912b2 0x7343758d3e81d3) (w 0x24fc49884ff12ee 0x18c07484b9097e 0x25640d1885505c2 0x126200cc0410032)) (q (w 0x13cc47d404185de 0x3a6475806391de 0x4ee4b684f31275 0x68e52f805f1565) (w 0x1a920e6ca8701d1 0x11a0eec6570cea 0x6fc13681dd09e6 0x8c1df837504fa))) (q (q (w 0x2a1c4d3813b0242 0x642de81cd056a 0x12f405681ce808f 0xc0c2dd8926815b) (w 0x9f40df82fb12a2 0x4864d3895311ae 0x23bc0568937056a 0x23e2023c019008e)) (q (w 0x2b602380190916 0xb0c21c807708d9 0x69c0608609044a 0x14c413a83050baa) (w 0x280209dc055130a 0x4444c982dd0646 0x200c1bf8bd0839b 0x3c4050891703fe)))) (q (q (q (w 0x13402d8be502f2 0x10a422283950da2 0x82418288e1039a 0x24c413a891b12de) (w 0x21cc0ab814312d6 0xbac08841dd84da 0x3c45f241cd839a 0x7744c240f1809a)) (q (w 0x258c2bf84e909ee 0x215402a89310276 0x25dc279893f09f2 0x50c4b58959015a) (w 0x7dc023801911f2 0x321c5824047808e 0x2cfa056c5e7027a 0x332424c8041051e))) (q (q (w 0x339c272404188fa 0x187c3108b310092 0x248422f88030082 0x11f425c80270a52) (w 0x25dc42a84ff127e 0x6447c8047058e 0xc640a98992804f 0x5fc41a88e110e6)) (q (w 0x9c0fe8d1b04da 0x9d402383bf130a 0x19a2013c01911f2 0x119449f853309fe) (w 0xb1c4bb8a97097e 0x24c40fb80268083 0x11c00c88f90082 0xe6a00cc047028e))))) (q (q (q (q (w 0x2b3a013c47508e6 0xc84174898d05fa 0x32ec37482450646 0x31544b1893f1326) (w 0x8144398b39146e 0x6432d8b970cee 0x21540b0891b12de 0xbb465d404184fa)) (q (w 0x21540b0804112ee 0x25644b588e104fa 0x343c4c940418286 0x25645cb887302ae) (w 0x9b4020404791c2 0x1ae03581a48093 0x112c04d81310a49 0x20d40ab893117ca))) (q (q (w 0x2dc400e80f48137 0x1ec02a804d127e 0x71412b809b0b62 0xaa4394818b036e) (w 0x245c39186e5052e 0x27944c686e10f7e 0x1bcc18c83231432 0xbac37586e90dde)) (q (w 0x3644c982d505ba 0x246c4b780190222 0x55c13e8275066e 0x1af202ac14312d6) (w 0x154439407b80ee 0x25dc02089590092 0x21ca020c8e1008e 0x1e6c64b40478b4e)))) (q (q (q (w 0x24fc0408963045a 0x64359897705be 0x24c44ac88f902d6 0x1e4c47c40498082) (w 0xb7c49f86c10dd6 0x6417086b312ee 0x2ec4bb405591f2 0x12402a88550d66)) (q (w 0x7dc02088f912b2 0x1162d180448083 0x12641a8be51ac9 0xb5405483191321) (w 0x15613e86eb0d82 0x1dc06d804d00dd 0xa9a024c8730092 0x82449f8c97074e))) (q (q (w 0x204459b81230efe 0x1cd43cc86bb0cb6 0x145400c82ed19e6 0x10447c82c712ee) (w 0x12459b409b84fa 0x24fc32d826d00aa 0x26c42a817d1aa6 0x24c402088f90032)) (q (w 0x10447c807d11c2 0x13c006404983ee 0x48c020404f8082 0x76421281ba80ab) (w 0x14c4027831500aa 0x2382027c049066e 0x325c3cd86d51546 0x15449f407d9262)))))))) (q (q (q (q (q (w 0x2154027896300fa 0x32027c0490032 0x46c02040558156 0x26e375819a80fb) (w 0xb8c03e893f0d82 0x10400c805512ee 0x15602789310092 0x24fc1b58b6f0335)) (q (w 0x12402080190156 0x24fc47b809a8153 0x2a44bb82e300fa 0x104027805512c6) (w 0x1baa027c9310092 0x15649f86ed0d82 0x21542ae82e10236 0x13c02480410032))) (q (q (w 0x2ac0a8893e8137 0x13c49880490082 0x59c0b840a98136 0x25dc171807d00aa) (w 0x64027809b0152 0x10467480490082 0x12608681028083 0x13e359808112ed)) (q (w 0x123202aca590925 0x1ba44f28a311612 0x2dc406f83c10dd6 0x12340138c1280fb) (w 0x1bac37789e50ee6 0x12c2013c05f00aa 0x2b3c50c836b08ea 0x1564e386eb0536)))) (q (q (q (w 0x23a03ec07d004d 0x325c49b408f934e 0x17c03e80de8137 0x171c0dc884280fb) (w 0x2ae2de88fa8153 0x7402a40bb856a 0x55c61481490536 0x15633a8868803b)) (q (w 0x69c16a84190aa5 0x7207ac1d90baa 0x2a440f401d84fa 0x294c64c8983060e) (w 0x62c3b886d50f8e 0xd6c33d879b0f2e 0x23c4534857f192e 0x2184212826b01ea))) (q (q (w 0x23ac47288e9003a 0x2ec15a88f31196 0x7624f856f134e 0xad42c9824b18c5) (w 0x64250849f003a 0x24ea00ec041134e 0x2a64d3895d01fa 0x1bbc6ac871715d9)) (q (w 0x37c509836f041a 0x64c0d18d7d1842 0x3f446940bb80be 0x5f40e7410d91b2) (w 0x3f449b41239aa6 0x16dc46d40fd92a2 0x1a7c437413192ba 0x4ee13e81bf0516))))) (q (q (q (q (w 0x236442f81570175 0x269c098813b11ba 0x16a4047857b0002 0x7432b84bd0ade) (w 0x267a047c0410046 0x56c30740bb842a 0x9bc2ea86310cfa 0x16842128d410922)) (q (w 0xdb45b841318c82 0x25b44388157031a 0x17c4b388db1276 0x9c09b8a668277) (w 0x17c03e80df0bc6 0x193c01140278b0e 0x217c0ab802680fb 0x4ec03e88dd11a6))) (q (q (w 0x269c2d080bb0262 0x432013c0230cae 0x8c01380a900fa 0x1ee03d8406804f) (w 0x7400c808f004d 0x48402a40278082 0x34f409884bd11ae 0x28344a840559a62)) (q (w 0x269c09188d712a6 0xd24004407d80aa 0x23e4d384c10bba 0x154047807d01f9) (w 0x740208023004e 0x238a00ec01d030e 0x61c24f40278202 0x2a1202ac3370ade)))) (q (q (q (w 0x1acc1c5407d81ea 0x9c03e8425011f 0x127c02a85150b7a 0x1acc355829a80fb) (w 0x1f42de8a8502d6 0x10400e80d500aa 0x1094436407d8032 0x168446b8caf01ea)) (q (w 0xcdc0c38d3d126e 0x14ec46b40a980aa 0x249c04d879b0daa 0x16f41fe83df12a2) (w 0x26e0548055093e 0x26c0a380fd124d 0x6402a807d0152 0x1aa00cc041003a))) (q (q (w 0x5040c3811504d6 0x109425a8c5f0196 0xefc0118657134e 0x34dc31286210b5a) (w 0xc3c465401d8986 0x23cc47588f110c2 0x12840eb822111ca 0x15bc1df8023134e)) (w 0x742d684c30d16 0x2ac0410032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,121),(2,2072663),(3,1108012517094187048),(4,1035946675981058238),(5,14631420108),(6,9335083949320987803688),(7,123709689569484),(8,127008694083624),(9,9798992004),(10,8449577167441669554216),(11,138555177050236),(12,118210922741813),(13,13892944031),(14,1121514518205423669),(15,70126110122245297188110493),(16,463918596079820841),(17,16711688264),(19,138553498017846),(20,116561655931021),(21,15369674953),(22,8449410521610939695156),(23,9335174023509872910377),(24,9298194909239469219881),(25,7896107239004271452201),(26,16979255381),(27,1116971880478416927),(28,138004280434896),(29,7674638256168252833927),(30,135253756313790),(31,123705729720465),(32,136353871233077),(34,8449577174041559048368),(35,614066016483056349791983689760),(36,69521536635570078151753928),(37,127008962502697),(39,1117018609723121729),(40,8080390062947131596852),(41,2150190460839210870385625299820553),(42,968339897092407349),(43,3726571094802541314053),(46,16510451902),(48,262474421489161483201370275844),(49,9298167925025503092800),(51,15237447501880391680031),(54,1008893184392568885),(55,8301741978034784763944),(56,65892951143574597874622600),(57,562996688168673309),(58,12953559197),(61,58337607564899078355714193),(63,9335079445721493610551),(64,2072805),(65,8449622215533712015400),(67,123709487833245),(68,105007051874336),(69,76170886965428710440149149),(71,9297870635221415026741),(72,13134550210374361554989),(74,562197983985518682105849991694856642437151),(75,28412966823211121684848671),(76,139104865665144),(78,139102448681024),(79,8560320669634796781608),(80,569512871704852527901645709457),(81,1949907),(82,8449622214986440482936),(83,8043496574799511093288),(85,136902083575872),(86,127558852731073),(87,16980222004),(88,50583239548960),(89,16779108542),(90,574473397053927716613052989572),(91,1026874047126208553),(92,86321663205428),(94,959370085729984564),(95,86321663090740),(96,125908041441320),(97,117108525670452),(98,117107988668468),(99,7859159749997756579892),(100,9150598488138068787264),(104,860276049648435334),(105,138554371768461),(106,4362510377),(107,414377900465455112),(114,118761551192116),(116,9298167936027263213632),(117,5903674262249337397300),(119,767554863252586522816635256862),(120,74960964882003268631199753),(121,1044961020786090036),(123,3579051196404717658141),(125,74961924243313238510051448),(127,9150616450848994435111),(128,123153691451446),(129,8486475169637500305608),(130,127008694263848),(133,423386197419933728),(134,8412670100868356808745),(135,16711852233),(136,32989040255008),(137,563003283426680861),(139,127008694149313),(140,16711123040),(141,15101255893),(142,1116958682312515616),(143,16644751446),(146,67707225059972261620408361),(149,11437229051169432920091),(150,4612122915425703354421),(151,68627642574071256218776735126068305961),(154,10331212619153411276902),(156,123709689159837),(158,127558852731084),(159,139103590604852),(162,7010605009111549714582),(163,16711950551),(165,127008962781390),(172,107599010095646717134938185),(177,1130529414310109317),(178,8043496574799510306825),(184,1117016413183082512),(185,905329638645047431),(192,1040457423103885352),(193,562979093835128840),(194,1121531562515243209),(195,12885336105),(196,1013428677374386333),(199,32644797613767974040477737),(200,562980193548099613),(202,13134536697924534214661),(203,73751411773992799587835956),(204,107598382910851810972770309),(205,84633957971480838041837633),(206,74357940935341591244529716),(207,15237560097920403300371),(208,391859901724696605),(211,125905692565544),(212,125905154768936),(213,8053940326),(214,125905692565556),(215,11363757329598632009769),(216,18791276573),(217,14430077118),(218,1026915284114505769),(222,106115557081140),(224,1031448023216292013),(227,8449581681490282053765),(228,10920936402533539455012),(229,6004088462221775350787237956861960),(230,20771337592410081520240225495650926623),(232,136903425753172),(233,126455045472297),(236,70126147101307335890804776),(237,1130533264211607716),(239,8707709976289488240677),(240,9150598488138068492316),(241,47834460594205),(242,12952436776),(243,89464348029149190027550728),(245,1121520016568869021),(247,463918595274367017),(250,103915459944500),(251,16643432489),(252,118761685926023),(253,1806001728584532012),(259,12483674284),(265,1044961021591396497),(269,1121512861085466664),(277,604184865318429929678664278057),(279,463918596079820868),(280,262472305758287684308461592617),(284,981897982155620454),(286,1121515618522071112),(296,103372308125991633848950878),(302,137453383458975),(304,262463237633895815541051154436),(306,869298092913451057),(308,3800421137435417001991),(309,11879686184),(310,118210453299357),(313,954875284611965063),(314,12953460776),(315,11879456808),(319,1387177408666705956),(323,12550823988),(324,106115557072948),(326,1860034479557951543),(328,1396151622304178207),(333,50583239688224),(334,76473745600614878980382772),(335,1396148323769294879),(337,9002857882567748780084),(338,16980123821),(343,127008962355252),(344,16712114228),(345,16710533160),(346,16711688232),(347,391851654850732063),(349,138552828133500),(350,909375),(351,76472970819351584565690561),(352,127557242003632),(353,1044961021927202980),(355,2072769),(357,139103657705574),(360,128108205899966),(361,9113547359708362563741),(371,7896071240446439505981),(376,8707732500884695056524),(377,16711688244),(378,106115557081245),(380,1116958684795822145),(383,16980549684),(384,106115556941876),(385,136904567349449),(388,869298094659068061),(389,16443416628),(395,34088887443509),(405,463926292795531337),(409,64080447601123426092638249),(413,463904850170945568),(414,11474370266437979136041),(418,9039773895311985205405),(423,107599010100150317097590829),(426,123709018349727),(427,136904768757973),(435,1035951067986968641),(442,1135023660840230966),(446,1099004218328064201),(457,1026943868732211265),(460,423386198627844103),(464,7416370328338242347144),(468,8264843959346146222145),(477,123154966519841),(478,864770299802419233),(481,6896593732291355463455466140115026),(482,116556286443604),(483,8322211925),(486,31133566511758590756855849),(503,14698561690),(505,136905573982409),(506,125907840344228),(508,1031448572635545640),(510,138555176222816),(515,869298093988085920),(516,1139531116745236680),(517,507587455961990950708201242668),(520,1121520016635379784),(521,1008923972664475713),(523,85837127740363342447116317),(526,1044961021390094500),(527,136903559790678),(530,14429814943),(534,309516143387834301619544260616),(537,13208332683068297371689),(542,75567051073711091548348470),(543,1040457422366949576),(548,4612068861783472054280),(551,16980295766),(553,128108607766600),(557,123155906043937),(563,414379000178384913),(573,257519336601526065335468851208),(575,84633109371714948731314241),(576,93997819861729392307134505),(578,62870046294222966287826996),(583,462835528747471249291685814464702667276343),(591,16712015912),(594,1040457422366900417),(600,6247229765881876970832994345467908),(612,123155771826209),(616,436896998315450421),(621,3800421132488285790237),(622,391859901187940405),(623,126035128804232467466305562),(625,9150598488138068394000),(630,15237483539476121313335),(638,35738154885173),(641,1121520015158870080),(643,16443547700),(646,15973490847),(649,3837215527698396659729),(652,7084252339178490732608),(653,1013428127953821748),(657,959376132037197876),(664,15638241320),(669,1387177409069375541),(671,139102650622004),(676,16510574782),(677,129359674862200497646247966),(680,1116979577060073505),(681,1062977070777794724),(686,1116978477548445729),(691,2398324448454615752712),(692,15503843518),(693,9187528011130022199486),(715,2398355982998258835464),(716,564565040962561218605871243316),(718,15638257704),(728,15638011944),(734,2072825),(735,1121520008716419126),(738,127008962699471),(742,136902620020800),(743,201218077605934),(750,136904298913952),(754,1107989422853562420),(756,117112150016204),(761,797224555756265524),(762,120410818732189),(765,1139516270854783028),(767,123698682232848),(770,16979845172),(771,783720903834050612),(776,31133566403654604560826376),(787,8449626711987856973876),(788,1044961022799355956),(791,15827783844637757218882),(795,136904567431381),(823,123708816744605),(836,1108005919353659527),(848,1540284404713701407),(852,1949886),(863,3210116313280856645670),(865,136903559659584),(868,1823994134176776196),(870,153933708501000),(873,14362001472),(878,8486511133003174191143),(881,1878046127945891859),(883,1769972931565568044),(888,3514649),(889,3547417),(894,3416349),(897,3383583),(899,9187491964187369340992),(901,16948995741288587545664319651470950404),(903,423386197755600928),(907,3481897),(908,3547433),(910,14499618272979467206722),(913,1819512527466643500),(924,62870636653085369849487502),(930,135252883529885),(931,1261048032200564767),(945,1117016417009041568),(946,15385071003414905135109),(955,869291495843684413),(986,15201058422391413899296),(992,51682885672992),(993,454911396825079849),(998,3210116313280722427957),(1001,3481959),(1002,1860038328989442086),(1011,153938138046481),(1020,7637744768021773295756),(1025,1117012568181407864),(1026,3121473),(1027,1396151622304153631),(1030,2293921),(1048,136905708183753),(1084,1013427027637182621),(1086,153933574184968),(1089,56825601668094157741260933),(1090,136905573966025),(1092,15237573608719084118071),(1094,123709353959584),(1095,139104932782281),(1152,1108009217821417670),(1163,869299194304897169),(1166,1116972980930379896),(1175,8560316177031829520541),(1189,123709555343393),(1200,13208337187768711503919),(1210,16980304079),(1213,3416421),(1214,51682885550112),(1215,423386198426517512),(1216,436896997308620808),(1217,169328817659957),(1218,14429986988),(1219,3383639),(1220,1135034664748851407),(1222,3383607),(1225,34088551882784),(1226,127007351972033),(1228,51682885238803),(1230,170428463505461),(1235,2040039),(1242,2535563671855448907461402672087084),(1243,16980566252),(1244,7563957791725995540620),(1248,9150310206077084893214),(1250,7010555477762455625873),(1251,18791276575),(1259,1121531562716569813),(1266,3416405),(1272,1099008066954502308),(1273,16980287693),(1278,139104663568468),(1279,16980492503),(1280,262470492037476332793191841836),(1283,75264709114047156185727048),(1286,463926290647785513),(1292,3416373),(1303,900806791725064255),(1304,3383655),(1305,8449590689239293116622),(1315,1108005919353659590),(1316,767554863252613549362604507166),(1318,139102583947318),(1322,1135017063770292289),(1329,7010605009111549714574),(1330,76473634987712128990503090),(1333,105561505669174),(1338,954868682508214356),(1339,16845750444),(1340,3210102802481504731174),(1344,11474352250389262934082),(1345,139104596779165),(1346,1135023660840157249),(1347,16711868629),(1355,15101239497),(1360,229254349103172),(1363,1139538264443338916),(1366,860217767947927560),(1368,71333560125763489279221905),(1372,105563586043937),(1373,279253416017133576),(1377,3837138962656239288328),(1378,1135043453593067585),(1379,47834259308576),(1380,47834460635168),(1383,50583239802912),(1385,1396151622304055327),(1392,9150598488138068517021),(1394,153936527171616),(1396,15100797073),(1401,1035942826683719814),(1411,10920940906132697063462),(1419,16510337196),(1420,109960826789897),(1422,267426484283635815526437519368),(1426,463921344993206345),(1428,136904834842678),(1429,9076870067985173766183),(1430,136904834859108),(1437,1035945576267300947),(1440,1071983718196297894),(1441,2048231),(1442,139104731693249),(1443,24092344328),(1444,1139547607807819828),(1452,1117012568382709880),(1453,9298194926832661831741),(1454,9298059818841827450941),(1455,153938137784337),(1458,135251608567967),(1460,1540287703248683081),(1462,3837283095438514454536),(1469,13208364209366676987945),(1470,436900846740611103),(1478,106115690315806),(1480,414377899123466272),(1484,725166955476254736),(1485,16644571177),(1486,108202698242201285109932073),(1493,869298093987987615),(1504,9150553421901131186296),(1510,869298093987979421),(1512,120410953269398),(1513,13134568226422474448964),(1515,4612077878327770497053),(1519,12953534641),(1522,1117002668415320073),(1529,106115489849489),(1530,136347764326487),(1537,1892542),(1549,1139547059529613432),(1553,1860038328989499447),(1558,154485075099686),(1561,3726656680789190901768),(1573,1040450275608510671),(1574,15436906723),(1582,7674633752569565028492),(1583,137455463686303),(1585,136905574121688),(1591,421967749342159459622661963987299036446724),(1592,215511728767022),(1594,2293897),(1597,123709018071197),(1600,16980590821),(1603,15503728817),(1605,123709488275606),(1606,1121515610669908022),(1616,16980582590),(1617,9150490359409638965264),(1618,1062977070509400240),(1619,127557309030589),(1623,35737819324447),(1635,15100805201),(1638,16711950537),(1642,3800466176181677662239),(1652,15101255881),(1656,163281637924902),(1661,15100805265),(1664,4501446954581060010003),(1665,1892571),(1666,188022595969055),(1670,1695934),(1672,136904567349461),(1673,11474370266987869519910),(1675,153935990218760),(1677,15100780689),(1688,16711983320),(1689,123709554950289),(1691,136905573990601),(1693,1400686560898859058),(1694,136904567431383),(1696,13893116063),(1705,123709488275616),(1715,127007083511974),(1716,1396172513494884393),(1725,954875284611965077),(1735,1860043276791988297),(1745,136905574064329),(1747,9298190405637694103591),(1748,15503728799),(1757,16510730467),(1758,153936527368209),(1762,1433759),(1767,12819202207),(1770,9150454358652784410640),(1783,8301899612812734611484),(1793,463918596079869984),(1798,1265568125979082825),(1803,1031444175731146949),(1805,188022797295635),(1806,11363649245956488470569),(1808,15237474527328594223145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x145402a808f004d 0x10400c801d111e 0x9c03688ee804f 0x33a400e83bf0046) (w 0x21f200cc0410032 0x200a00ec83517ca 0x8aa013ca33014a 0x1063108a7702c6)) (q (w 0x6402acbf51299 0x1ba430d8d8e80d7 0x1f616388f880db 0x286414687771305) (w 0x23e06d86eb0dd2 0x2f9400e806d0305 0x7600c8931129a 0x584036cae912b1))) (q (q (w 0x76176801d0222 0x17d440180f1011d 0x9d400e885502de 0x644a6839703de) (w 0x25dc4708d411262 0x7647c896b00fa 0x2f3449781f70b39 0x44c42a84a5190e)) (q (w 0x2534002897711c2 0x26e00e88f90032 0x26c4ac81f70021 0x1dda00ec8f9003a) (w 0x8c44ce898304ea 0x4b439f87351382 0x25bc48d88e10c5e 0x644a683c711f2)))) (q (q (q (w 0x24c4094801d127e 0x23840898bf4803b 0x7a04dc019129a 0x26c42a816f065e) (w 0x9d400e85b10056 0x28344b1401f91f2 0x134449f802b003e 0x644a688e1003a)) (q (w 0x22343b1401f92d6 0x25644e0809b8032 0x7e00e8129003e 0x9d40b7808b1755) (w 0x24fc01583bf08a6 0x2384089885509a2 0x644a6800512ee 0x31ec42a408b83ee))) (q (q (w 0x1194446893f17ae 0x25dc04589591382 0x238413e801f000a 0x4a447c8019129a) (w 0x271c439401d803a 0x9443d286f3003a 0x74439850b12d6 0x1c2a00fc019129a)) (q (w 0x55c4c9810b1332 0x12944b180570a16 0x246c470827d0732 0x74439850b02ae) (w 0x644a6855b1262 0x25200fc01f11f2 0x28644708057931a 0x7c57286eb0dd2))))) (q (q (q (q (w 0x25bc498800512ee 0x253400e887302ae 0x17243b2401f8032 0xd3c1ce81cd18de) (w 0x1a846828e1b0386 0x261c3ea84ed053e 0x1bac374897b131a 0x14dc13e850b02ae)) (q (w 0xac4b1806b01b2 0x25bc48d84d1127e 0x7c00e887302ae 0x238400c894d12d6) (w 0x19f404480b28117 0x23844ca82c11006 0x16c400e887302ae 0x22c47c8275003e))) (q (q (w 0x2f94047401f83ee 0x5f449883971a36 0x644a6819110aa 0xb1c4bb801d10e6) (w 0x238400f895911f2 0x4447c827512d6 0x7dc47c801f12b2 0x23e40be809a8023)) (q (w 0x64442a801f12b2 0xb1c4bb801d10e6 0x46470801111f2 0x4456280190131) (w 0x25643598054803b 0x47200fc0190022 0x4403582e30aba 0x2262fa813880ab)))) (q (q (q (w 0x1ac045c2e30239 0xfc41a408f8022 0x7c008808f02ce 0xa44470403f80aa) (w 0x4468b86e9131a 0x23c68d8be4811f 0x7c02a803f10e6 0xfe5748872803f)) (q (w 0x21ca047ca971835 0x23c4ac850b1506 0x25344bb83c713fa 0x7c02a808b011f) (w 0xc5a045c0110032 0x23c17188e1067e 0x7c02a80110032 0x119463d408b8116))) (q (q (w 0x23c2a8870e811f 0x22c00f8019129a 0x4403582e300aa 0x39a008c01d12b2) (w 0x11e4371810909b2 0x7ec39186f70d92 0xc241698744803b 0x7e2858873065e)) (q (w 0x15628780e309bd 0x17540ea82730aa5 0x1ae298809f034e 0x512045c41d0169) (w 0x24a047cbdf068e 0xee03b87390076 0x25b203ec07d12ed 0x136c47d40938226)))))) (q (q (q (q (q (w 0x16f44a740958226 0x248c0f78a4c8137 0xf1c4a089a70596 0x64361409f8136) (w 0x1bc423f40a58022 0x14ec657873510d6 0x6404d80a50826 0x104400c88d50022)) (q (w 0x4404d80a50826 0xb2c4b640a58032 0x2a600889a70032 0x2ce00885bd11c5) (w 0x4415a80ab0021 0x2d615a80108157 0x1f9c06d8165103d 0x4a42fa854b0de2))) (q (q (w 0x55c4be40bb91ea 0x210c05d88610a16 0x23cc4658397012a 0x269c10d80b511de) (w 0x2ac3418011014a 0x23a408788ea812b 0x25600880950046 0x25405a835711d5)) (q (w 0x232a04ac011093e 0x2d405288ef09a2 0x70c00e40ab812a 0x1e7c1b682dd05d6) (w 0x8bc3e68ac914f2 0xf1c1cb8b2516d2 0x1c1c238827d04d2 0x269c47988e51bde)))) (q (q (q (w 0x9f45eb88f50022 0x7605283c71196 0xdb409586e30961 0x2b243cf873f0e6a) (w 0x2da4317832b045e 0x11c413e8269072e 0x294465801d0a06 0x444d388f311ca)) (q (w 0x2ac04a80b511ea 0x19f4205800a803b 0x1a9c2f6820912e6 0x14243548b171942) (w 0xc6418d831d0a0a 0x40b5899312fa 0xe5c08c80a50022 0x4400e80a50152))) (q (q (w 0x32043188aa6812b 0x4432980948153 0x190c11e8c62812b 0x2540e88011093e) (w 0x31d405340958022 0x116c1dd86f10bea 0x14ec08887350992 0x24da053c01d05c6)) (q (w 0x25434180a7150a 0x1acc0598095803a 0x25600e809511ae 0x174400689b713ad) (w 0x4424f801900fe 0x127c1ab400d877e 0xb8c08840a78022 0x59c68d88268157))))) (q (q (q (q (w 0x24ec26d884b0156 0x7400683fd014e 0x25428a8011134e 0x16f400b400d814a) (w 0x72059c0950022 0x11944a580b30156 0x3405389230996 0x234a006c0950022)) (q (w 0x3604a800d014e 0xb8c35984fd11ad 0x256052801d078e 0x236c2388397158d) (w 0x7400689a709ba 0x1acc2df8011014a 0x4426e8095078e 0x29e052801d001a))) (q (q (w 0x29c0af81670bfd 0x74052809509ba 0xa94017400d801a 0x269c16388f2803b) (w 0x7415f402f8022 0x232c46b8a4d098e 0x4400c802f03de 0x761df800d014a)) (q (w 0x534017c4c70a59 0x29e0118186812b 0x2a055c6431689 0x62c596895d0586) (w 0xc6470e8d410a92 0x2674524887104fe 0x26340d78057025e 0x3437586e91432)))) (q (q (q (w 0x29432988f312ce 0x444d388db04fa 0x23403c89b880af 0xcbc2a482f50016) (w 0x9e44388bcd1a82 0x2b94417814d02ae 0x24c429805716be 0x134449d80ab0062)) (q (w 0x269c479865311b6 0x236052800d0022 0x269c01889f3013d 0x18c40204093877e) (w 0x236421e8e171b8a 0x4216897f1652 0x2c049839700be 0x35045c686530a92))) (q (q (w 0x340f78cd510be 0x10600c8011014a 0x1e42318c5d05e9 0x58440e884117e6) (w 0x43203cc14d02d2 0x1e402084cd1a62 0x194c6a085490016 0x3354465885f171a)) (q (w 0x6428a808d03de 0xefc00680a50022 0x7ac69981348033 0x214c02b84c702fa) (w 0x9f411881831276 0x259c47988db12a6 0x74018805f077e 0x444d380a50032))))))) (q (q (q (q (q (q (w 0x10b446c4041801a 0x235c0008637012a 0x15c01088d280af 0x74018804103de) (w 0x29400889a70032 0xc200cc00d00be 0x35400c401d8d66 0x3400880a7001a)) (q (w 0x46418892a801b 0x6601585a1140d 0x24ea010c0350139 0x32008c9a70022) (w 0x113c4a7400d8006 0x3e22f800e8083 0x15e21f804b0ad1 0x105a03cc3f50015))) (q (q (w 0xe45a1408d8a02 0x24e0a584570073 0x81c04ec00d0339 0x171400383f91c2e) (w 0x141c32e8539055e 0x340f2409f801a 0x29e00682b2814b 0x2ae0018d1112ed)) (q (w 0x2aa059c0c5038d 0x2a2055c00d027e 0x2d600681a90a62 0xc4bb80ab0131) (w 0x2ee0f7896a8133 0x24ca062c0a70131 0x26c4d3802b0062 0xc606280ab0132)))) (q (q (q (w 0xc601885bd0131 0x26613d818b018d 0x2ae1468b2b0555 0x15202bc05712d5) (w 0x2ca02ac47709de 0x1acc01840b3801a 0x3140f288f8818b 0x32e006800312b2)) (q (w 0x24745798ca70179 0x6cc32d81f91202 0x6a429882c3013e 0x12e4059847d0056) (w 0x34001894d0196 0x3560628958813f 0x81a06dc0a511f1 0x18ac1f780f90c52))) (q (q (w 0x1746e285e91006 0xc6418f88731a1a 0x203467d405d801a 0xa343748dbd106a) (w 0xac04f8931072e 0x14c40d482c300ba 0x17600680030196 0x174049c09312d5)) (q (w 0x36c06580030a62 0x146c06a405d8006 0x72204fc00d0006 0x263438b82a90132) (w 0x340df86e90dde 0x9b4439815701ba 0x146c4ac80c300be 0x26600688550602))))) (q (q (q (q (w 0x2644b585910159 0x24c402e809f11f2 0x266001802b10aa 0x2c70b86310c4d) (w 0x350412e84250a92 0x27e006865b065e 0x1594373839518e1 0x72430c820b173a)) (q (w 0x263451887170552 0x1ba437783230642 0x21cc3668abb1586 0xc435988f9013e) (w 0x2640b0805f12de 0xac4988587037e 0x1ab204cc05d0006 0x3ec2f3804b0cfa))) (q (q (w 0x17404c896b0cba 0x2e6a025c003129a 0x7240c580bd069a 0xc64155873d0e2e) (w 0x340df852f1a1a 0x24045e080cf15e6 0x196c64581f90206 0xac498805d0ab6)) (q (w 0x256425c80b308fa 0x266001894d0096 0x12643448523148d 0x25ac32e8c4b004e) (w 0x12c4ac84b90132 0xc283894d08fa 0x12945cd4027801a 0x9c0f7896b0942)))) (q (q (q (w 0xc015893100ba 0x3444013c00311c2 0x17669880268097 0x17426380c51285) (w 0x1b4a02ec04b004e 0x23ba025c05d0096 0x9a02ec00d05e6 0x6204cc00d0566)) (q (w 0x194c01881ef0d66 0xd9c013804b0132 0x9c4d380310c6e 0xc431b81008033) (w 0x23ca00cc0270032 0x173404c81ef05e6 0x3401389a70056 0x232a015c0190096))) (q (q (w 0x9c00c802b05e6 0x18e40164019801a 0x1212013c00d0c52 0x2532015c00d02da) (w 0x1acc1e38977027e 0x24fc05288f9005b 0x24fa018c00d0032 0x340018019005a)) (q (w 0x20d45f98872805b 0x2612025c16902ae 0x2ab4353409984de 0x2d6441a867d00b2) (w 0x196c04c804508d2 0x34180804b01fe 0x253400f87c0808b 0x12c00c893f008a)))))) (q (q (q (q (q (w 0x22022c00d0602 0x12c55d83191806 0x34498805f0602 0x253425280ba8097) (w 0x11449884d30096 0xc401688f901fe 0xc47080190a2a 0x3640588c2c805b)) (q (w 0x3fc00c893f0063 0x23e40b084f5014a 0x215400c893f009e 0xb600188e1005a) (w 0x18a46e7801b0079 0x6e006850706fa 0x17940d685d51561 0x250201ec4250be6))) (q (q (w 0x26a022c0190102 0xb402283c70606 0x12e14e80a8808b 0x3400c85a11282) (w 0x3409f8932809f 0x178c5a385648103 0x18a431885350d46 0x161c2b38875084a)) (q (w 0x17c09f896d1b4e 0x269c0b580a70102 0xf1c04d86570b42 0x23ea027c00d009e) (w 0x34179804f1692 0x13c02588e2809f 0xb42d08019008a 0x6453a4045801a)))) (q (q (q (w 0x84c1de80308097 0x13e00680f307b6 0x6c303863118bd 0x55c018401b801a) (w 0x34c4027801b10c2 0xc0c47685190ca6 0x1acc47980a7037e 0x16844d3804b09e6)) (q (w 0x8c53583bf0046 0x12e022802d077e 0xb2027c00d05e5 0x2182040c00d0566) (w 0x55c55c881f007a 0xc201ec00d02d2 0x23b432b803d037e 0x23cc074808103de))) (q (q (w 0x269c35985cd11d6 0x12c02780450d06 0x29ac00c8515005a 0xb60168045009e) (w 0x4a01ec3c70135 0x24fa022c06500d2 0x340fa404b8006 0x1a6006828880cb)) (q (w 0x30a040c00d0545 0x341584099801a 0x27e00682fe8137 0x141a056c00d0615) (w 0x3414340b1801a 0x2ee00681ac8167 0x14fa05ec00d0379 0x342cc40c3801a))))) (q (q (q (q (w 0x32e00680e4818b 0x2da067c00d0bc9 0x342f940b7801a 0x37e00685fa81ab) (w 0x181a071c00d0c09 0x3431440e5801a 0x3a600682ae81cf 0x3aa05cc00d0171)) (q (w 0x3405f40eb801a 0x3c600680f2817f 0x6a2079c00d0539 0x3405740f5801a) (w 0x20e0068082815f 0x31a00ac00d0029 0x340cb40c7801a 0x146006805081f3))) (q (q (w 0x2562006c00d0301 0x3cc05440fb8006 0x2a62d08019111e 0x3ce2128dbb01cd) (w 0x3f6436845b0acd 0x1c64112824d160d 0x159442787d700ca 0xd9401485350892)) (q (w 0x175407880e70bc6 0x3f421280f30176 0xfcc493805f0b0e 0x2a44ad80a7037e) (w 0x2c432b804f11de 0x254c2d08019126e 0xb40018959134e 0x152405d807880cb)))) (q (q (q (w 0xc7c436801b1a1a 0x6e32985a10632 0x6c03cca810555 0x29c0df81ef124e) (w 0x429e81e3109e 0x24dc4d3895312aa 0x250c02e8019005a 0xb4001895900ca)) (q (w 0x2d400189768037 0x4ca032c01b1a7a 0x19f4272808501c2 0x94c04189b50906) (w 0xa0c3488343049a 0x1c0c4c68759100e 0x159c37486f10386 0x59c04388731a2e))) (q (q (w 0x25bc68d8be5106a 0x34f46748019127e 0x109406781d88107 0x21632d85310032) (w 0x154418f80831721 0x24fc674808510e6 0x2e42041cd3d0032 0x24fc1fa81b30632)) (q (w 0x1aa042cd3d0032 0x9ac045841d004a 0x6421280151b8a 0x214023853101ea) (w 0x20c42a855d09fe 0x642ad8003127e 0x3d400d8d3d0002 0x27411c401580ca)))))))) (q (q (q (q (q (q (q (w 0x1c4f882070ba6 0x14e407485c50cba 0xc07a80b112d6 0x1e00d8d3d002a) (w 0x159a009c0bf0025 0x1a00ac8730aa2 0xcdc00d8d3d1736 0xaec2de8c1a800f)) (q (w 0xccc49a40258032 0x70c4da8ace808f 0x1ae6e280e480cb 0x20e18f86871721) (w 0x28041a1825309c5 0x1a4444487591a36 0x158437486f109f6 0x11c456480d9159e))) (q (q (w 0x2b4c0e181e303c2 0x1f04540850f0a22 0x1ac4398551063e 0x78c060896b03c2) (w 0x24fc4b7894d001a 0x6429e8465014e 0x1bcc0cd4085804a 0x25ac0f08b690f4a)) (q (w 0x24c4238800d03c6 0x214053893f129a 0x2b84439400d8032 0x78403c831f010b) (w 0x25bc4a680ff03c6 0x3400c853d127e 0x1e42658c6280f3 0x15a03cc0b10b46)))) (q (q (q (w 0x15e4a6893103de 0x9a043c59710d5 0x19bc03580f11af6 0xd9422440278032) (w 0x2d94426806b81e2 0x6449a8dc5004e 0x21ac18f80868117 0x194c02f81bf0116)) (q (w 0x16844d38925128e 0x28bc5408d68810f 0x24b40f18849004e 0x6429e804703de) (w 0x123c146408b8002 0x1ba428789e5131a 0x1d1c18f80970dd6 0x684429802710e2))) (q (q (w 0x6ac59d83c51256 0x269c2d080870116 0x94006807900ae 0x400c80070006) (w 0xc06d40078036 0x6c69e8007001b 0x178c6898d68804b 0x14d435386a30632)) (q (w 0x24c42ab81db0b0e 0xbc44b581c10052 0x3a413785d500d2 0x196c07f89850176) (w 0x34f4012800311f2 0x1c00d80190162 0x25340f78930804b 0x23cc4d380c88053))))) (q (q (q (q (w 0x7bc0c285cc80d3 0x6406480a70ca6 0x5f43b140798da6 0x13fc0a78030810f) (w 0xc649f808703c2 0x1194018835510e5 0x6fc0f780231262 0x6c0018079014a)) (q (w 0x1c36980210576 0x24a010c019004a 0xc61df85a30046 0xc4052804f00ad) (w 0x94001802100d2 0x1e00d8019000e 0x235442f8e0d0e8d 0x2d9403588408037))) (q (q (w 0x17c00d8dc5004e 0x61464688cb08e2 0x34c446d804f11aa 0x34f401e80a70ca6) (w 0xc47089a70b42 0x6400388d311ae 0xff44bb4007805a 0x23ac027893e8033)) (q (w 0xaec01e8c1a8037 0x9620f894c8043 0x11c41e38e0300c9 0xb61d48942804f) (w 0x11c4010807303c1 0x2e40094031929a 0x15e00380b68027 0x12b41c884810555)))) (q (q (q (w 0x220c0da4065837e 0x1ae001896280d3 0x209c12a8cf1160d 0x248c2ee81bf02ea) (w 0x982039c93f078a 0x331c5b6407983ce 0x30ca043c36b00be 0x22e42a893f09fe)) (q (w 0x3e4063821d0369 0x1c04c80ad024e 0x1d443c80c50c76 0x202049c00702fa) (w 0x298a034c00700d2 0x1a4009808f0086 0x2f7c13780b301da 0x1d40bb834506a2))) (q (q (w 0x102400785288087 0x13c4794069898e 0x2c72040c9a703de 0x1c035408f8d1a) (w 0x2c06f8a6480d7 0x196c04f8975015e 0x156c6268337012f 0x30c003894d12ee)) (q (w 0x276001894d12ee 0x27204bc0c3012d 0x2760018977000a 0x33a407d409f8d66) (w 0x296001894d013e 0x156c23e84b90091 0x253404f80fb014a 0x56455040498006)))))) (q (q (q (q (q (w 0xdac6de86eb12f6 0x24c404e806b02e2 0xc024804b014a 0xa6a054c09f01f6) (w 0x2a442a855d09fe 0x24c4024804b06d6 0x1ac04e8003014a 0x1acc54b89588093)) (q (w 0x14a052c003013a 0x25bc00a86bf1a02 0x182029c31f0252 0x67c4bd855f0332) (w 0xd0c3a88753051a 0x201a030c53704a6 0x2a601382831a76 0x13ec346805300c2))) (q (q (w 0x14dc34884eb0d0e 0x25bc18f815508e2 0xe444f283c280a7 0x5435f873b009a) (w 0xc7c094847115a6 0xb641728026802b 0x1a544028342804f 0x9c05485cb04a6)) (q (w 0x14dc02980150106 0x119418f815508e2 0x12c2d8809f12b2 0x2744b788e1014a) (w 0x124001800100d6 0x1bc0698ca4802b 0x5441a8ca304ee 0x78c42a86830b62)))) (q (q (q (w 0x27402480a50096 0x1c001809f12b2 0x215404f8959010a 0x1284052804b03c6) (w 0xada00ac0490006 0x544988049072e 0x10b2013c00311c2 0x1b2029c16700b6)) (q (w 0x21cc029883505f2 0xc00a8931004e 0x4035809d0092 0x9e1c88d66802b) (w 0x179c07d89ff1589 0x253400a896b020a 0x12600182f90006 0x1674681800f0071))) (q (q (w 0xc4b5804912b2 0x29c00680a7002a 0xaac4b080ee801b 0xaa007c00d037e) (w 0x144a00ac469008a 0x32015c00d04aa 0x43c17c403980ae 0x9e403d40458072)) (q (w 0x2645af883502f2 0x25aa024c00d00ea 0x12a4013c1b7004e 0x1ba44c387d51c42) (w 0x43c03a801f0092 0x6c442a401f801a 0x7e08788f9003e 0x19c71080270d41))))) (q (q (q (q (w 0x9e00689870a16 0x3c04885cb031d 0x36a44b585810a6e 0x144bb802710e6) (w 0x1ba44bd898d1462 0x11447c801f0dd6 0x43c4b1896f0072 0x43c4708007001a)) (q (w 0x22144ac400f8006 0x3e0568003001e 0x1c0068005016d 0x5b406a8070800b) (w 0x17340028a54803f 0x3c0018931124e 0x342022ca97001f 0x322c6a9856b03f2))) (q (q (w 0x32c0568c6308fa 0x2c640e54049898e 0x23438e4053801a 0x173c2e387e117a6) (w 0xd0c126824f0c16 0x5ec4248b5d00aa 0x10cc2f1805308d6 0x1c5c3e9875116f6)) (q (w 0x1cf44c686fd12f6 0x28bc0aa8ad30e76 0x160447e892d10ce 0x3449488d1037e) (w 0xac4124053800e 0x2494296805302ea 0x5c2c081bf0092 0x194c26380690022)))) (q (q (q (w 0x3c49480031262 0x1c006804511a2 0x17340018930801f 0x2a12007c045001e) (w 0x132c49b804b0b7a 0x26c0118d3711d6 0x3e007804b1246 0x1c00682f9016d)) (q (w 0x444d3801c8023 0x1c0078011816e 0x269c36e401d801a 0x11646b895901fa) (w 0x34007805f003a 0x740028044803b 0x34007800300be 0x340038010800b))) (q (q (w 0x254c0f789428023 0x235c4ac89a7150e 0xc00280e30022 0x2d02002c00d001e) (w 0x19c61181b70632 0x179c06e83910dd2 0x25ac0ab850b1302 0x1284470802910e6)) (q (w 0x2040064011801a 0x217c66a88da803b 0x4400689a7003a 0x7600683bf00be) (w 0xa447c8da912d5 0x3401c84a111c2 0x232c0f788f2808b 0x269c0278049801a))))))) (q (q (q (q (q (q (w 0xefc01c801d008a 0x1744ac401d8006 0x140078003003a 0x340f780b6800b) (w 0x7600183c5000e 0x234a01cc4a1016d 0x3c0028937003a 0x18c418c80aa800b)) (q (w 0x179c32c8b430d52 0x17c0aa8566803b 0xd0a022c00d037e 0x28c43ab8b7b057a) (w 0x95458387130e2e 0xb9c0a681751052 0x11443581eb005e 0x2514020857f037e))) (q (q (w 0xcdc4a688d5004a 0x96003800d0236 0x76374898d0039 0x25ac2a8804181ba) (w 0x11600681ef00be 0x18640ca857b00f1 0x25ec4c68717100e 0x345c37586e90dde)) (q (w 0x21c44ae81550ace 0x1144d384c718c6 0x7bc0d580ad00be 0x102022c007001a) (w 0xb42020c96b0aba 0x9543ac83430632 0x5d406e882f0de2 0x318c0178b5b029a)))) (q (q (q (w 0x22402089a7098e 0x17c0f7807f008a 0xbe003800d015a 0x5c04a842d11b5) (w 0x236447089a700d2 0xc08d8025005e 0x34000805f077e 0x178c19e4001800e)) (q (w 0x19443480a315a6 0x1304004831900e6 0x194c2bf8537037e 0x24e44698047134e) (w 0x40258003078a 0x34002800f077e 0xa44b54001800e 0xefc024804f11c2))) (q (q (w 0x743664009801a 0x1434049887310aa 0x269c2f388e111f2 0x46c36980030012) (w 0x6a004c00d00be 0x1400780090006 0x2dc07d40018002 0x2002c00d000e)) (q (w 0x3ac00a40098912 0x561f08988801f 0x5e00480310001 0x3200dcb9b0019) (w 0x2dc493401d8676 0x1842012c007001a 0x2c02685db03be 0x35403b87f9003e))))) (q (q (q (q (w 0x4a005c00d02da 0x2c0288bd1019a 0x33c0b680d50142 0xac415400b884a) (w 0x112407e884f0016 0x641b5858d037e 0x17c4a8895311ae 0x195c32f89a7016e)) (q (w 0x128404d83f3004a 0x25c003800d0002 0x1c00d89a7189a 0x2c01c88ee8017) (w 0x6c0a3800d000e 0x2c1c9803c8017 0x4e00380010036 0x116c436831f0039))) (q (q (w 0x640b6800e8033 0xf4359802b1056 0x6c00985810016 0x66000800d037e) (w 0x64000800b0059 0x6c005803d0d66 0xf44d383670002 0x404000801b0016)) (q (w 0x400d800b007a 0xcc35981248033 0x6c005803d0026 0xd9c000800d0032) (w 0x6c005803d134e 0xdd41e640138002 0x236446b88d511a2 0x6c005803d0d06)))) (q (q (q (w 0x3400080130032 0x269c1b380070012 0x400d800b007a 0x42858b7c8027) (w 0x1640b480d68033 0x76000800d08e2 0x7440f8b99001d 0x1464083801910c2)) (q (w 0x18c1e688e911de 0x23cc478803d0d06 0x2c476801b134e 0x1c00680010026) (w 0x25146d18032801f 0x3c00d800b0136 0x4e0038001001a 0x25740f78da31251))) (q (q (w 0x3c00d809b134e 0x7e00680070026 0x960078ccd0035 0x2092014c32b0001) (w 0x78c01588491a36 0x16040df800f004a 0x4009801f0052 0x1f0c00f400f801a)) (q (w 0x7e000800d0026 0x3c00f80251255 0x2364007c01b134e 0x17c047401f800e) (w 0xf41e6839706d6 0x14dc2c0801b0016 0x40068013003e 0x236c007802511a2)))))) (q (q (q (q (w 0x3e00d89a7001e 0x23c4014802511d1 0x23b400d89a711e6 0x2e003800b001e) (w 0x33a4002400f866e 0xefc0118003129a 0x271405e40138016 0xcbc5f9827903a6)) (q (w 0x74439883502e6 0xc2ad84f30032 0xefc0118013078e 0x66000800d0016) (w 0xea00dc1890015 0x101c19683a1002a 0x5f42328279122e 0x1e005800700ea))) (q (q (w 0x54c56182651575 0x21cc00384e300b2 0x12840358581037e 0x1d40be8013006a) (w 0x644ac84650036 0x2c1df80230006 0x1e0008009001a 0x2564003832f0085)) (q (w 0xefc01180030032 0x138a003c00d0016 0x13fc439846715d2 0x256400381e1002e) (w 0x4c25083c70032 0x2c1df80230006 0x1ed2003c0010012 0x55c013802109e6)))) (q (q (q (w 0x2564002860d0a16 0x179c2cd8873027a 0x36a44ca8117190e 0x8c003800312d6) (w 0x2c0048001077e 0x4e027800a800f 0x1d42258dd50021 0x11c442a84f308f6)) (q (w 0x163402f80f7078e 0x24c44ac800506d6 0x2c001800700d6 0x2c027800d0002) (w 0x21c68d8036800b 0x24c42c6826d10e6 0x5f403580070006 0x2c000800d000a))) (q (q (w 0x53c01f88348017 0x2c42a808b02ba 0x24c402f800500fa 0x2403580070006) (w 0x47a002c00f001a 0xc49880050f86 0x34000800700d6 0xc47040018026)) (q (w 0x130002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h11 h12 h28 h44 h58 h59 h64 h81 h91 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u120 Z2897 120)⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),Z4081,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2349,Z3458⟩,⟨(R Z824 u76 76),Z1753,Z2651,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3904,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,(R u92 Z1328 92),Z2170,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z720 u110 110),Z4100,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1565,(R u64 Z2451 64),Z3522⟩,⟨Z908,Z1788,(R u120 Z2684 120),Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3945 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R Z2009 u111 111),(R u121 Z2974 121)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R u21 Z1456 21),Z2255,Z3318⟩,⟨⟨Z762,Z4122,Z762,Z762⟩,(R u64 Z1622 64),Z2557,Z3579⟩,⟨Z946,Z1819,(R u101 (R u85 Z2742 85) 101),Z3775⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,Z1216,Z2052,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z618,(R Z4062 u91 91),Z618,Z618⟩,Z1512,(R u101 Z2320 101),Z3395⟩,⟨⟨(R u12 Z790 12),Z4143,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2610,Z3635⟩,⟨(R Z1011 u28 28),Z1864,Z2804,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,(R u121 Z1271 121),Z2117,(R u64 Z3162 64)⟩,⟨⟨Z675,Z4085,Z675,Z675⟩,Z1542,Z2387,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2661,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),Z1958,(R u121 Z2935 121)⟩,⟨⟨Z405,Z4029,Z405,Z405⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z724,Z4106,Z724,Z724⟩,(R u127 Z1583 127),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3545⟩,⟨Z924,Z1798,Z2688,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2024,(R u121 Z2978 121)⟩,⟨⟨(R Z509 u76 76),Z4048,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u85 Z1482 85),Z2263,Z3325⟩,⟨⟨(R Z775 u111 111),Z4127,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u92 Z1638 92),(R Z2565 u58 58),Z3608⟩,⟨Z959,(R Z1839 u44 44),Z2770,Z3782⟩⟩,⟨⟨⟨Z180,Z3970,Z180,Z180⟩,Z1220,(R u120 Z2056 120),(R u92 Z3098 92)⟩,⟨⟨(R Z644 u5 5),Z4067,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2332,Z3432⟩,⟨⟨(R u12 Z795 12),Z4149,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1724,(R Z2618 u59 59),Z3645⟩,⟨Z1016,Z1869,(R u120 Z2838 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3888,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R Z347 u69 69),Z4017,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1293,(R (R Z2142 u10 10) u58 58),(R u64 Z3174 64)⟩,⟨⟨(R Z697 u10 10),Z4089,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1546,Z2400,Z3505⟩,⟨Z897,Z1765,(R u120 Z2674 120),Z3707⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4035,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1433 92),(R Z2219 u111 111),(R u64 Z3277 64)⟩,⟨⟨Z744,Z4111,Z744,Z744⟩,(R u127 Z1595 127),(R (R Z2486 u111 111) u128 128),Z3566⟩,⟨Z929,Z1808,(R u120 Z2692 120),Z3756⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3953,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1193,(R Z2036 u56 56),(R u121 Z2982 121)⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4053 u91 91),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u85 Z1493 85),(R Z2273 u76 76),Z3335⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,(R Z1656 u128 128),Z2589,Z3614⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1844 u44 44),(R u120 Z2790 120),Z3787⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3974,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨Z651,Z4071,Z651,Z651⟩,Z1524,Z2340,Z3437⟩,⟨⟨Z807,Z4157,Z807,Z807⟩,Z1729,Z2641,Z3653⟩,⟨Z1027,(R u37 Z1882 37),(R u120 Z2842 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z375,Z4021,Z375,Z375⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2166 u110 110),(R Z3206 u128 128)⟩,⟨⟨Z709,Z4093,Z709,Z709⟩,Z1553,Z2439,Z3515⟩,⟨Z902,Z1774,(R u120 Z2678 120),Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3940,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z491,Z4039,Z491,Z491⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2250,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z751,Z4116,Z751,Z751⟩,Z1609,(R u121 Z2516 121),Z3572⟩,⟨Z941,Z1814,(R u37 (R u21 Z2716 21) 37),Z3760⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3961,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1206 u56 56),(R u120 Z2047 120),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R (R (R u12 (R (R Z588 u10 10) u11 11) 12) u28 28) u44 44),(R Z4057 u91 91),(R (R (R u12 (R (R Z588 u10 10) u11 11) 12) u28 28) u44 44),(R (R (R u12 (R (R Z588 u10 10) u11 11) 12) u28 28) u44 44)⟩,Z1504,(R u37 Z2285 37),Z3351⟩,⟨⟨Z786,Z4138,Z786,Z786⟩,(R u37 (R u1 Z1677 1) 37),Z2593,Z3618⟩,⟨Z992,Z1853,(R u120 Z2794 120),Z3810⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,(R u120 Z1228 120),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨Z660,Z4076,Z660,Z660⟩,Z1532,Z2345,Z3447⟩,⟨Z817,Z1737,Z2646,Z3661⟩,⟨(R u21 Z1052 21),(R u101 Z1890 101),(R u120 Z2888 120),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u120 Z2898 120)⟩,⟨⟨Z308,Z3997,Z308,Z308⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3158⟩,⟨⟨(R Z669 u69 69),Z4082,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2353,Z3460⟩,⟨(R u21 (R u1 Z836 1) 21),Z1754,Z2655,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,Z1339,(R (R Z2191 u44 44) u59 59),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R Z721 u110 110),Z4103,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1570,(R u64 Z2455 64),Z3524⟩,⟨Z920,Z1791,(R u120 Z2685 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),Z2011,(R u121 Z2975 121)⟩,⟨⟨Z504,Z4044,Z504,Z504⟩,(R u21 Z1461 21),Z2257,Z3319⟩,⟨⟨Z767,Z4124,Z767,Z767⟩,(R Z1627 u28 28),Z2560,Z3598⟩,⟨Z954,Z1822,(R u101 (R u85 Z2745 85) 101),Z3776⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u92 Z3088 92)⟩,⟨⟨Z622,(R Z4063 u91 91),Z622,Z622⟩,Z1513,(R u101 Z2322 101),Z3401⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,(R u101 (R u65 Z1704 65) 101),(R Z2615 u59 59),Z3639⟩,⟨(R Z1013 u28 28),Z1865,Z2806,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z1905,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u58 58),Z3168⟩,⟨⟨Z687,Z4086,Z687,Z687⟩,Z1543,Z2389,Z3491⟩,⟨Z883,Z1760,Z2662,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R (R Z429 u10 10) u11 11),Z4031,(R (R Z429 u10 10) u11 11),(R (R Z429 u10 10) u11 11)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R Z2196 u11 11) u59 59),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z727,Z4107,Z727,Z727⟩,Z1587,(R (R Z2483 u110 110) u111 111),Z3546⟩,⟨Z925,Z1799,Z2689,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2029,(R u121 Z2979 121)⟩,⟨⟨Z551,(R Z4050 u91 91),Z551,Z551⟩,(R u85 Z1484 85),Z2266,Z3327⟩,⟨⟨(R Z776 u111 111),Z4128,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u92 Z1643 92),(R Z2567 u58 58),Z3610⟩,⟨Z969,(R Z1840 u44 44),Z2771,Z3783⟩⟩,⟨⟨⟨Z183,Z3971,Z183,Z183⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R Z3099 u128 128)⟩,⟨⟨Z645,Z4068,Z645,Z645⟩,Z1518,Z2335,Z3433⟩,⟨⟨(R u12 Z796 12),Z4151,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1726,Z2626,Z3649⟩,⟨(R u92 Z1017 92),Z1870,(R u120 Z2839 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3892,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨(R Z352 u69 69),(R Z4018 u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3178⟩,⟨⟨Z700,Z4090,Z700,Z700⟩,Z1547,(R Z2406 u63 63),Z3508⟩,⟨Z898,Z1770,Z2675,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1435 92),Z2220,(R u64 Z3280 64)⟩,⟨⟨(R Z745 u11 11),Z4112,(R Z745 u11 11),(R Z745 u11 11)⟩,(R u127 Z1599 127),(R (R Z2487 u110 110) u128 128),Z3568⟩,⟨(R Z930 u81 81),Z1810,Z2693,Z3757⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3954,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1196,Z2042,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4054 u91 91),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,Z1496,(R Z2275 u76 76),Z3337⟩,⟨⟨(R u12 Z782 12),Z4134,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1659,Z2590,Z3615⟩,⟨(R (R Z986 u81 81) u91 91),Z1845,(R u120 Z2791 120),Z3789⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3978,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1225,(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨⟨Z654,Z4072,Z654,Z654⟩,Z1527,Z2341,Z3439⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,Z1732,Z2642,Z3656⟩,⟨(R u92 Z1030 92),(R u37 Z1885 37),(R u127 Z2849 127),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1107 85),Z1931,(R u57 Z2928 57)⟩,⟨⟨Z378,Z4022,Z378,Z378⟩,(R u92 Z1316 92),Z2167,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z711,Z4097,Z711,Z711⟩,Z1554,(R u64 Z2443 64),Z3517⟩,⟨Z903,Z1775,(R u120 Z2679 120),Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1154,(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2251,(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨⟨Z752,Z4117,Z752,Z752⟩,(R u64 Z1610 64),(R Z2537 u81 81),Z3574⟩,⟨Z943,Z1815,(R u37 (R u21 Z2719 21) 37),Z3762⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3963,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1213,Z2048,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R (R (R u12 (R (R Z589 u10 10) u11 11) 12) u28 28) u44 44),(R Z4058 u91 91),(R (R (R u12 (R (R Z589 u10 10) u11 11) 12) u28 28) u44 44),(R (R (R u12 (R (R Z589 u10 10) u11 11) 12) u28 28) u44 44)⟩,Z1506,(R u37 Z2287 37),Z3353⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3619⟩,⟨Z995,Z1855,(R u120 Z2795 120),Z3811⟩⟩,⟨⟨⟨Z290,(R Z3985 u91 91),Z290,Z290⟩,Z1235,(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨Z663,Z4077,Z663,Z663⟩,Z1533,Z2346,Z3449⟩,⟨Z818,Z1749,Z2647,Z3663⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u120 Z2889 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u120 Z2901 120)⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u64 Z3160 64)⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2383,Z3465⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,Z2656,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R (R Z1363 u28 28) u59 59),(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R Z722 u110 110),Z4104,(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1577 u63 63),(R Z2457 u44 44),Z3525⟩,⟨Z921,Z1796,(R u120 Z2686 120),Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),Z2016,(R u121 Z2976 121)⟩,⟨⟨Z505,Z4045,Z505,Z505⟩,(R u85 Z1475 85),Z2260,Z3321⟩,⟨⟨(R Z773 u111 111),Z4125,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u92 Z1633 92),(R Z2562 u58 58),Z3602⟩,⟨Z956,Z1825,(R u101 (R u85 Z2746 85) 101),Z3778⟩⟩,⟨⟨⟨Z174,Z3968,Z174,Z174⟩,(R u120 Z1218 120),(R u120 Z2054 120),(R u92 Z3093 92)⟩,⟨⟨Z634,Z4065,Z634,Z634⟩,Z1515,(R (R Z2325 u110 110) u111 111),Z3403⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,Z1712,(R Z2616 u59 59),Z3641⟩,⟨(R Z1014 u28 28),Z1867,(R (R Z2830 u56 56) u63 63),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,(R (R Z1282 u81 81) u91 91),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u64 Z3172 64)⟩,⟨⟨(R Z694 u10 10),Z4087,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1544,Z2391,Z3495⟩,⟨Z894,Z1761,Z2663,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1132 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u11 11) u59 59),(R Z2217 u111 111),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z734,Z4108,Z734,Z734⟩,(R u127 Z1588 127),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3563⟩,⟨Z927,Z1800,(R u120 Z2690 120),Z3752⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z1182,(R Z2032 u56 56),(R u121 Z2980 121)⟩,⟨⟨Z556,(R Z4051 u91 91),Z556,Z556⟩,(R u85 Z1487 85),(R Z2271 u76 76),Z3328⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,(R u92 Z1644 92),Z2586,Z3612⟩,⟨Z972,(R Z1842 u44 44),(R Z2776 u56 56),Z3784⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,Z1222,Z2059,Z3105⟩,⟨⟨Z647,Z4069,Z647,Z647⟩,Z1519,Z2336,Z3434⟩,⟨⟨Z805,Z4152,Z805,Z805⟩,Z1727,Z2630,Z3651⟩,⟨(R u92 Z1020 92),(R u37 Z1874 37),(R u127 (R u120 Z2840 120) 127),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z354,Z4019,Z354,Z354⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2164 u110 110),(R Z3183 u58 58)⟩,⟨⟨Z703,Z4091,Z703,Z703⟩,Z1549,Z2435,Z3509⟩,⟨Z899,Z1771,Z2676,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4037,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1438 92),(R Z2221 u111 111),(R u64 Z3283 64)⟩,⟨⟨(R Z747 u11 11),Z4114,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1600 u91 91),Z2488,Z3569⟩,⟨(R Z932 u81 81),Z1811,Z2697,Z3758⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3958,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1199,(R u120 Z2043 120),(R u121 Z3027 121)⟩,⟨⟨(R (R u12 (R (R Z586 u10 10) u11 11) 12) u28 28),(R Z4055 u91 91),(R (R u12 (R (R Z586 u10 10) u11 11) 12) u28 28),(R (R u12 (R (R Z586 u10 10) u11 11) 12) u28 28)⟩,Z1500,Z2276,Z3339⟩,⟨⟨(R u12 Z783 12),Z4135,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2591,Z3616⟩,⟨(R (R Z988 u81 81) u91 91),Z1846,(R u120 Z2792 120),Z3791⟩⟩,⟨⟨⟨Z284,Z3979,Z284,Z284⟩,(R u120 Z1226 120),(R u57 Z2074 57),(R Z3129 u63 63)⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,Z1529,Z2342,Z3443⟩,⟨⟨Z812,Z4159,Z812,Z812⟩,Z1734,Z2644,Z3658⟩,⟨(R u92 Z1032 92),(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3902 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z379,Z4023,Z379,Z379⟩,(R u92 Z1325 92),(R Z2168 u110 110),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z714,Z4098,Z714,Z714⟩,Z1558,(R u64 Z2445 64),Z3519⟩,⟨Z904,Z1782,(R u120 Z2680 120),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2252,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z753,Z4119,Z753,Z753⟩,(R u64 Z1615 64),Z2541,Z3577⟩,⟨Z944,Z1817,(R u37 (R u21 Z2720 21) 37),Z3763⟩⟩,⟨⟨⟨Z160,Z3964,Z160,Z160⟩,Z1214,(R u120 Z2049 120),(R u121 Z3039 121)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R Z4059 u91 91),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,Z1507,(R u37 Z2291 37),Z3359⟩,⟨⟨(R u12 Z788 12),Z4141,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2597,Z3620⟩,⟨Z999,Z1857,Z2797,Z3817⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z665 u69 69),Z4079,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2347,Z3452⟩,⟨Z819,Z1750,Z2649,Z3665⟩,⟨(R u85 Z1060 85),(R u101 Z1892 101),(R u120 Z2891 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u64 Z3161 64)⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,Z1541,Z2386,Z3467⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2657,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R Z1957 u110 110),(R u121 Z2934 121)⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R Z723 u110 110),Z4105,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1582,Z2479,Z3539⟩,⟨Z922,Z1797,Z2687,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2022,(R u121 Z2977 121)⟩,⟨⟨(R Z506 u76 76),Z4047,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1481 85),Z2261,Z3322⟩,⟨⟨(R Z774 u111 111),Z4126,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u92 Z1637 92),(R Z2563 u58 58),Z3606⟩,⟨Z957,Z1834,Z2753,Z3780⟩⟩,⟨⟨⟨Z177,Z3969,Z177,Z177⟩,Z1219,Z2055,(R u92 Z3094 92)⟩,⟨⟨(R Z642 u5 5),Z4066,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1516,Z2330,Z3408⟩,⟨⟨(R u12 Z794 12),Z4148,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1723,Z2617,Z3644⟩,⟨(R Z1015 u28 28),Z1868,(R u127 (R u120 Z2837 120) 127),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3887,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,Z1288,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u64 Z3173 64)⟩,⟨⟨(R Z696 u10 10),Z4088,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1545,Z2395,Z3500⟩,⟨Z896,Z1763,Z2667,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z437 65),(R Z4034 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1431 92),(R Z2218 u111 111),(R u64 Z3276 64)⟩,⟨⟨Z740,Z4109,Z740,Z740⟩,(R u127 Z1589 127),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3564⟩,⟨Z928,Z1801,(R u120 Z2691 120),Z3754⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3952,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1187,(R Z2035 u56 56),(R u121 Z2981 121)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4052 u91 91),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u85 Z1490 85),(R Z2272 u76 76),Z3331⟩,⟨⟨(R u12 Z778 12),Z4131,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u92 Z1649 92),Z2588,Z3613⟩,⟨Z981,(R Z1843 u44 44),(R Z2777 u56 56),Z3786⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3973,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1223 120),Z2064,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4070,Z648,Z648⟩,Z1520,Z2339,Z3436⟩,⟨⟨Z806,Z4156,Z806,Z806⟩,Z1728,Z2639,Z3652⟩,⟨(R u92 Z1026 92),(R u37 Z1878 37),(R u127 (R u120 Z2841 120) 127),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨Z365,Z4020,Z365,Z365⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2165 u110 110),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,Z1552,(R u64 Z2438 64),Z3512⟩,⟨Z901,Z1773,Z2677,Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3916,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R Z2222 u111 111),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R Z749 u11 11),Z4115,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1606,(R u57 Z2490 57),Z3570⟩,⟨Z936,Z1813,(R u37 (R u21 Z2710 21) 37),Z3759⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3959,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1204 u56 56),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨⟨(R (R u12 (R (R Z587 u10 10) u11 11) 12) u44 44),(R Z4056 u91 91),(R (R u12 (R (R Z587 u10 10) u11 11) 12) u44 44),(R (R u12 (R (R Z587 u10 10) u11 11) 12) u44 44)⟩,Z1501,(R u37 Z2278 37),Z3341⟩,⟨⟨(R u12 Z784 12),Z4136,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2592,Z3617⟩,⟨Z989,Z1849,(R u120 Z2793 120),Z3792⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R u120 Z1227 120),(R u57 Z2076 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z657,Z4074,Z657,Z657⟩,Z1530,Z2343,Z3446⟩,⟨⟨Z813,Z4165,Z813,Z813⟩,Z1735,Z2645,Z3660⟩,⟨Z1038,(R u101 Z1889 101),(R u120 Z2886 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3903,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u121 Z2930 121)⟩,⟨⟨Z396,Z4024,Z396,Z396⟩,(R u92 Z1326 92),(R Z2169 u110 110),(R Z3209 u110 110)⟩,⟨⟨Z718,Z4099,Z718,Z718⟩,Z1559,(R u64 Z2449 64),Z3521⟩,⟨Z906,Z1785,Z2681,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨Z502,Z4042,Z502,Z502⟩,(R u21 Z1449 21),Z2254,Z3317⟩,⟨⟨Z756,Z4121,Z756,Z756⟩,(R u64 Z1616 64),Z2551,Z3578⟩,⟨Z945,Z1818,(R u101 (R u85 Z2736 85) 101),Z3764⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3965 u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1215 120),(R u120 Z2051 120),Z3052⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R Z4060 u91 91),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,Z1511,Z2299,Z3372⟩,⟨⟨(R u12 Z789 12),Z4142,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2604,Z3632⟩,⟨Z1001,Z1862,Z2798,Z3818⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z666 u69 69),Z4080,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,Z2348,Z3454⟩,⟨Z823,Z1752,Z2650,Z3666⟩,⟨(R u85 Z1062 85),(R u101 Z1894 101),(R u120 Z2895 120),Z3865⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
